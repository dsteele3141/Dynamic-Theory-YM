/-
  DT-YM bridge, milestone 5: the Wilson prescription as the quantisation of DT's
  adopted pure SU(3) gauge action

  YM's lattice law (PublicWilson.lean) is
      dμ(U) = Z⁻¹ exp(−β S_W(U)) ∏ dHaar(U_link),
      S_W(U) = Σ_{x, μ<ν} (1 − Re tr U_p(x;μ,ν) / N),     N = n + 1 (= 3 for SU(3)).
  ℏ is absorbed into β (the weight is exp(−S/ℏ) with ℏ = 1, as in YM's `Spacetime`
  with c = ℏ = 1). DT's adopted Euclidean action (T_Q15, anti-Hermitian 𝔉 = −i g F):
      S_E = Σ_{μ,ν} ∫ ¼ F^a_{μν} F^a_{μν} = −(1/g²) Σ_{μ<ν} ∫ tr 𝔉_{μν}².

  Proved here:
  1. `plaquette_term`: for ANY anti-Hermitian X (a plaquette U_p = exp X),
       1 − Re tr(exp X)/N = −tr(X²)/(2N) + R,   |R| ≤ (tr X²)² / (24 N),
     with an explicit constant and no smallness assumption (spectral theorem plus
     the global bound |1 − cos x − x²/2| ≤ x⁴/24).
  2. `wilson_beta_matching`: with X = a² 𝔉 (the leading continuum form of a
     plaquette of a smooth field), β (1 − Re tr U_p / N) equals the DT action
     density a⁴ · (−(1/g²) tr 𝔉²) up to O(a⁸) EXACTLY when β = 2N/g²
     (`beta_unique`); for SU(3), β = 6/g². No textbook coefficient is imported:
     it follows from YM's own `1 − Re tr/N` and T_Q15's `tr(T_a T_b) = δ_ab/2`.
  3. `su3_density`: for SU(3), −(1/g²) tr 𝔉² = ½ Σ_a F^a F^a (per μ<ν), i.e. the
     sum over μ<ν is DT's ¼ Σ_{μ,ν} F^a F^a.
  4. `bare_coupling_asymptotically_free`: for ANY Wilson family satisfying YM's
     `WilsonRegularity`, the bare coupling defined by this normalisation,
     g²(a) = 2N/β(a), satisfies g²(a) log(1/a) → 2N/slope and g²(a) → 0.
  5. `dt_su3_wilson_prescription`: YM's existence theorem for SU(3), with item 4
     attached to the SAME family.

  Not proved here (stated in docs as the remaining analytic step of the classical
  continuum limit): that a plaquette of a smooth lattice connection is
  exp(a² 𝔉_{μν} + O(a³)) and that Σ_x a⁴ → ∫. Not claimed: that the YM family's
  slope equals the one-loop value, or any α_s(μ) scheme matching.
-/

import PublicWilson
import ChallengeSpec
import YangMillsBridge.ConcreteSU3
import Layer3.Lean.T_Q15_ColourNormalisation

set_option autoImplicit false

noncomputable section

namespace DTYM.Wilson

open Matrix Filter Topology

/-! ## 1. Scalar bounds -/

/-- Global quartic bound: `|1 − cos x − x²/2| ≤ x⁴/24` for every real `x`. -/
lemma cos_quartic (x : ℝ) : |1 - Real.cos x - x ^ 2 / 2| ≤ x ^ 4 / 24 := by
  have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h1
    have h2 := Real.sin_sq_add_cos_sq (x / 2)
    linarith
  have hs := Real.abs_sub_sin_le (x / 2)
  have hb : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have key : 1 - Real.cos x - x ^ 2 / 2 =
      2 * ((x / 2 - Real.sin (x / 2)) * (-(x / 2 + Real.sin (x / 2)))) := by
    rw [hc]; ring
  have hsum : |x / 2 + Real.sin (x / 2)| ≤ 2 * |x / 2| :=
    (abs_add_le _ _).trans (by linarith)
  have ha : |x / 2| ^ 2 = x ^ 2 / 4 := by rw [sq_abs]; ring
  have h0 : 0 ≤ |x / 2| := abs_nonneg _
  rw [key, abs_mul, abs_mul, abs_neg, abs_two]
  calc 2 * (|x / 2 - Real.sin (x / 2)| * |x / 2 + Real.sin (x / 2)|)
      ≤ 2 * (|x / 2| ^ 3 / 6 * (2 * |x / 2|)) := by gcongr
    _ = (|x / 2| ^ 2) ^ 2 * (2 / 3) := by ring
    _ = x ^ 4 / 24 := by rw [ha]; ring

lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ => hf i
    nlinarith [hf a]

/-! ## 2. Spectral form of a plaquette `exp X`, `X` anti-Hermitian -/

abbrev Mat (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

theorem spectral_plaquette {n : ℕ} (X : Mat n) (hX : Xᴴ = -X) :
    ∃ θ : Fin (n + 1) → ℝ, (X * X).trace = -((∑ k, θ k ^ 2 : ℝ) : ℂ) ∧
      (NormedSpace.exp X).trace.re = ∑ k, Real.cos (θ k) := by
  set H : Mat n := (-Complex.I) • X with hHdef
  have hH : H.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hHdef, Matrix.conjTranspose_smul, hX]
    simp
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Mat n := (hH.eigenvectorUnitary : Mat n) with hUdef
  set θ := hH.eigenvalues
  have hUs : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  set D : Mat n := diagonal (fun k => Complex.I * (θ k : ℂ)) with hDdef
  have hXeq : X = U * D * star U := by
    have hXH : X = Complex.I • H := by
      rw [hHdef, smul_smul]; simp
    rw [hXH, hspec, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [D, h]
  refine ⟨θ, ?_, ?_⟩
  · have hsq : X * X = U * (D * D) * star U := by
      rw [hXeq]
      calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (D * D) * star U := by rw [hUs, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hsq, Matrix.trace_mul_cycle, hUs, Matrix.one_mul, hDdef, diagonal_mul_diagonal,
      trace_diagonal]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf
    simp [Complex.I_sq]
  · have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hUs
    have hunit : IsUnit U := ⟨⟨U, star U, hU, hUs⟩, rfl⟩
    rw [hXeq, ← hinv, Matrix.exp_conj U D hunit, hinv, Matrix.trace_mul_cycle, hUs,
      Matrix.one_mul, hDdef, Matrix.exp_diagonal, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
    show (Complex.exp (Complex.I * (θ k : ℂ))).re = _
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]

/-- **Plaquette expansion with explicit remainder.** For every anti-Hermitian `X`,
with `s = −Re tr(X²) ≥ 0`: `|(1 − Re tr(exp X)/N) − s/(2N)| ≤ s²/(24N)`. -/
theorem plaquette_term {n : ℕ} (X : Mat n) (hX : Xᴴ = -X) :
    0 ≤ -((X * X).trace).re ∧
      |(1 - (NormedSpace.exp X).trace.re / ((n + 1 : ℕ) : ℝ)) -
          (-((X * X).trace).re) / (2 * ((n + 1 : ℕ) : ℝ))| ≤
        (-((X * X).trace).re) ^ 2 / (24 * ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨θ, htr, hexp⟩ := spectral_plaquette X hX
  have hs : -((X * X).trace).re = ∑ k, θ k ^ 2 := by
    rw [htr, Complex.neg_re, neg_neg, Complex.ofReal_re]
  rw [hs, hexp]
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨Finset.sum_nonneg fun k _ => sq_nonneg _, ?_⟩
  have hcard : ∑ _k : Fin (n + 1), (1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by simp
  have hform : (1 - (∑ k, Real.cos (θ k)) / ((n + 1 : ℕ) : ℝ)) -
      (∑ k, θ k ^ 2) / (2 * ((n + 1 : ℕ) : ℝ)) =
      (∑ k, (1 - Real.cos (θ k) - θ k ^ 2 / 2)) / ((n + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hcard, ← Finset.sum_div]
    field_simp
  rw [hform, abs_div, abs_of_pos hN]
  have h1 : |∑ k, (1 - Real.cos (θ k) - θ k ^ 2 / 2)| ≤ ∑ k, (θ k ^ 2) ^ 2 / 24 :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => by rw [← pow_mul]; exact cos_quartic (θ k))
  have h2 : ∑ k, (θ k ^ 2) ^ 2 / 24 ≤ (∑ k, θ k ^ 2) ^ 2 / 24 := by
    rw [← Finset.sum_div]
    gcongr
    exact sum_sq_le_sq_sum _ _ fun k => sq_nonneg _
  rw [div_le_div_iff₀ hN (by positivity)]
  nlinarith [h1, h2, hN]

/-! ## 3. Matching β to the adopted action -/

/-- **β matching.** For anti-Hermitian `𝔉` and `X = a² 𝔉`, with `β = 2N/g²`:
`β (1 − Re tr(exp X)/N) = a⁴ (−(1/g²) Re tr 𝔉²) + O(a⁸)`, explicit bound. -/
theorem wilson_beta_matching {n : ℕ} (g a : ℝ) (hg : g ≠ 0) (F : Mat n) (hF : Fᴴ = -F) :
    |(2 * ((n + 1 : ℕ) : ℝ) / g ^ 2) *
        (1 - (NormedSpace.exp (((a ^ 2 : ℝ) : ℂ) • F)).trace.re / ((n + 1 : ℕ) : ℝ)) -
      a ^ 4 * (-(1 / g ^ 2) * ((F * F).trace).re)| ≤
      (2 * ((n + 1 : ℕ) : ℝ) / g ^ 2) *
        ((a ^ 4 * (-((F * F).trace).re)) ^ 2 / (24 * ((n + 1 : ℕ) : ℝ))) := by
  set X : Mat n := (((a ^ 2 : ℝ) : ℂ)) • F with hXdef
  have hX : Xᴴ = -X := by
    rw [hXdef, Matrix.conjTranspose_smul, hF]; simp
  have hXX : -((X * X).trace).re = a ^ 4 * (-((F * F).trace).re) := by
    rw [hXdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [show (((a ^ 2 : ℝ) : ℂ) * ((a ^ 2 : ℝ) : ℂ)).im = 0 by
      rw [← Complex.ofReal_mul, Complex.ofReal_im]]
    ring
  obtain ⟨_, hb⟩ := plaquette_term X hX
  rw [hXX] at hb
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hβ : 0 ≤ 2 * ((n + 1 : ℕ) : ℝ) / g ^ 2 := by positivity
  have hlead : a ^ 4 * (-(1 / g ^ 2) * ((F * F).trace).re) =
      (2 * ((n + 1 : ℕ) : ℝ) / g ^ 2) *
        (a ^ 4 * (-((F * F).trace).re) / (2 * ((n + 1 : ℕ) : ℝ))) := by
    field_simp
  rw [hlead, ← mul_sub, abs_mul, abs_of_nonneg hβ]
  exact mul_le_mul_of_nonneg_left hb hβ

/-- **β is fixed by the action.** If the leading coefficient `β/(2N)` multiplies
`−Re tr 𝔉²` as the action's `1/g²` does, for one field with `tr 𝔉² ≠ 0`, then
`β = 2N/g²`. -/
theorem beta_unique {n : ℕ} (g β s : ℝ) (hg : g ≠ 0) (hs : s ≠ 0)
    (h : β * (s / (2 * ((n + 1 : ℕ) : ℝ))) = s / g ^ 2) :
    β = 2 * ((n + 1 : ℕ) : ℝ) / g ^ 2 := by
  have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff (pow_ne_zero 2 hg)]
  field_simp at h
  linarith

/-- For SU(3) this is `β = 6/g²`. -/
theorem su3_beta (g : ℝ) : 2 * ((2 + 1 : ℕ) : ℝ) / g ^ 2 = 6 / g ^ 2 := by norm_num

/-- **SU(3) density.** With `𝔉 = −i g Σ F^a T_a` (T_Q15 normalisation),
`−(1/g²) Re tr 𝔉² = ½ Σ_a (F^a)²`, so `Σ_{μ<ν}` of it is `¼ Σ_{μ,ν} F^a F^a`. -/
theorem su3_density (g : ℝ) (hg : g ≠ 0) (F : Fin 8 → ℝ) :
    -(1 / g ^ 2) *
        ((((-Complex.I * g) • ∑ a, (F a : ℂ) • DTWilliams.ColourNormalisation.T a) *
          ((-Complex.I * g) • ∑ b, (F b : ℂ) • DTWilliams.ColourNormalisation.T b)).trace).re =
      (1 / 2) * ∑ a, F a ^ 2 := by
  rw [DTWilliams.ColourNormalisation.trace_antiHermitian_sq,
    DTWilliams.ColourNormalisation.trace_components]
  have hg2 : (g : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hg
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im]
  simp only [sq]
  field_simp
  ring

/-! ## 4. The constructed families are asymptotically free in this normalisation -/

/-- Asymptotic freedom from a running bound with a given slope: if
`β(a)/log(1/a) → slope > 0` uniformly in `p`, then for any constant `c`,
`(c/β) log(1/a) → c/slope` and `c/β → 0`. -/
theorem af_of_running {G : YangMills.GaugeGroup} (W : YangMills.WilsonFamily G) (slope : ℝ)
    (hpos : 0 < slope)
    (hrun : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ p,
      |W.beta N p / Real.log (W.mesh N)⁻¹ - slope| < ε) (c : ℝ) (p : ℕ) :
    Tendsto (fun N => (c / W.beta N p) * Real.log (W.mesh N)⁻¹) atTop (𝓝 (c / slope)) ∧
      Tendsto (fun N => c / W.beta N p) atTop (𝓝 0) := by
  have hratio : Tendsto (fun N => W.beta N p / Real.log (W.mesh N)⁻¹) atTop (𝓝 slope) :=
    Metric.tendsto_nhds.mpr fun ε hε =>
      (hrun ε hε).mono fun N hN => by rw [Real.dist_eq]; exact hN p
  have h1 : Tendsto (fun N => c / (W.beta N p / Real.log (W.mesh N)⁻¹)) atTop (𝓝 (c / slope)) :=
    tendsto_const_nhds.div hratio hpos.ne'
  have hfun : (fun N => c / W.beta N p * Real.log (W.mesh N)⁻¹) =
      fun N => c / (W.beta N p / Real.log (W.mesh N)⁻¹) := by
    funext N; rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  have hL : Tendsto (fun N => Real.log (W.mesh N)⁻¹) atTop atTop := by
    have hd : Tendsto (fun N => ((W.denominator N).val : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp W.denominatorStrict.tendsto_atTop
    refine Real.tendsto_log_atTop.comp (hd.congr fun N => ?_)
    simp [YangMills.WilsonFamily.mesh]
  refine ⟨hfun ▸ h1, ?_⟩
  have h2 := (hfun ▸ h1).div_atTop hL
  refine h2.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with N hN
  exact mul_div_cancel_right₀ _ hN.ne'

/-- **Asymptotic freedom of the bare coupling `g²(a) = 2N/β(a)`** for every Wilson
family satisfying YM's `WilsonRegularity` (`a = mesh N`). -/
theorem bare_coupling_asymptotically_free {G : YangMills.GaugeGroup}
    (C : YangMills.WilsonFamily G) (hC : YangMills.WilsonRegularity C) :
    ∃ slope : ℝ, 0 < slope ∧ ∀ p : ℕ,
      Tendsto (fun N => (2 * ((G.n + 1 : ℕ) : ℝ) / C.beta N p) * Real.log (C.mesh N)⁻¹)
          atTop (𝓝 (2 * ((G.n + 1 : ℕ) : ℝ) / slope)) ∧
      Tendsto (fun N => 2 * ((G.n + 1 : ℕ) : ℝ) / C.beta N p) atTop (𝓝 0) := by
  obtain ⟨slope, hpos, hrun⟩ := hC.running
  exact ⟨slope, hpos, fun p => af_of_running C slope hpos hrun _ p⟩

/-! ## 5. Endpoint for DT's colour group -/

/-- **DT pure SU(3) sector, Wilson prescription (milestone 5).** YM's existence
theorem for `su3` (the group `ColourLink` identifies with DT's colour symmetry),
with the bare coupling of the SAME family, normalised as DT's adopted action
requires (`g² = 6/β`, `wilson_beta_matching`, `su3_density`), asymptotically free. -/
theorem dt_su3_wilson_prescription :
    ∃ C : YangMills.WilsonFamily DTYM.su3, YangMills.WilsonRegularity C ∧
      (∃ slope : ℝ, 0 < slope ∧ ∀ p : ℕ,
        Tendsto (fun N => (6 / C.beta N p) * Real.log (C.mesh N)⁻¹) atTop (𝓝 (6 / slope)) ∧
        Tendsto (fun N => 6 / C.beta N p) atTop (𝓝 0)) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ T : YangMills.Hierarchy C, T.Properties (p ∘ q) := by
  obtain ⟨C, hreg, hhier⟩ := DTYM.su3Theory
  refine ⟨C, hreg, ?_, hhier⟩
  obtain ⟨slope, hpos, h⟩ := bare_coupling_asymptotically_free C hreg
  have h6 : 2 * ((DTYM.su3.n + 1 : ℕ) : ℝ) = 6 := by
    show 2 * ((2 + 1 : ℕ) : ℝ) = 6
    norm_num
  exact ⟨slope, hpos, fun p => by simpa only [h6] using h p⟩

end DTYM.Wilson
