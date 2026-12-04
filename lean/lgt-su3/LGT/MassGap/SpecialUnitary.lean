/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
SU(n) port of the U(n) headline theorems in `LGT.MassGap.StrongCoupling`
(Michael R. Douglas).

# Strong-coupling lattice mass gap for SU(n), and for SU(3) in d = 4

The Dobrushin argument `ym_mass_gap_strong_coupling` is generic in the
gauge group; it needs only `|Re Tr g| ≤ n` and a continuous representation.
This file instantiates it at `Matrix.specialUnitaryGroup (Fin n) ℂ` with its
genuine Haar probability measure (`SpecialUnitaryGroup.lean`), exactly as
`ym_mass_gap_exponential_decay` / `ym_mass_gap_rate_exists` do for U(n).

Unlike the U(n) versions, the compactness, second-countability and Haar
instances are *not* taken as arguments: they are the concrete instances, so
the statement is about Wilson's action with the Haar a-priori measure on SU(n).

## Main results
* `su_mass_gap_exponential_decay_width` -- SU(n) with trace width `w`, effective coupling `βe`
* `su_mass_gap_exponential_decay` -- SU(n), d ≥ 2, exact Dobrushin condition α < 1
* `su_mass_gap_rate_exists`        -- the existential `∃ m > 0` form
* `su3_mass_gap_4d`                -- SU(3) on (ℤ/Nℤ)⁴ for 0 < β < 2·log(10/9)/9 ≈ 1/43
* `su3_mass_gap_4d_of_lt`          -- simple rational form, 0 < β < 1/44

The wider SU(3) window `0 < β < 1/19`, from an averaged (Haar second-moment)
influence bound, is `su3_mass_gap_4d_of_lt_19` in `LGT.MassGap.SU3Averaged`.
-/

import LGT.MassGap.StrongCoupling
import LGT.GaugeField.SpecialUnitaryGroup
import LGT.GaugeField.SU3Trace

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Real Matrix

noncomputable section

/-- Algebraic decay of the connected plaquette 2-point function for SU(n),
with a trace width `w` (`n - w ≤ Re Tr g`) and an effective coupling `βe`
with `tanh(wβ/2) ≤ influenceBound n βe` in the Dobrushin coefficient. -/
theorem su_mass_gap_exponential_decay_width
    (n : ℕ) (hn : 1 ≤ n)
    (d N : ℕ) (hd : 2 ≤ d) (hN : 2 < N) [NeZero N]
    [Fintype (LatticeLink d N)] [DecidableEq (LatticeLink d N)]
    (β : ℝ) (hβ : 0 ≤ β)
    (w : ℝ) (hTrace_lower_w : ∀ g : SU n, ↑n - w ≤ gaugeReTr (SU n) n g)
    (βe : ℝ) (hβe : 0 ≤ βe)
    (hwβ : (Real.exp (w * β) - 1) / (Real.exp (w * β) + 1) ≤ influenceBound n βe)
    (hα : dobrushinAlpha n d βe < 1)
    (plaq : Finset (LatticePlaquette d N))
    (p q : LatticePlaquette d N) :
    |connected2pt (SU n) n d N β plaq
        (plaqObs (SU n) n d N p) (plaqObs (SU n) n d N q)| ≤
      32 * (↑n : ℝ) ^ 2 / (1 - dobrushinAlpha n d βe) *
        (dobrushinAlpha n d βe) ^ ((latticePlaquetteDist d N p q - 1) / 2) := by
  classical
  haveI : Inhabited (SU n) := ⟨1⟩
  have hstrong :=
    ym_mass_gap_strong_coupling
      (G := SU n) (n := n) (d := d) (N := N)
      hd hn hN β hβ βe hβe hα
      (specialUnitaryGroup_gaugeReTr_neg_le n)
      (specialUnitaryGroup_gaugeReTr_le n)
      w hTrace_lower_w hwβ
      plaq p q
      (specialUnitaryGroup_rep_continuous n)
      (fun x y : LatticeLink d N => linkGraphDist d N x y)
      (fun x => linkGraphDist_self d N x)
      (fun x y z => linkGraphDist_triangle d N hd hN x y z)
      (linkGraphDist_support (G := SU n) (n := n) (d := d) (N := N) plaq β βe)
  have hsum :
      ∑ x ∈ ((Finset.univ : Finset (Fin 4)).image (LatticePlaquette.boundaryLinks p)),
        ∑ y ∈ ((Finset.univ : Finset (Fin 4)).image (LatticePlaquette.boundaryLinks q)),
          (dobrushinAlpha n d βe) ^ linkGraphDist d N y x / (1 - dobrushinAlpha n d βe)
        ≤ 16 * ((dobrushinAlpha n d βe) ^ ((latticePlaquetteDist d N p q - 1) / 2) /
              (1 - dobrushinAlpha n d βe)) := by
    simpa [LatticePlaquette.boundaryLinkFinset] using
      (boundary_sum_bound n d N hd hN βe hβe hα p q)
  have hcoef_nonneg : 0 ≤ 2 * (↑n : ℝ) * (↑n : ℝ) := by positivity
  have hbound := hstrong.trans (mul_le_mul_of_nonneg_left hsum hcoef_nonneg)
  have harith :
      2 * (↑n : ℝ) * (↑n : ℝ) *
          (16 * ((dobrushinAlpha n d βe) ^ ((latticePlaquetteDist d N p q - 1) / 2) /
              (1 - dobrushinAlpha n d βe))) =
        32 * (↑n : ℝ) ^ 2 / (1 - dobrushinAlpha n d βe) *
          (dobrushinAlpha n d βe) ^ ((latticePlaquetteDist d N p q - 1) / 2) := by
    ring
  simpa [harith] using hbound

/-- Algebraic decay of the connected plaquette 2-point function for SU(n)
(generic width `2n`). -/
theorem su_mass_gap_exponential_decay
    (n : ℕ) (hn : 1 ≤ n)
    (d N : ℕ) (hd : 2 ≤ d) (hN : 2 < N) [NeZero N]
    [Fintype (LatticeLink d N)] [DecidableEq (LatticeLink d N)]
    (β : ℝ) (hβ : 0 ≤ β)
    (hα : dobrushinAlpha n d β < 1)
    (plaq : Finset (LatticePlaquette d N))
    (p q : LatticePlaquette d N) :
    |connected2pt (SU n) n d N β plaq
        (plaqObs (SU n) n d N p) (plaqObs (SU n) n d N q)| ≤
      32 * (↑n : ℝ) ^ 2 / (1 - dobrushinAlpha n d β) *
        (dobrushinAlpha n d β) ^ ((latticePlaquetteDist d N p q - 1) / 2) :=
  su_mass_gap_exponential_decay_width n hn d N hd hN β hβ (2 * ↑n)
    (fun g => by linarith [specialUnitaryGroup_gaugeReTr_neg_le n g]) β hβ
    (influenceBound_ge_tanh_width n β hβ) hα plaq p q

/-! ### Rate conversion (local copies of private lemmas in `StrongCoupling`) -/

lemma su_influenceBound_pos (n : ℕ) (hn : 1 ≤ n) (β : ℝ) (hβ_pos : 0 < β) :
    0 < influenceBound n β := by
  unfold influenceBound
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hneg : -4 * (n : ℝ) * β < 0 := by nlinarith [hn_pos, hβ_pos]
  linarith [Real.exp_lt_one_iff.mpr hneg]

lemma su_dobrushinAlpha_pos (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d)
    (β : ℝ) (hβ_pos : 0 < β) : 0 < dobrushinAlpha n d β := by
  unfold dobrushinAlpha
  have hmax_pos : (0 : ℝ) < maxNeighbors d := by
    unfold maxNeighbors maxPlaquettesPerLink
    exact_mod_cast (Nat.succ_pos _)
  exact mul_pos hmax_pos (su_influenceBound_pos n hn β hβ_pos)

lemma su_pow_floor_le_exp_rate {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) (t : ℕ) :
    α ^ ((t - 1) / 2) ≤ α⁻¹ * Real.exp (-((-Real.log α) / 2) * (t : ℝ)) := by
  set r : ℕ := (t - 1) / 2
  have hlog_neg : Real.log α < 0 := Real.log_neg hα_pos hα_lt
  have hnat : t ≤ 2 * r + 2 := by omega
  have hr : ((t : ℝ) - 2) / 2 ≤ (r : ℝ) := by
    have : (t : ℝ) ≤ 2 * (r : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  have hmul : Real.log α * (r : ℝ) ≤ Real.log α * (((t : ℝ) - 2) / 2) :=
    mul_le_mul_of_nonpos_left hr hlog_neg.le
  calc
    α ^ r = Real.exp (Real.log α * (r : ℝ)) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log hα_pos]
    _ ≤ Real.exp (Real.log α * (((t : ℝ) - 2) / 2)) := Real.exp_le_exp.mpr hmul
    _ = α⁻¹ * Real.exp (-((-Real.log α) / 2) * (t : ℝ)) := by
      rw [show Real.log α * (((t : ℝ) - 2) / 2) =
          -Real.log α + (Real.log α / 2) * (t : ℝ) by ring]
      rw [Real.exp_add, Real.exp_neg, Real.exp_log hα_pos]
      congr 1
      ring_nf

/-- Existential mass-gap rate for SU(n) in the periodic L¹ plaquette distance. -/
theorem su_mass_gap_rate_exists
    (n : ℕ) (hn : 1 ≤ n)
    (d N : ℕ) (hd : 2 ≤ d) (hN : 2 < N) [NeZero N]
    [Fintype (LatticeLink d N)] [DecidableEq (LatticeLink d N)]
    (β : ℝ) (hβ_pos : 0 < β)
    (hα : dobrushinAlpha n d β < 1) :
    ∃ m : ℝ, 0 < m ∧ ∀ (plaq : Finset (LatticePlaquette d N)) (p q : LatticePlaquette d N),
      |connected2pt (SU n) n d N β plaq
          (plaqObs (SU n) n d N p) (plaqObs (SU n) n d N q)| ≤
        32 * (↑n : ℝ) ^ 2 / (dobrushinAlpha n d β * (1 - dobrushinAlpha n d β)) *
          Real.exp (-m * ↑(latticePlaquetteDist d N p q)) := by
  classical
  set α : ℝ := dobrushinAlpha n d β with hα_def
  have hα_pos : 0 < α := su_dobrushinAlpha_pos n d hn hd β hβ_pos
  have hα_lt : α < 1 := hα
  have hden_pos : 0 < 1 - α := by linarith
  refine ⟨(-Real.log α) / 2, div_pos (neg_pos.mpr (Real.log_neg hα_pos hα_lt)) (by norm_num), ?_⟩
  intro plaq p q
  have hK := su_mass_gap_exponential_decay n hn d N hd hN β hβ_pos.le hα plaq p q
  have hC_nonneg : 0 ≤ 32 * (↑n : ℝ) ^ 2 / (1 - α) := by positivity
  have hpow := su_pow_floor_le_exp_rate hα_pos hα_lt (latticePlaquetteDist d N p q)
  refine hK.trans ?_
  calc 32 * (↑n : ℝ) ^ 2 / (1 - α) * α ^ ((latticePlaquetteDist d N p q - 1) / 2)
      ≤ 32 * (↑n : ℝ) ^ 2 / (1 - α) *
          (α⁻¹ * Real.exp (-((-Real.log α) / 2) * ↑(latticePlaquetteDist d N p q))) :=
        mul_le_mul_of_nonneg_left hpow hC_nonneg
    _ = 32 * (↑n : ℝ) ^ 2 / (α * (1 - α)) *
          Real.exp (-((-Real.log α) / 2) * ↑(latticePlaquetteDist d N p q)) := by
        field_simp

/-- In d = 4 a link has at most `maxNeighbors 4 = 6·3 + 1 = 19` plaquette-neighbours. -/
lemma su3_4d_neighbors : ((maxNeighbors 4 : ℕ) : ℝ) = 19 := by
  norm_num [maxNeighbors, maxPlaquettesPerLink]

/-- The exact SU(3), d = 4 Dobrushin window: `β < log(19/18)/12` gives `α < 1`. -/
lemma su3_4d_alpha_lt_one (β : ℝ) (hβ_small : β < Real.log (19 / 18) / 12) :
    dobrushinAlpha 3 4 β < 1 := by
  apply dobrushin_exact 3 4 (by norm_num) (by norm_num) β
  rw [su3_4d_neighbors]; norm_num; exact hβ_small

/-- `1/228 < log(19/18)/12`, so the rational window is inside the exact one. -/
lemma su3_4d_rational_le : (1 : ℝ) / 228 < Real.log (19 / 18) / 12 := by
  have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 18 / 19 by norm_num) (by norm_num)
  have hinv : Real.log (19 / 18) = -Real.log (18 / 19) := by
    rw [← Real.log_inv]; norm_num
  rw [hinv]; linarith

/-- SU(3) trace width: `3 - 9/2 ≤ Re Tr g`. -/
lemma su3_trace_width (g : SU 3) : ((3 : ℕ) : ℝ) - 9 / 2 ≤ gaugeReTr (SU 3) 3 g := by
  have := su3_gaugeReTr_ge g; push_cast; linarith

/-- For `K ≥ 1`, the effective coupling `βe = log((K+1)/2)/12` has
`influenceBound 3 βe = (K - 1)/(K + 1)`. -/
lemma su3_influenceBound_tanh (K : ℝ) (hK : 1 ≤ K) :
    influenceBound 3 (Real.log ((K + 1) / 2) / 12) = (K - 1) / (K + 1) := by
  unfold influenceBound
  have hpos : 0 < (K + 1) / 2 := by linarith
  have : Real.exp (-4 * ((3 : ℕ) : ℝ) * (Real.log ((K + 1) / 2) / 12)) = 2 / (K + 1) := by
    rw [show -4 * ((3 : ℕ) : ℝ) * (Real.log ((K + 1) / 2) / 12) =
        -Real.log ((K + 1) / 2) by push_cast; ring, Real.exp_neg, Real.exp_log hpos]
    field_simp
  rw [this]; field_simp; ring

/-- **SU(3) lattice Yang–Mills mass gap at strong coupling in four dimensions.**
For Wilson's action with Haar measure on SU(3) on the periodic lattice
(ℤ/Nℤ)⁴, N ≥ 3, and 0 < β < 2·log(10/9)/9 ≈ 1/43 (lgt's U(n) argument gives
1/288), the connected plaquette–plaquette correlation decays exponentially in
the L¹ plaquette distance, at a rate `m > 0` independent of the volume `N` and
of the plaquette set. The window uses the exact Dobrushin condition, the sharp
neighbour count 19, the SU(3) trace range `Re Tr ∈ [-3/2, 3]` and the tanh
form of the single-site total-variation bound: `α = 19·tanh(9β/4) < 1`.
See `su3_mass_gap_4d_of_lt_19` (`LGT.MassGap.SU3Averaged`) for `β < 1/19`. -/
theorem su3_mass_gap_4d (β : ℝ) (hβ_pos : 0 < β)
    (hβ_small : β < 2 * Real.log (10 / 9) / 9) :
    ∃ m : ℝ, 0 < m ∧ ∃ C : ℝ, ∀ (N : ℕ) [NeZero N] (hN : 2 < N)
      [Fintype (LatticeLink 4 N)] [DecidableEq (LatticeLink 4 N)]
      (plaq : Finset (LatticePlaquette 4 N)) (p q : LatticePlaquette 4 N),
      |connected2pt (SU 3) 3 4 N β plaq
          (plaqObs (SU 3) 3 4 N p) (plaqObs (SU 3) 3 4 N q)| ≤
        C * Real.exp (-m * ↑(latticePlaquetteDist 4 N p q)) := by
  set K : ℝ := Real.exp (9 / 2 * β) with hK_def
  have hK1 : 1 < K := by
    have h := Real.exp_lt_exp.mpr (show (0 : ℝ) < 9 / 2 * β by positivity)
    rwa [Real.exp_zero] at h
  have hK_lt : K < 10 / 9 := by
    rw [hK_def]
    calc Real.exp (9 / 2 * β) < Real.exp (Real.log (10 / 9)) := Real.exp_lt_exp.mpr (by linarith)
      _ = 10 / 9 := Real.exp_log (by norm_num)
  set βe : ℝ := Real.log ((K + 1) / 2) / 12 with hβe_def
  have hβe_pos : 0 < βe := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hIB : influenceBound 3 βe = (K - 1) / (K + 1) := su3_influenceBound_tanh K hK1.le
  set α : ℝ := dobrushinAlpha 3 4 βe with hα_def
  have hα_val : α = 19 * ((K - 1) / (K + 1)) := by
    rw [hα_def]; unfold dobrushinAlpha; rw [hIB, su3_4d_neighbors]
  have hα_pos : 0 < α := su_dobrushinAlpha_pos 3 4 (by norm_num) (by norm_num) βe hβe_pos
  have hα_lt : α < 1 := by
    rw [hα_val, ← mul_div_assoc, div_lt_one (by linarith)]; linarith
  refine ⟨(-Real.log α) / 2, div_pos (neg_pos.mpr (Real.log_neg hα_pos hα_lt)) (by norm_num),
    32 * ((3 : ℕ) : ℝ) ^ 2 / (α * (1 - α)), ?_⟩
  intro N _ hN _ _ plaq p q
  have hK := su_mass_gap_exponential_decay_width 3 (by norm_num) 4 N (by norm_num) hN
    β hβ_pos.le (9 / 2) su3_trace_width βe hβe_pos.le (by rw [hIB]) hα_lt plaq p q
  have hden_pos : 0 < 1 - α := by linarith
  have hC_nonneg : 0 ≤ 32 * ((3 : ℕ) : ℝ) ^ 2 / (1 - α) := by positivity
  have hpow := su_pow_floor_le_exp_rate hα_pos hα_lt (latticePlaquetteDist 4 N p q)
  refine hK.trans ?_
  calc 32 * ((3 : ℕ) : ℝ) ^ 2 / (1 - α) * α ^ ((latticePlaquetteDist 4 N p q - 1) / 2)
      ≤ 32 * ((3 : ℕ) : ℝ) ^ 2 / (1 - α) *
          (α⁻¹ * Real.exp (-((-Real.log α) / 2) * ↑(latticePlaquetteDist 4 N p q))) :=
        mul_le_mul_of_nonneg_left hpow hC_nonneg
    _ = 32 * ((3 : ℕ) : ℝ) ^ 2 / (α * (1 - α)) *
          Real.exp (-((-Real.log α) / 2) * ↑(latticePlaquetteDist 4 N p q)) := by
        field_simp

/-- `1/44 < 2·log(10/9)/9`. -/
lemma log_div_gt_of_lt (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    1 - a / b < Real.log (b / a) := by
  have hb : 0 < b := ha.trans hab
  have h := Real.log_lt_sub_one_of_pos (div_pos ha hb) (by
    intro h; rw [div_eq_one_iff_eq hb.ne'] at h; linarith)
  have hinv : Real.log (b / a) = -Real.log (a / b) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv]; linarith

lemma su3_4d_rational_tanh : (1 : ℝ) / 44 < 2 * Real.log (10 / 9) / 9 := by
  have e : Real.log (10 / 9) = Real.log (37 / 36) + Real.log (38 / 37) +
      Real.log (39 / 38) + Real.log (40 / 39) := by
    rw [← Real.log_mul, ← Real.log_mul, ← Real.log_mul] <;> norm_num
  have h1 := log_div_gt_of_lt 36 37 (by norm_num) (by norm_num)
  have h2 := log_div_gt_of_lt 37 38 (by norm_num) (by norm_num)
  have h3 := log_div_gt_of_lt 38 39 (by norm_num) (by norm_num)
  have h4 := log_div_gt_of_lt 39 40 (by norm_num) (by norm_num)
  rw [e]; norm_num at h1 h2 h3 h4 ⊢; linarith

/-- `su3_mass_gap_4d` with the simple rational window `0 < β < 1/44`. -/
theorem su3_mass_gap_4d_of_lt (β : ℝ) (hβ_pos : 0 < β) (hβ_small : β < 1 / 44) :
    ∃ m : ℝ, 0 < m ∧ ∃ C : ℝ, ∀ (N : ℕ) [NeZero N] (hN : 2 < N)
      [Fintype (LatticeLink 4 N)] [DecidableEq (LatticeLink 4 N)]
      (plaq : Finset (LatticePlaquette 4 N)) (p q : LatticePlaquette 4 N),
      |connected2pt (SU 3) 3 4 N β plaq
          (plaqObs (SU 3) 3 4 N p) (plaqObs (SU 3) 3 4 N q)| ≤
        C * Real.exp (-m * ↑(latticePlaquetteDist 4 N p q)) :=
  su3_mass_gap_4d β hβ_pos (hβ_small.trans su3_4d_rational_tanh)

end
