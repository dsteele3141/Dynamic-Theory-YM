/-
  DT-YM bridge: the constructed SU(3) family runs with the standard one-loop coefficient

  YM proves `WilsonRegularity` with the explicit slope `2 · b0 G`, where
  `b0 G = 11 · casimir / (48 π²)` and `casimir` is the adjoint Casimir in YM's colour
  normalisation (−tr XY = N ⟨x, y⟩). Here:
  * `su3_casimir`: for DT's colour group, `casimir = 18` (= 2N², N = 3). Proof: YM's
    `trace_adjoint` (Killing form = casimir · inner product) at the single element
    x = diag(i, −i, 0): `tr(ad x)² = −12` (computed in the explicit generator basis of
    `Existence.coords`) and `⟨x, x⟩ = 2/3`.
  * `su3_slope`: `2 · b0 = 33/(4π²)` = 11N²/(12π²), the one-loop growth of β = 2N/g².
  * `dt_su3_one_loop`: for the constructed family, the bare coupling in DT's
    normalisation obeys `g²(a) · ln(1/a) → 8π²/11`, i.e. `α_s(a) · ln(1/a) → 2π/11`
    (β₀ = 11 for pure SU(3)), and `g²(a) → 0`.
  Not claimed: higher-loop terms, a Λ parameter, or matching to measured α_s(μ).
-/

import YangMillsBridge.Existence

set_option autoImplicit false

noncomputable section

namespace DTYM.OneLoop

open DTYM.SU3 DTYM.Existence Matrix YM YM.Gauge Filter Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- `GaugeGroup.core` of DT's colour group is the laptop's `SUthree`. -/
theorem core_eq : DTYM.su3.core = SUthree := rfl

/-- The eight generators, in the order of `Existence.coords`. -/
def genMat : Fin 8 → M := ![H1, H2, R01, S01, R02, S02, R12, S12]

lemma genMat_mem (k : Fin 8) : genMat k ∈ G.lie := by
  fin_cases k
  exacts [H1_in, H2_in, R01_in, S01_in, R02_in, S02_in, R12_in, S12_in]

/-- Coordinates as a linear equivalence on YM's `G.Alg`. -/
def cE : G.Alg ≃ₗ[ℝ] (Fin 8 → ℝ) :=
  LinearEquiv.ofBijective coords ⟨coords_injective, coords_surjective⟩

lemma cE_apply (B : G.Alg) :
    cE B = ![(B.1 0 0).im, -(B.1 2 2).im, (B.1 0 1).re, (B.1 0 1).im,
      (B.1 0 2).re, (B.1 0 2).im, (B.1 1 2).re, (B.1 1 2).im] := rfl

lemma cE_gen (k : Fin 8) : cE ⟨genMat k, genMat_mem k⟩ = Pi.single k 1 := by
  rw [cE_apply]
  ext j
  fin_cases k <;> fin_cases j <;> simp [genMat, Mr, Matrix.diagonal]

/-- The generator basis of `G.Alg`. -/
def gb : Module.Basis (Fin 8) ℝ G.Alg := Module.Basis.ofEquivFun cE

lemma gb_apply (k : Fin 8) : gb k = ⟨genMat k, genMat_mem k⟩ := by
  rw [gb, Module.Basis.coe_ofEquivFun]
  exact (LinearEquiv.symm_apply_eq cE).mpr (cE_gen k).symm

lemma gb_repr (A : G.Alg) (k : Fin 8) : gb.repr A k = cE A k := by
  simp [gb]

/-- The colour of `H1 = diag(i, −i, 0)`. -/
def x0 : G.Color := G.colorIso.symm ⟨H1, H1_in⟩

lemma colorMat_x0 : G.colorMat x0 = H1 := by
  simp [YM.Gauge.colorMat, x0]

lemma colorMat_symm (A : G.Alg) : G.colorMat (G.colorIso.symm A) = A.1 := by
  simp [YM.Gauge.colorMat]

/-- `(ad x0)²` in the generator basis: matrix value `[H1, [H1, g_k]]`. -/
lemma conj_val (k : Fin 8) :
    (G.colorIso.conj (G.ad x0 * G.ad x0) ⟨genMat k, genMat_mem k⟩).1 =
      H1 * (H1 * genMat k - genMat k * H1) - (H1 * genMat k - genMat k * H1) * H1 := by
  rw [LinearEquiv.conj_apply]
  change G.colorMat (G.ad x0 (G.ad x0 (G.colorIso.symm ⟨genMat k, genMat_mem k⟩))) = _
  rw [colorMat_ad, colorMat_ad, colorMat_x0, colorMat_symm]
  rfl

lemma diag_entry (k : Fin 8) :
    cE (G.colorIso.conj (G.ad x0 * G.ad x0) ⟨genMat k, genMat_mem k⟩) k =
      ![0, 0, -4, -4, -1, -1, -1, -1] k := by
  rw [cE_apply, conj_val]
  fin_cases k <;>
    simp [genMat, Mr, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf

/-- `tr (ad x0)² = −12`. -/
theorem trace_ad_sq : LinearMap.trace ℝ G.Color (G.ad x0 * G.ad x0) = -12 := by
  rw [← LinearMap.trace_conj' (G.ad x0 * G.ad x0) G.colorIso,
    LinearMap.trace_eq_matrix_trace ℝ gb, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, gb_apply, gb_repr, diag_entry]
  simp [Fin.sum_univ_eight]
  norm_num

/-- `⟨x0, x0⟩ = 2/3` (YM's colour normalisation, `N = 3`). -/
theorem inner_x0 : ⟪x0, x0⟫_ℝ = 2 / 3 := by
  have h := G.trace_color x0 x0
  have hr : (G.repDim : ℝ) = 3 := by
    show ((2 + 1 : ℕ) : ℝ) = 3
    norm_num
  have ht : -(H1 * H1).trace.re = 2 := by
    simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.diagonal]
    norm_num
  have key : -(G.colorMat x0 * G.colorMat x0).trace.re = 2 := by
    rw [colorMat_x0]; exact ht
  rw [key, hr] at h
  linarith

/-- **The adjoint Casimir of DT's colour group is 18** (= 2N² in YM's normalisation). -/
theorem su3_casimir : SUthree.casimir = 18 := by
  have h := G.trace_adjoint DTYM.SU3.simple x0 x0
  rw [trace_ad_sq, inner_x0] at h
  linarith

/-- **YM's running slope for SU(3)**: `2 b0 = 33/(4π²) = 11 N²/(12π²)`. -/
theorem su3_slope : 2 * Pert.Asymptotics.b0 SUthree = 33 / (4 * Real.pi ^ 2) := by
  rw [Pert.Asymptotics.b0, su3_casimir]
  have : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **One-loop asymptotic freedom of the constructed SU(3) family in DT's
normalisation** `g² = 6/β`: `g² ln(1/a) → 8π²/11` (`α_s ln(1/a) → 2π/11`), `g² → 0`. -/
theorem dt_su3_one_loop (C : YM.Family DTYM.su3.core) (h : C.Makes) (p : ℕ) :
    Tendsto (fun N => (6 / (YangMills.wilsonFamily C).beta N p) *
        Real.log ((YangMills.wilsonFamily C).mesh N)⁻¹) atTop (𝓝 (8 * Real.pi ^ 2 / 11)) ∧
    Tendsto (fun N => 6 / (YangMills.wilsonFamily C).beta N p) atTop (𝓝 0) := by
  have hpi : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hslope : 2 * Pert.Asymptotics.b0 DTYM.su3.core = 33 / (4 * Real.pi ^ 2) := su3_slope
  have hrun : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ p,
      |(YangMills.wilsonFamily C).beta N p / Real.log ((YangMills.wilsonFamily C).mesh N)⁻¹ -
        33 / (4 * Real.pi ^ 2)| < ε := by
    intro ε hε
    filter_upwards [Pert.Asymptotics.zeroUp_bound C h hε] with N hN
    intro q
    rw [← hslope]
    exact hN N q le_rfl
  have h6 := DTYM.Wilson.af_of_running (YangMills.wilsonFamily C) (33 / (4 * Real.pi ^ 2))
    (by positivity) hrun 6 p
  have hv : (6 : ℝ) / (33 / (4 * Real.pi ^ 2)) = 8 * Real.pi ^ 2 / 11 := by
    field_simp; ring
  rw [hv] at h6
  exact h6

/-- YM's running bound for DT's colour group with its explicit slope `33/(4π²)`. -/
lemma running_su3 (C : YM.Family DTYM.su3.core) (h : C.Makes) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ p,
      |(YangMills.wilsonFamily C).beta N p / Real.log ((YangMills.wilsonFamily C).mesh N)⁻¹ -
        33 / (4 * Real.pi ^ 2)| < ε := by
  have hslope : 2 * Pert.Asymptotics.b0 DTYM.su3.core = 33 / (4 * Real.pi ^ 2) := su3_slope
  intro ε hε
  filter_upwards [Pert.Asymptotics.zeroUp_bound C h hε] with N hN
  intro q
  rw [← hslope]
  exact hN N q le_rfl

/-- **The lattice normalisation is fixed by the quantum running.** If the bare coupling of
the constructed family is taken as `g² = c/β` and required to run with the universal
one-loop coefficient, `g² ln(1/a) → 8π²/11` (β₀ = 11, `tr(T_a T_b) = δ_ab/2`), then
`c = 6`, i.e. `β = 6/g²`. This pins the normalisation of `wilson_beta_matching` without
the classical continuum step (P1). -/
theorem beta_normalisation_unique (C : YM.Family DTYM.su3.core) (h : C.Makes) (c : ℝ) (p : ℕ)
    (hc : Tendsto (fun N => (c / (YangMills.wilsonFamily C).beta N p) *
        Real.log ((YangMills.wilsonFamily C).mesh N)⁻¹) atTop (𝓝 (8 * Real.pi ^ 2 / 11))) :
    c = 6 := by
  have h' := (DTYM.Wilson.af_of_running (YangMills.wilsonFamily C) (33 / (4 * Real.pi ^ 2))
    (by positivity) (running_su3 C h) c p).1
  have e := tendsto_nhds_unique h' hc
  field_simp at e
  linarith

end DTYM.OneLoop
