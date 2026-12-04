/-
  T_Q16 — Colour gauge fields independent of the mass axis (A_y = 0, F_{μy} = 0)

  Supplementary Materials: step [S6], Sec. S4 (code index: Sec. S6).

  Source: ASSUMPTIONS.md Q16 and `Layer3/Sage/gauge_fields_halfline.sage` [A], [D], [E]:
  the adopted SM gauge fields are 4D fields, ∂_y A_μ = 0, A_y = 0 (the
  (Neumann, Dirichlet) pairing at y = 0), gauge parameters α(x) only, and the
  edge condition J⁴(0) = 0 is untouched.

  Convention (one, declared): anti-Hermitian colour connection 𝒜 with
  `D = d + 𝒜`, curvature `𝔉_ij = ∂_i 𝒜_j − ∂_j 𝒜_i + [𝒜_i, 𝒜_j]`, gauge action
  `𝒜 ↦ g 𝒜 g⁻¹ − (∂g) g⁻¹`. DT coordinate order: `x⁰ = ct, x¹, x², x³` and in 5D
  `x⁴ = y` (the last index). The same `curvature` definition is used in 4D and
  5D, so "agrees with the standard 4D curvature" is a statement about one
  definition, not two.

  Scope: classical kinematics of the restriction. This file proves what the
  restriction does; it does not derive the restriction (Q16: SHARED-SM,
  SELECTED by data). Byte-identical copy in YangMillsBridge (DT-YM bridge).
-/

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Matrix.Normed
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false

noncomputable section

namespace DTWilliams.GaugeRestriction

open Matrix
open scoped Matrix.Norms.Frobenius

/-- Colour matrices (the anti-Hermitian ones form the colour Lie algebra). -/
abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

/-- Coordinates on `ℝⁿ`; DT order, time first. -/
abbrev Coord (n : ℕ) := Fin n → ℝ

/-- Partial derivative `∂_i f` at `z`. -/
def partialD {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Coord n → W) (i : Fin n) (z : Coord n) : W :=
  fderiv ℝ f z (Pi.single i 1)

lemma partialD_zero {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (i : Fin n) (z : Coord n) : partialD (0 : Coord n → W) i z = 0 := by
  simp [partialD, Pi.zero_def]

/-- A colour connection: one matrix-valued component per coordinate. -/
abbrev Connection (n : ℕ) := Fin n → Coord n → M3

/-- Curvature `𝔉_ij = ∂_i 𝒜_j − ∂_j 𝒜_i + [𝒜_i, 𝒜_j]`, in any dimension. -/
def curvature {n : ℕ} (A : Connection n) (i j : Fin n) (z : Coord n) : M3 :=
  partialD (A j) i z - partialD (A i) j z + (A i z * A j z - A j z * A i z)

/-- Gauge transformation `𝒜 ↦ g 𝒜 g⁻¹ − (∂g) g⁻¹` (for `D = d + 𝒜`), with the
pointwise inverse supplied as `ginv`. -/
def gaugeTransform {n : ℕ} (g ginv : Coord n → M3) (A : Connection n) : Connection n :=
  fun i z => g z * A i z * ginv z - partialD g i z * ginv z

/-! ## The projection `(x, y) ↦ x` -/

/-- Forget the mass coordinate `y = x⁴`. -/
def proj : Coord 5 →L[ℝ] Coord 4 :=
  ContinuousLinearMap.pi fun μ => ContinuousLinearMap.proj μ.castSucc

lemma proj_apply (z : Coord 5) (μ : Fin 4) : proj z μ = z μ.castSucc := rfl

lemma proj_single_last : proj (Pi.single (Fin.last 4) 1) = 0 := by
  ext μ
  simp only [proj_apply, Pi.single_apply]
  split_ifs with h
  · exact absurd h (Fin.castSucc_ne_last μ)
  · rfl

lemma proj_single_castSucc (μ : Fin 4) :
    proj (Pi.single μ.castSucc 1) = Pi.single μ 1 := by
  ext ν
  simp [proj_apply, Pi.single_apply, Fin.castSucc_inj]

/-- Chain rule along `proj`. -/
lemma partialD_comp_proj {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Coord 4 → W) (z : Coord 5) (hf : DifferentiableAt ℝ f (proj z)) (i : Fin 5) :
    partialD (f ∘ proj) i z = fderiv ℝ f (proj z) (proj (Pi.single i 1)) := by
  unfold partialD
  rw [fderiv_comp z hf proj.differentiableAt, ContinuousLinearMap.fderiv]
  rfl

/-- A field pulled back from 4D does not depend on `y`: `∂_y (f ∘ proj) = 0`. -/
lemma partialD_comp_proj_last {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Coord 4 → W) (z : Coord 5) (hf : DifferentiableAt ℝ f (proj z)) :
    partialD (f ∘ proj) (Fin.last 4) z = 0 := by
  rw [partialD_comp_proj f z hf, proj_single_last, map_zero]

/-- In the 4D directions the pulled-back derivative is the 4D derivative. -/
lemma partialD_comp_proj_castSucc {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Coord 4 → W) (z : Coord 5) (hf : DifferentiableAt ℝ f (proj z)) (μ : Fin 4) :
    partialD (f ∘ proj) μ.castSucc z = partialD f μ (proj z) := by
  rw [partialD_comp_proj f z hf, proj_single_castSucc]
  rfl

/-! ## The pulled-back connection -/

/-- The 5D colour connection of a 4D one: `𝒜_μ(x, y) = A_μ(x)`, `𝒜_y = 0`. -/
def pullback (A : Connection 4) : Connection 5 :=
  fun i => Fin.lastCases (motive := fun _ => Coord 5 → M3) 0 (fun μ => A μ ∘ proj) i

lemma pullback_last (A : Connection 4) : pullback A (Fin.last 4) = 0 := by
  simp only [pullback, Fin.lastCases_last]

@[simp] lemma pullback_castSucc (A : Connection 4) (μ : Fin 4) :
    pullback A μ.castSucc = A μ ∘ proj := by
  simp [pullback]

/-- **(1a) `𝒜_y = 0`.** -/
theorem pullback_y (A : Connection 4) (z : Coord 5) : pullback A (Fin.last 4) z = 0 := by
  rw [pullback_last]
  rfl

/-- **(1b) `∂_y 𝒜_M = 0`** for every component `M`. -/
theorem partial_y_pullback (A : Connection 4) (hA : ∀ μ, Differentiable ℝ (A μ))
    (i : Fin 5) (z : Coord 5) : partialD (pullback A i) (Fin.last 4) z = 0 := by
  induction i using Fin.lastCases with
  | last => rw [pullback_last]; exact partialD_zero _ _
  | cast μ => rw [pullback_castSucc]; exact partialD_comp_proj_last _ z (hA μ _)

/-- **(2) `𝔉_{M y} = 0`** for every `M`. -/
theorem curvature_pullback_y (A : Connection 4) (hA : ∀ μ, Differentiable ℝ (A μ))
    (i : Fin 5) (z : Coord 5) : curvature (pullback A) i (Fin.last 4) z = 0 := by
  unfold curvature
  rw [partial_y_pullback A hA i z, pullback_last, partialD_zero]
  simp

/-- **(4) The 4D components of the curvature are the standard 4D curvature.** -/
theorem curvature_pullback_castSucc (A : Connection 4) (hA : ∀ μ, Differentiable ℝ (A μ))
    (μ ν : Fin 4) (z : Coord 5) :
    curvature (pullback A) μ.castSucc ν.castSucc z = curvature A μ ν (proj z) := by
  unfold curvature
  simp only [pullback_castSucc]
  rw [partialD_comp_proj_castSucc _ z (hA ν _), partialD_comp_proj_castSucc _ z (hA μ _)]
  rfl

/-- **(3) Gauge transformations depending only on `x` commute with the pullback**,
so they preserve `𝒜_y = 0` and `∂_y 𝒜 = 0`. -/
theorem pullback_gaugeTransform (A : Connection 4) (g ginv : Coord 4 → M3)
    (hg : Differentiable ℝ g) :
    pullback (gaugeTransform g ginv A) =
      gaugeTransform (g ∘ proj) (ginv ∘ proj) (pullback A) := by
  funext i z
  induction i using Fin.lastCases with
  | last =>
    simp only [gaugeTransform, pullback_last, partialD_comp_proj_last g z (hg _)]
    simp
  | cast μ =>
    simp [gaugeTransform, partialD_comp_proj_castSucc g z (hg _)]

/-- 5D connections of the restricted (mass-axis-independent) form. -/
def Restricted (B : Connection 5) : Prop := ∃ A : Connection 4, B = pullback A

theorem restricted_gaugeTransform (B : Connection 5) (hB : Restricted B)
    (g ginv : Coord 4 → M3) (hg : Differentiable ℝ g) :
    Restricted (gaugeTransform (g ∘ proj) (ginv ∘ proj) B) := by
  obtain ⟨A, rfl⟩ := hB
  exact ⟨gaugeTransform g ginv A, (pullback_gaugeTransform A g ginv hg).symm⟩

/-! ## Matter: covariant derivative and the no-flux current

DT matter on the half-line is `ℂ⁴ ⊗ ℂ³` (Dirac spinor ⊗ colour): `ψ s c`. -/

/-- Colour acts on the colour index only. -/
def colourAct (X : M3) (ψ : Fin 4 → Fin 3 → ℂ) : Fin 4 → Fin 3 → ℂ :=
  fun s => X *ᵥ ψ s

/-- Covariant derivative `D_i Ψ = ∂_i Ψ + 𝒜_i Ψ` (colour action). -/
def covD {n : ℕ} (B : Connection n) (Ψ : Coord n → Fin 4 → Fin 3 → ℂ)
    (i : Fin n) (z : Coord n) : Fin 4 → Fin 3 → ℂ :=
  partialD Ψ i z + colourAct (B i z) (Ψ z)

/-! ### Linearity of the colour action and gauge covariance -/

lemma colourAct_mul (X Y : M3) (ψ : Fin 4 → Fin 3 → ℂ) :
    colourAct (X * Y) ψ = colourAct X (colourAct Y ψ) :=
  funext fun _ => (Matrix.mulVec_mulVec _ _ _).symm

lemma colourAct_add_left (X Y : M3) (ψ : Fin 4 → Fin 3 → ℂ) :
    colourAct (X + Y) ψ = colourAct X ψ + colourAct Y ψ :=
  funext fun _ => Matrix.add_mulVec _ _ _

lemma colourAct_sub_left (X Y : M3) (ψ : Fin 4 → Fin 3 → ℂ) :
    colourAct (X - Y) ψ = colourAct X ψ - colourAct Y ψ :=
  funext fun _ => Matrix.sub_mulVec _ _ _

lemma colourAct_add_right (X : M3) (ψ φ : Fin 4 → Fin 3 → ℂ) :
    colourAct X (ψ + φ) = colourAct X ψ + colourAct X φ :=
  funext fun _ => Matrix.mulVec_add _ _ _

/-- The colour action as a continuous bilinear map (for the product rule). -/
def colourBilin : M3 →ₗ[ℝ] (Fin 4 → Fin 3 → ℂ) →ₗ[ℝ] (Fin 4 → Fin 3 → ℂ) :=
  LinearMap.mk₂ ℝ colourAct
    (fun X Y ψ => colourAct_add_left X Y ψ)
    (fun r X _ => funext fun _ => Matrix.smul_mulVec r X _)
    (fun X ψ φ => colourAct_add_right X ψ φ)
    (fun r X _ => funext fun _ => Matrix.mulVec_smul X r _)

def colourCLM : M3 →L[ℝ] (Fin 4 → Fin 3 → ℂ) →L[ℝ] (Fin 4 → Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ colourBilin)

lemma colourCLM_apply (X : M3) (ψ : Fin 4 → Fin 3 → ℂ) : colourCLM X ψ = colourAct X ψ := rfl

/-- Product rule: `∂_i (g Ψ) = (∂_i g) Ψ + g ∂_i Ψ`. -/
lemma partialD_colourAct {n : ℕ} (g : Coord n → M3) (Ψ : Coord n → Fin 4 → Fin 3 → ℂ)
    (z : Coord n) (hg : DifferentiableAt ℝ g z) (hΨ : DifferentiableAt ℝ Ψ z) (i : Fin n) :
    partialD (fun z => colourAct (g z) (Ψ z)) i z =
      colourAct (partialD g i z) (Ψ z) + colourAct (g z) (partialD Ψ i z) := by
  have hc : HasFDerivAt (fun z => colourCLM (g z)) (colourCLM.comp (fderiv ℝ g z)) z :=
    colourCLM.hasFDerivAt.comp z hg.hasFDerivAt
  have hfun : (fun z => colourAct (g z) (Ψ z)) = fun z => colourCLM (g z) (Ψ z) := rfl
  unfold partialD
  rw [hfun, fderiv_clm_apply hc.differentiableAt hΨ, hc.fderiv]
  change colourAct (g z) (fderiv ℝ Ψ z (Pi.single i 1)) +
      colourAct (fderiv ℝ g z (Pi.single i 1)) (Ψ z) = _
  exact add_comm _ _

/-- **Gauge covariance** (checks the declared convention): with
`𝒜' = g 𝒜 g⁻¹ − (∂g) g⁻¹` and `Ψ' = g Ψ`, `D'Ψ' = g (DΨ)`. -/
theorem covD_gauge_covariant {n : ℕ} (B : Connection n) (g ginv : Coord n → M3)
    (hg : Differentiable ℝ g) (Ψ : Coord n → Fin 4 → Fin 3 → ℂ) (hΨ : Differentiable ℝ Ψ)
    (hinv : ∀ z, ginv z * g z = 1) (i : Fin n) (z : Coord n) :
    covD (gaugeTransform g ginv B) (fun z => colourAct (g z) (Ψ z)) i z =
      colourAct (g z) (covD B Ψ i z) := by
  have key : (g z * B i z * ginv z - partialD g i z * ginv z) * g z =
      g z * B i z - partialD g i z := by
    rw [sub_mul, mul_assoc (g z * B i z), mul_assoc (partialD g i z), hinv z, mul_one, mul_one]
  simp only [covD, gaugeTransform]
  rw [partialD_colourAct g Ψ z (hg z) (hΨ z) i, ← colourAct_mul, key, colourAct_sub_left,
    colourAct_add_right, colourAct_mul]
  abel

/-- **`D_y = ∂_y`**: the mass-axis derivative of matter is untouched, so the
zero-mode equation in `y` (profile `exp(−M y)`) and its chirality are unchanged. -/
theorem covD_y (A : Connection 4) (Ψ : Coord 5 → Fin 4 → Fin 3 → ℂ) (z : Coord 5) :
    covD (pullback A) Ψ (Fin.last 4) z = partialD Ψ (Fin.last 4) z := by
  ext s c
  simp only [covD, pullback_last]
  simp [colourAct]

/-- In the 4D directions the covariant derivative uses the 4D connection at `x`. -/
theorem covD_castSucc (A : Connection 4) (Ψ : Coord 5 → Fin 4 → Fin 3 → ℂ) (μ : Fin 4)
    (z : Coord 5) :
    covD (pullback A) Ψ μ.castSucc z = partialD Ψ μ.castSucc z + colourAct (A μ (proj z)) (Ψ z) := by
  simp [covD]

/-- Spinor bilinear `ψ̄ K ψ = Σ_{s,t} K_st ⟨ψ_s, ψ_t⟩`, summed over colour. With
`K = γ⁰γ⁴` this is the mass-axis current `J⁴`. -/
def current (K : Matrix (Fin 4) (Fin 4) ℂ) (ψ : Fin 4 → Fin 3 → ℂ) : ℂ :=
  ∑ s, ∑ t, K s t * (star (ψ s) ⬝ᵥ ψ t)

lemma colour_inner (V : M3) (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ) (u w : Fin 3 → ℂ) :
    star (V *ᵥ u) ⬝ᵥ (V *ᵥ w) = star u ⬝ᵥ w := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hV, Matrix.one_mulVec]

/-- **(5) Every spinor bilinear, in particular `J⁴`, is colour invariant.** -/
theorem current_colour_invariant (K : Matrix (Fin 4) (Fin 4) ℂ) (V : M3)
    (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ) (ψ : Fin 4 → Fin 3 → ℂ) :
    current K (colourAct V ψ) = current K ψ := by
  simp only [current, colourAct, colour_inner V hV]

/-- Spinor matrices (γ's, chirality projectors) commute with the colour action. -/
theorem spinor_colour_commute (K : Matrix (Fin 4) (Fin 4) ℂ) (V : M3)
    (ψ : Fin 4 → Fin 3 → ℂ) :
    colourAct V (fun s c => ∑ t, K s t * ψ t c) = fun s c => ∑ t, K s t * colourAct V ψ t c := by
  funext s c
  simp only [colourAct, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => by ring

/-- **(5') The no-flux edge condition `J⁴(0) = 0` survives a colour gauge
transformation `g(x)`**: at every point of the edge `y = 0`, the transformed
field `g(x) ψ` has the same current. -/
theorem noflux_preserved (K : Matrix (Fin 4) (Fin 4) ℂ) (g : Coord 4 → M3)
    (hg : ∀ x, g x ∈ Matrix.unitaryGroup (Fin 3) ℂ) (Ψ : Coord 5 → Fin 4 → Fin 3 → ℂ)
    (hedge : ∀ z : Coord 5, z (Fin.last 4) = 0 → current K (Ψ z) = 0)
    (z : Coord 5) (hz : z (Fin.last 4) = 0) :
    current K (colourAct (g (proj z)) (Ψ z)) = 0 := by
  rw [current_colour_invariant K _ (hg _), hedge z hz]

/-! ## The matter zero mode: normalised profile and universal charges

`gauge_fields_halfline.sage` [D]: the chiral zero mode on the half-line `y ≥ 0` has
profile `f_M(y) = √(2M) e^{−My}`. With an `x`-independent connection the 4D coupling of
the zero mode is the bulk charge times `∫₀^∞ |f_M|² dy`, which is 1 for EVERY native mass
`M > 0`: the 4D charge is the same for all fermions (charge universality). -/

/-- The normalised zero-mode profile `f_M(y) = √(2M) e^{−My}`. -/
noncomputable def profile (M y : ℝ) : ℝ := Real.sqrt (2 * M) * Real.exp (-(M * y))

lemma profile_sq (M y : ℝ) (hM : 0 ≤ M) :
    profile M y ^ 2 = 2 * M * Real.exp ((-2 * M) * y) := by
  rw [profile, mul_pow, Real.sq_sqrt (by linarith),
    show Real.exp (-(M * y)) ^ 2 = Real.exp ((-2 * M) * y) by rw [sq, ← Real.exp_add]; ring_nf]

/-- **`∫₀^∞ |f_M(y)|² dy = 1`** for every `M > 0`. -/
theorem profile_normalised (M : ℝ) (hM : 0 < M) :
    ∫ y in Set.Ioi (0 : ℝ), profile M y ^ 2 = 1 := by
  simp_rw [profile_sq _ _ hM.le]
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-- **Charge universality**: the zero-mode overlap, hence the 4D charge factor, does not
depend on the native mass `M`. -/
theorem coupling_universal (M M' : ℝ) (hM : 0 < M) (hM' : 0 < M') :
    ∫ y in Set.Ioi (0 : ℝ), profile M y ^ 2 = ∫ y in Set.Ioi (0 : ℝ), profile M' y ^ 2 := by
  rw [profile_normalised M hM, profile_normalised M' hM']

/-! ## Boundary pairing at the edge `y = 0` (P4)

`gauge_fields_halfline.sage` [A]-[B]. Varying the gauge action on the half-line `y ≥ 0`
leaves the edge term `∫ d⁴x tr(F^{μ4} δA_μ)|_{y=0}`. It vanishes for the pairing
(Neumann `A_μ`, Dirichlet `A_y`), because then `F_{μy} = 0` on the edge
(`edge_curvature_ND`), or for (Dirichlet `A_μ`, Neumann `A_y`), because then `δA_μ = 0`
on the edge (`edge_term_vanishes`). Gauge transformations keep `A_y = 0` on the edge
exactly when `∂_y g = 0` there (`gauge_preserves_dirichlet_iff`): the residual gauge
group of (N,D) is the 4D one, `g(x, 0)`. Massless 4D modes are the solutions of `f'' = 0`
in `y` (`zero_mode_neumann`, `zero_mode_dirichlet_bounded`): (N,D) has a massless vector
and no massless `A_y`; (D,N) has no massless vector and a massless adjoint scalar. The
choice (N,D) (no light colour-octet scalar) is SELECTED by data, not proved here. -/

/-- A field vanishing on the edge has zero derivative along every edge direction. -/
lemma partialD_tangent_of_vanish {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Coord 5 → W) (hf : Differentiable ℝ f)
    (h0 : ∀ w : Coord 5, w (Fin.last 4) = 0 → f w = 0)
    (z : Coord 5) (hz : z (Fin.last 4) = 0) (μ : Fin 4) : partialD f μ.castSucc z = 0 := by
  set e : Coord 5 := Pi.single μ.castSucc 1 with he_def
  have he : e (Fin.last 4) = 0 := by
    rw [he_def, Pi.single_apply]
    split_ifs with h
    · exact absurd h.symm (Fin.castSucc_ne_last μ)
    · rfl
  have hline : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have hcomp := (hf (z + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hconst : (f ∘ fun t : ℝ => z + t • e) = fun _ => 0 := by
    funext t
    apply h0
    show (z + t • e) (Fin.last 4) = 0
    rw [Pi.add_apply, Pi.smul_apply, he, hz, smul_zero, add_zero]
  rw [hconst] at hcomp
  have hu := hcomp.unique (hasDerivAt_const (0 : ℝ) (0 : W))
  simpa [partialD, he_def] using hu

/-- **(N,D) at the edge: `F_{μy} = 0`.** For ANY 5D connection with `A_y = 0` on the edge
(Dirichlet) and `∂_y A_μ = 0` there (Neumann), the curvature components `F_{μy}` vanish
on the edge, so the edge term of the variation vanishes. -/
theorem edge_curvature_ND (B : Connection 5) (hBy : Differentiable ℝ (B (Fin.last 4)))
    (hD : ∀ w : Coord 5, w (Fin.last 4) = 0 → B (Fin.last 4) w = 0)
    (z : Coord 5) (hz : z (Fin.last 4) = 0) (μ : Fin 4)
    (hN : partialD (B μ.castSucc) (Fin.last 4) z = 0) :
    curvature B μ.castSucc (Fin.last 4) z = 0 := by
  unfold curvature
  rw [partialD_tangent_of_vanish _ hBy hD z hz μ, hN, hD z hz]
  simp

/-- The edge integrand `Σ_μ tr(F_{μy} δA_μ)` at a point of the edge. -/
def edgeTerm (B δ : Connection 5) (z : Coord 5) : ℂ :=
  ∑ μ : Fin 4, (curvature B μ.castSucc (Fin.last 4) z * δ μ.castSucc z).trace

/-- **The edge term vanishes for both consistent pairings**: (N,D), where `F_{μy} = 0`,
or (D,N), where the allowed variations have `δA_μ = 0` on the edge. -/
theorem edge_term_vanishes (B δ : Connection 5) (z : Coord 5)
    (h : (∀ μ : Fin 4, curvature B μ.castSucc (Fin.last 4) z = 0) ∨
      (∀ μ : Fin 4, δ μ.castSucc z = 0)) : edgeTerm B δ z = 0 := by
  unfold edgeTerm
  rcases h with h | h
  · exact Finset.sum_eq_zero fun μ _ => by rw [h μ, zero_mul, Matrix.trace_zero]
  · exact Finset.sum_eq_zero fun μ _ => by rw [h μ, mul_zero, Matrix.trace_zero]

/-- **Residual gauge freedom of (N,D).** A gauge transformation keeps `A_y = 0` at an edge
point exactly when `∂_y g = 0` there. -/
theorem gauge_preserves_dirichlet_iff (g ginv : Coord 5 → M3) (B : Connection 5)
    (w : Coord 5) (hw : B (Fin.last 4) w = 0) (hinv : ginv w * g w = 1) :
    gaugeTransform g ginv B (Fin.last 4) w = 0 ↔ partialD g (Fin.last 4) w = 0 := by
  simp only [gaugeTransform, hw, mul_zero, zero_mul, zero_sub, neg_eq_zero]
  constructor
  · intro h
    have h2 := congrArg (· * g w) h
    simpa [mul_assoc, hinv] using h2
  · intro h
    rw [h, zero_mul]

/-- Solutions of `f'' = 0` are affine. -/
lemma affine_of_second_deriv_zero (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (h : ∀ y, deriv (deriv f) y = 0) (y : ℝ) : f y = f 0 + deriv f 0 * y := by
  have hd : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hc : ∀ y, deriv f y = deriv f 0 := fun y => is_const_of_deriv_eq_zero hd h y 0
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  set k : ℝ → ℝ := fun x => f x - deriv f 0 * id x with hk_def
  have hk : Differentiable ℝ k := hf1.sub (differentiable_id.const_mul _)
  have hk' : ∀ x, deriv k x = 0 := fun x => by
    have hh : deriv k x = deriv f x - deriv f 0 * 1 :=
      ((hf1 x).hasDerivAt.sub ((hasDerivAt_id x).const_mul (deriv f 0))).deriv
    rw [hh, hc x]
    ring
  have hkk := is_const_of_deriv_eq_zero hk hk' y 0
  simp only [hk_def, id] at hkk
  linarith

/-- **Neumann zero mode**: `f'' = 0`, `f'(0) = 0` ⟹ `f` is constant (a massless 4D mode,
e.g. the massless vector of (N,D)). -/
theorem zero_mode_neumann (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (h : ∀ y, deriv (deriv f) y = 0)
    (hN : deriv f 0 = 0) (y : ℝ) : f y = f 0 := by
  rw [affine_of_second_deriv_zero f hf h y, hN]
  ring

/-- **Dirichlet: no zero mode.** `f'' = 0`, `f(0) = 0` and bounded on the half-line ⟹
`f = 0` (no massless `A_y` in (N,D); no massless vector in (D,N)). -/
theorem zero_mode_dirichlet_bounded (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (h : ∀ y, deriv (deriv f) y = 0) (hD : f 0 = 0) (M : ℝ)
    (hb : ∀ y, 0 ≤ y → |f y| ≤ M) (y : ℝ) : f y = 0 := by
  have ha := affine_of_second_deriv_zero f hf h
  have hs : deriv f 0 = 0 := by
    by_contra hs
    have hpos : 0 < |deriv f 0| := abs_pos.mpr hs
    have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0 le_rfl)
    have hy : 0 ≤ (M + 1) / |deriv f 0| := by positivity
    have hbound := hb _ hy
    rw [ha, hD, zero_add, abs_mul, abs_of_nonneg hy, mul_div_cancel₀ _ hpos.ne'] at hbound
    linarith
  rw [ha y, hD, hs]
  ring

end DTWilliams.GaugeRestriction
