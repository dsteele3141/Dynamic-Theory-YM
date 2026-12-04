/-
  T_Q15 — Colour generator normalisation and the Hermitian ↔ anti-Hermitian
  convention for the adopted SU(3) gauge field

  Supplementary Materials: step [S5], Sec. S4 (code index: Sec. S6).

  Source: ASSUMPTIONS.md Q15 ("SU(3)_C gauge dynamics, SHARED-SM by IMPORT") and
  `Layer3/Sage/gauge_fields_halfline.sage` [D] (physics convention
  `D_μ = ∂_μ − i q A_μ`). The DT-YM bridge uses one declared convention: the
  anti-Hermitian connection `𝒜 = −i g_s A` with `D = d + 𝒜` and
  `𝔉 = d𝒜 + 𝒜 ∧ 𝒜` (T_Q16_GaugeRestriction). This file proves the conversion
  rather than switching signs or factors silently:

  * Gell-Mann generators `T_a = λ_a / 2` are Hermitian, traceless, and
    `tr(T_a T_b) = δ_ab / 2`;
  * `𝔉_ij(−i g A) = −i g F_ij(A)` with the physics curvature
    `F_ij = ∂_i A_j − ∂_j A_i − i g [A_i, A_j]`;
  * `tr(𝔉 𝔉') = −g² tr(F F')`, and for `F = Σ F^a T_a`, `tr(F F') = ½ Σ F^a F'^a`;
    hence the adopted Lagrangian density `−¼ F^a_{μν} F^{aμν}` equals
    `(1/(2 g²)) tr(𝔉_{μν} 𝔉^{μν})` term by term.

  Byte-identical copy in YangMillsBridge (DT-YM bridge).
-/

import Mathlib.Analysis.Calculus.FDeriv.Add
import Layer3.Lean.T_Q16_GaugeRestriction

set_option autoImplicit false

noncomputable section

namespace DTWilliams.ColourNormalisation

open Matrix Complex
open DTWilliams.GaugeRestriction
open scoped Matrix.Norms.Frobenius

/-- `1/√3`, the λ₈ normalisation. -/
def r3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)⁻¹

lemma r3_sq : r3 ^ 2 = 1 / 3 := by
  rw [r3, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma r3_star : star r3 = r3 := by
  simp [r3]

/-- The eight Gell-Mann matrices. -/
def gellMann : Fin 8 → M3 :=
  ![!![0, 1, 0; 1, 0, 0; 0, 0, 0],
    !![0, -I, 0; I, 0, 0; 0, 0, 0],
    !![1, 0, 0; 0, -1, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, 0; 1, 0, 0],
    !![0, 0, -I; 0, 0, 0; I, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 1, 0],
    !![0, 0, 0; 0, 0, -I; 0, I, 0],
    !![r3, 0, 0; 0, r3, 0; 0, 0, -2 * r3]]

/-- Hermitian generators `T_a = λ_a / 2`. -/
def T (a : Fin 8) : M3 := (1 / 2 : ℂ) • gellMann a

theorem T_hermitian (a : Fin 8) : (T a)ᴴ = T a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [T, gellMann, Matrix.conjTranspose_apply, r3_star]

theorem T_traceless (a : Fin 8) : (T a).trace = 0 := by
  fin_cases a <;> simp [T, gellMann, Matrix.trace, Fin.sum_univ_three]
  ring

/-- **`tr(T_a T_b) = δ_ab / 2`.** -/
theorem trace_T_mul_T (a b : Fin 8) :
    (T a * T b).trace = if a = b then 1 / 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [T, gellMann, Matrix.trace, Fin.sum_univ_three] <;>
    ring_nf <;> simp [r3_sq, Complex.I_sq] <;> ring_nf

/-- For real components, `tr((Σ_a F^a T_a)(Σ_b G^b T_b)) = ½ Σ_a F^a G^a`. -/
theorem trace_components (F G : Fin 8 → ℝ) :
    ((∑ a, (F a : ℂ) • T a) * (∑ b, (G b : ℂ) • T b)).trace = (1 / 2 : ℂ) * ∑ a, (F a * G a : ℝ) := by
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, trace_T_mul_T, smul_eq_mul]
  simp only [Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-! ## Hermitian (physics) ↔ anti-Hermitian (bridge) convention -/

/-- Physics curvature `F_ij = ∂_i A_j − ∂_j A_i − i g [A_i, A_j]` (for `D = ∂ − i g A`). -/
def physCurvature {n : ℕ} (g : ℝ) (A : Connection n) (i j : Fin n) (z : Coord n) : M3 :=
  partialD (A j) i z - partialD (A i) j z - (I * g) • (A i z * A j z - A j z * A i z)

/-- `𝒜 = −i g A`. -/
def toAntiHermitian {n : ℕ} (g : ℝ) (A : Connection n) : Connection n :=
  fun i z => (-I * g) • A i z

lemma partialD_smul {n : ℕ} (c : ℂ) (f : Coord n → M3) (z : Coord n)
    (hf : DifferentiableAt ℝ f z) (i : Fin n) :
    partialD (fun z => c • f z) i z = c • partialD f i z := by
  unfold partialD
  rw [show (fun z => c • f z) = c • f from rfl, (hf.hasFDerivAt.const_smul c).fderiv]
  rfl

/-- **`𝔉(−i g A) = −i g F(A)`.** -/
theorem curvature_toAntiHermitian {n : ℕ} (g : ℝ) (A : Connection n)
    (hA : ∀ i, Differentiable ℝ (A i)) (i j : Fin n) (z : Coord n) :
    curvature (toAntiHermitian g A) i j z = (-I * g) • physCurvature g A i j z := by
  unfold curvature physCurvature toAntiHermitian
  rw [partialD_smul _ _ z (hA j z), partialD_smul _ _ z (hA i z)]
  simp only [smul_sub, smul_smul, Matrix.smul_mul, Matrix.mul_smul]
  have hI : (-I * (g : ℂ)) * (I * g) = g ^ 2 := by ring_nf; simp [Complex.I_sq]
  have hI' : (-I * (g : ℂ)) * (-I * g) = -(g ^ 2) := by ring_nf; simp [Complex.I_sq]
  rw [hI, hI']
  module

/-- **`tr(𝔉 𝔉') = −g² tr(F F')`**: with `−i g` on both factors. -/
theorem trace_antiHermitian_sq (g : ℝ) (X Y : M3) :
    (((-I * g) • X) * ((-I * g) • Y)).trace = -((g : ℂ) ^ 2) * (X * Y).trace := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  ring_nf
  simp [Complex.I_sq]

/-- **Action normalisation, term by term.** For curvature components
`F = Σ F^a T_a`, `F' = Σ F'^a T_a` (real `F^a`), and `g ≠ 0`:
`(1/(2g²)) tr(𝔉 𝔉') = −¼ Σ_a F^a F'^a`, where `𝔉 = −i g F`. So
`−¼ F^a_{μν} F^{aμν} = (1/(2g²)) tr(𝔉_{μν} 𝔉^{μν})` after the same index
contraction on both sides. -/
theorem action_density (g : ℝ) (hg : g ≠ 0) (F G : Fin 8 → ℝ) :
    (1 / (2 * (g : ℂ) ^ 2)) *
        (((-I * g) • ∑ a, (F a : ℂ) • T a) * ((-I * g) • ∑ b, (G b : ℂ) • T b)).trace =
      -(1 / 4 : ℂ) * ∑ a, (F a * G a : ℝ) := by
  rw [trace_antiHermitian_sq, trace_components]
  have hg' : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  field_simp
  ring

end DTWilliams.ColourNormalisation
