/-
  DT-YM bridge: DT's Lorentz group is YM's `ProperLorentz`

  YM's Wightman axiom W2 (Poincaré covariance) uses
      ProperLorentz = {g linear, invertible | det g = 1,
                       minkowskiSquare (g x) = minkowskiSquare x,
                       g x ∈ forwardCone ↔ x ∈ forwardCone}.
  `lorentz_transport`: conjugating a linear map `L` of DT coordinates by the coordinate
  map `toYM` (time first → time last) turns each of the three conditions into the same
  condition for DT's own data: determinant, DT's form `Q5 x⁰ x¹ x² x³ 0` (T2.1, the
  edge `y = 0`), and DT's forward cone `√(x¹² + x²² + x³²) ≤ x⁰`. So YM's Poincaré
  covariance is covariance under DT's proper orthochronous Lorentz group.
-/

import YangMillsBridge.Spacetime

set_option autoImplicit false

noncomputable section

namespace DTYM.Lorentz

open YangMills DTYM.Spacetime

/-- DT's 4D form: the 5D form `Q5` (T2.1, eq 60) at the edge `y = 0`. -/
def dtForm (x : DTCoord) : ℝ := DTWilliams.Minkowski5.Q5 (x 0) (x 1) (x 2) (x 3) 0

/-- DT's closed forward light cone. -/
def dtCone : Set DTCoord := {x | Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ≤ x 0}

/-- The conjugate of a linear map of DT coordinates, as a map of YM's spacetime. -/
def conjYM (L : DTCoord →ₗ[ℝ] DTCoord) : Spacetime →ₗ[ℝ] Spacetime :=
  toYM.toLinearMap ∘ₗ L ∘ₗ toYM.symm.toLinearMap

lemma conjYM_toYM (L : DTCoord →ₗ[ℝ] DTCoord) (x : DTCoord) :
    conjYM L (toYM x) = toYM (L x) := by
  simp [conjYM]

/-- **Determinant.** -/
theorem det_conjYM (L : DTCoord →ₗ[ℝ] DTCoord) :
    LinearMap.det (conjYM L) = LinearMap.det L :=
  LinearMap.det_conj L toYM

/-- **Form.** `conjYM L` preserves YM's Minkowski square iff `L` preserves DT's form. -/
theorem form_conjYM (L : DTCoord →ₗ[ℝ] DTCoord) :
    (∀ y, minkowskiSquare (conjYM L y) = minkowskiSquare y) ↔ ∀ x, dtForm (L x) = dtForm x := by
  constructor
  · intro h x
    have := h (toYM x)
    rwa [conjYM_toYM, minkowskiSquare_toYM, minkowskiSquare_toYM] at this
  · intro h y
    obtain ⟨x, rfl⟩ := toYM.surjective y
    rw [conjYM_toYM, minkowskiSquare_toYM, minkowskiSquare_toYM]
    exact h x

/-- **Time orientation.** `conjYM L` preserves YM's forward cone iff `L` preserves DT's. -/
theorem cone_conjYM (L : DTCoord →ₗ[ℝ] DTCoord) :
    (∀ y, conjYM L y ∈ forwardCone ↔ y ∈ forwardCone) ↔ ∀ x, L x ∈ dtCone ↔ x ∈ dtCone := by
  constructor
  · intro h x
    have := h (toYM x)
    rwa [conjYM_toYM, forwardCone_toYM, forwardCone_toYM] at this
  · intro h y
    obtain ⟨x, rfl⟩ := toYM.surjective y
    rw [conjYM_toYM, forwardCone_toYM, forwardCone_toYM]
    exact h x

/-- **DT's proper orthochronous Lorentz group is YM's `ProperLorentz`.** A linear map of DT
coordinates has determinant 1 and preserves DT's form and forward cone exactly when its
conjugate by `toYM` satisfies the three conditions defining YM's `ProperLorentz`. -/
theorem lorentz_transport (L : DTCoord →ₗ[ℝ] DTCoord) :
    (LinearMap.det L = 1 ∧ (∀ x, dtForm (L x) = dtForm x) ∧ (∀ x, L x ∈ dtCone ↔ x ∈ dtCone)) ↔
      (LinearMap.det (conjYM L) = 1 ∧ (∀ y, minkowskiSquare (conjYM L y) = minkowskiSquare y) ∧
        (∀ y, conjYM L y ∈ forwardCone ↔ y ∈ forwardCone)) := by
  rw [det_conjYM, form_conjYM, cone_conjYM]

end DTYM.Lorentz
