/-
  DT-YM bridge: DT coordinates → YM `Spacetime` (milestone 4, coordinate/metric map)

  DT orders coordinates time first, `(x⁰ = ct, x¹, x², x³)` (and `x⁴ = y` in 5D);
  YM's `PublicTheory` uses `Axis = Fin 4` with time LAST (`timeAxis = Fin.last 3`).
  The map is the explicit coordinate permutation `finRotate 4`
  (YM slot i holds DT coordinate `finRotate 4 i`: slots 0,1,2 ← x¹,x²,x³, slot 3 ← x⁰).

  Proved here:
  * `toYM` is a linear (hence continuous) equivalence;
  * YM time is DT `x⁰`, YM space is DT `(x¹, x², x³)`;
  * `minkowskiSquare (toYM x) = Q5 x⁰ x¹ x² x³ 0`, i.e. DT's own 5D form (T2.1,
    eq 60; `DTMinkowski5D` is a byte-identical copy of DT's file) restricted to the
    edge `y = 0` is YM's Minkowski square — Lorentzian, (+,−,−,−);
  * the forward cone matches; `toYM` is also a Euclidean isometry (the metric the
    lattice uses), so no Lorentzian statement is applied to the Euclidean lattice;
  * negative check: the unpermuted identification gets the metric wrong.

  Units: `x⁰ = ct`; YM's `Spacetime` has `c = ℏ = 1`, so x⁰ is used as YM time
  directly. A flat background is a sector choice (see docs), NOT a consequence of
  `u⁴ = 0` alone.
-/

import PublicTheory
import Layer2.Lean.T2_1_Minkowski5D

set_option autoImplicit false

noncomputable section

namespace DTYM.Spacetime

open YangMills

/-- DT coordinates, time first. -/
abbrev DTCoord := Fin 4 → ℝ

/-- DT `(x⁰, x¹, x², x³)` ↦ YM spacetime point (time last). -/
def toYM : DTCoord ≃ₗ[ℝ] YangMills.Spacetime :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finRotate 4)).trans (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm

lemma toYM_apply (x : DTCoord) (i : Fin 4) : toYM x i = x (finRotate 4 i) := rfl

/-- The continuous linear equivalence. -/
def toYMCLE : DTCoord ≃L[ℝ] YangMills.Spacetime := toYM.toContinuousLinearEquiv

lemma finRotate_vals :
    finRotate 4 0 = 1 ∧ finRotate 4 1 = 2 ∧ finRotate 4 2 = 3 ∧ finRotate 4 3 = 0 := by
  decide

/-- YM time is DT `x⁰`. -/
theorem time_toYM (x : DTCoord) : YangMills.time (toYM x) = x 0 := by
  simp only [YangMills.time, YangMills.timeAxis, toYM_apply]
  rw [show (Fin.last 3 : Fin 4) = 3 from rfl, finRotate_vals.2.2.2]

/-- YM spatial coordinates are DT `x¹, x², x³` (in order). -/
theorem spatial_toYM (x : DTCoord) (k : Fin 3) :
    YangMills.spatial (toYM x) k = x k.succ := by
  simp only [YangMills.spatial, PiLp.toLp_apply, toYM_apply]
  fin_cases k <;> simp [finRotate_vals.1, finRotate_vals.2.1, finRotate_vals.2.2.1]

lemma spatial_sq (x : DTCoord) :
    ‖YangMills.spatial (toYM x)‖ ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, spatial_toYM]
  rfl

/-- **Metric identity.** DT's 5D form at the edge `y = x⁴ = 0` is YM's Minkowski
square of the permuted point. -/
theorem minkowskiSquare_toYM (x : DTCoord) :
    YangMills.minkowskiSquare (toYM x) =
      DTWilliams.Minkowski5.Q5 (x 0) (x 1) (x 2) (x 3) 0 := by
  rw [YangMills.minkowskiSquare, time_toYM, spatial_sq, DTWilliams.Minkowski5.Q5]
  ring

/-- Spacelike in YM ↔ spacelike for DT's form at `y = 0`. -/
theorem spacelike_toYM (x : DTCoord) :
    toYM x ∈ YangMills.spacelike ↔ DTWilliams.Minkowski5.Q5 (x 0) (x 1) (x 2) (x 3) 0 < 0 := by
  simp only [YangMills.spacelike, Set.mem_setOf_eq, minkowskiSquare_toYM]

/-- Forward cone: `‖(x¹,x²,x³)‖ ≤ x⁰`. -/
theorem forwardCone_toYM (x : DTCoord) :
    toYM x ∈ YangMills.forwardCone ↔ Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ≤ x 0 := by
  simp only [YangMills.forwardCone, Set.mem_setOf_eq, time_toYM]
  rw [← spatial_sq, Real.sqrt_sq (norm_nonneg _)]

/-- `toYM` is also an isometry of the Euclidean metric (the lattice metric). -/
theorem euclidean_toYM (x : DTCoord) :
    ‖toYM x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, toYM_apply]
  rw [finRotate_vals.1, finRotate_vals.2.1, finRotate_vals.2.2.1, finRotate_vals.2.2.2]
  ring

/-- **Negative check.** Identifying DT coordinates with YM's slot by slot (no
permutation) gets the metric wrong: DT's unit time vector would be spacelike. -/
theorem naive_map_wrong :
    ∃ x : DTCoord, YangMills.minkowskiSquare (WithLp.toLp 2 x) ≠
      DTWilliams.Minkowski5.Q5 (x 0) (x 1) (x 2) (x 3) 0 := by
  refine ⟨![1, 0, 0, 0], ?_⟩
  have h1 : YangMills.time (WithLp.toLp 2 (![1, 0, 0, 0] : Fin 4 → ℝ)) = 0 := rfl
  have hq : DTWilliams.Minkowski5.Q5 ((![1, 0, 0, 0] : Fin 4 → ℝ) 0) ((![1, 0, 0, 0] : Fin 4 → ℝ) 1)
      ((![1, 0, 0, 0] : Fin 4 → ℝ) 2) ((![1, 0, 0, 0] : Fin 4 → ℝ) 3) 0 = 1 := by
    simp [DTWilliams.Minkowski5.Q5]
  rw [hq, YangMills.minkowskiSquare, h1]
  intro h
  nlinarith [sq_nonneg ‖YangMills.spatial (WithLp.toLp 2 (![1, 0, 0, 0] : Fin 4 → ℝ))‖]

end DTYM.Spacetime
