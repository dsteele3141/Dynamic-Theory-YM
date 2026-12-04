/-
  DT-YM bridge: a reflection-positive Euclidean free photon for DT's Maxwell sector

  DT recovers Maxwell's equations classically (ASSUMPTIONS E2, `seven_to_four_maxwell`):
  the U(1) gauge field. YM's free comparison model `YM.Maxwell.Free.Model F = freeTable F`
  (free Maxwell fields, one per colour direction) is proved to satisfy YM's full Euclidean
  `Hierarchy` (basic laws, spin, translations, reflection positivity, smoothing, growth
  caps) for EVERY gauge group, with no simplicity assumption (`YM.Maxwell.Free.hierarchy`).
  Here, for U(1):
  * `Uone`: U(1) as a YM `Gauge` (all 1×1 unitary matrices);
  * `Uone_lie_iff`, `Uone_lieDim`: its Lie algebra is iℝ, dimension 1 (one photon);
  * `dt_free_photon_hierarchy`: the free U(1) model satisfies YM's `Hierarchy`;
  * `dt_free_photon_correlator`: in that model, ⟨(¼F²)(x)(¼F²)(y)⟩ = 3/(π⁴|x−y|⁸), the
    standard free-photon value (YM's `wick_norm` at dimension 1).
  Scope: EUCLIDEAN (Osterwalder-Schrader-type) level. YM's reconstruction of a Wightman
  theory is tied to its interacting construction (`EveryPhase`), so the Wightman
  reconstruction of this free model is NOT formalised here. Free field: no charges.
-/

import YM.Next.MAXWELL.System
import YM.TraceExtension.Foundation.Constant

set_option autoImplicit false

noncomputable section

namespace DTYM.FreePhoton

open YM Matrix
open scoped Matrix.Norms.Frobenius

/-- U(1) as a YM gauge group: all 1×1 unitary matrices. -/
def Uone : Gauge where
  n := 0
  imageGroup := ⊤
  closed_imageGroup := by rw [Subgroup.coe_top]; exact isClosed_univ

/-- Every anti-Hermitian 1×1 matrix generates a one-parameter subgroup of U(1). -/
lemma skew_generates (X : Uone.Mat) (hX : star X = -X) : Uone.Generates X := by
  intro t
  have hs : t • X ∈ skewAdjoint Uone.Mat := by
    rw [skewAdjoint.mem_iff, star_smul, hX, star_trivial, smul_neg]
  have hu : NormedSpace.exp (t • X) ∈ unitary Uone.Mat :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hs
  refine ⟨⟨⟨NormedSpace.exp (t • X), hu⟩, Subgroup.mem_top _⟩, ?_⟩
  rfl

/-- The Lie algebra of `Uone` is the anti-Hermitian 1×1 matrices, `iℝ`. -/
theorem Uone_lie_iff (X : Uone.Mat) : X ∈ Uone.lie ↔ star X = -X :=
  ⟨fun h => Uone.generates_skew h, fun h => skew_generates X h⟩

/-- Coordinates `X ↦ Im X₀₀` on the Lie algebra of `Uone`. -/
def coordU : Uone.Alg →ₗ[ℝ] ℝ where
  toFun X := (X.1 0 0).im
  map_add' X Y := by simp
  map_smul' r X := by simp

lemma coordU_bijective : Function.Bijective coordU := by
  constructor
  · intro X Y h
    apply Subtype.ext
    have hX := (Uone_lie_iff X.1).mp X.2
    have hY := (Uone_lie_iff Y.1).mp Y.2
    have rX : (X.1 0 0).re = 0 := by
      have := congrFun (congrFun hX 0) 0
      simp [Matrix.star_apply, Complex.ext_iff] at this
      linarith
    have rY : (Y.1 0 0).re = 0 := by
      have := congrFun (congrFun hY 0) 0
      simp [Matrix.star_apply, Complex.ext_iff] at this
      linarith
    ext i j
    fin_cases i; fin_cases j
    exact Complex.ext (by simp [rX, rY]) h
  · intro r
    let X : Uone.Mat := Matrix.of fun _ _ => (r : ℂ) * Complex.I
    have hX : star X = -X := by
      ext i j
      fin_cases i; fin_cases j
      simp [X, Matrix.star_apply]
    exact ⟨⟨X, (Uone_lie_iff X).mpr hX⟩, by simp [coordU, X]⟩

/-- **One photon**: the Lie algebra of `Uone` has real dimension 1. -/
theorem Uone_lieDim : Uone.lieDim = 1 := by
  show Module.finrank ℝ Uone.Alg = 1
  rw [(LinearEquiv.ofBijective coordU coordU_bijective).finrank_eq, Module.finrank_self]

/-- **Free photon, Euclidean level.** YM's free Maxwell model for U(1) satisfies YM's full
Euclidean `Hierarchy`, including reflection positivity. -/
theorem dt_free_photon_hierarchy :
    (YM.Maxwell.Free.Model (YM.Labels.frames Uone)).Hierarchy :=
  YM.Maxwell.Free.hierarchy _

open YM.Trace StressFlux Labels Gauge Maxwell Tensor Analysis Function Set MeasureTheory
  Table Climb Wick in
/-- **The free photon's action-density correlator**: in YM's free U(1) model,
`⟨(¼F²)(x)(¼F²)(y)⟩ = 3/(π⁴|x − y|⁸)`. -/
theorem dt_free_photon_correlator {L : Register Uone} {x : Points 2} (hx : x 0 ≠ x 1) :
    quad (Bel L) x (fun _ => fromPol (Bel L) (square4 Uone)) =
      ((3 / Real.pi ^ 4 * (‖x 0 - x 1‖ ^ 8)⁻¹ : ℝ) : ℂ) := by
  rw [wick_norm hx, Uone_lieDim]
  norm_num

end DTYM.FreePhoton
