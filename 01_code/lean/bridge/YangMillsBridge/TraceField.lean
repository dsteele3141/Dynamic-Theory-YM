/-
  DT-YM bridge: the free comparison field of YM's trace test is DT's action density (P2)

  YM's non-free trace test is about Θ, the trace of the reconstructed stress tensor. YM's
  RG theorems compare the rescaled Θ with a FREE comparison field `square4`, defined in
  YM as `(1/4) • Σ_{i,j} pair G i j i j`, i.e. ¼ Σ_{μν} F^a_{μν} F^a_{μν}: DT's adopted
  Lagrangian density (T_Q15) in the canonical normalisation.

  Here, for DT's colour group (`SUthree`):
  * `su3_lieDim`: YM's `lieDim` is 8;
  * `square4_su3`: the comparison field is ¼ Σ F^aF^a (YM's definition, by `rfl`);
  * `dt_free_density_correlator`: its free two-point function is
    `24 / (π⁴ |x − y|⁸)` (YM's `wick_norm` at dim su(3) = 8).
  Independent check of the normalisation: `scripts/free_F2_normalisation.sage`
  (⟨F²F²⟩ = 48 dim/(π⁴x⁸), so ⟨(¼F²)(¼F²)⟩ = 3 dim/(π⁴x⁸)).
  * `su3_d2`, `su3_four_d2`: the coefficient in YM's RG comparison `Scribe.goal`
    (rescaled Θ → `4 d₂ · square4`) is `d₂ = −33/(16π²)` for SU(3), and `4 d₂ = −2b₀`.
  `Scribe` itself is not restated: it is phrased in ~8 YM-internal objects (scaling
  sequences, ultrafilters, certificates) that YM's public interface does not expose.
-/

import YM.TraceExtension.Foundation.Constant
import YangMillsBridge.Existence
import YangMillsBridge.OneLoop
import YM.TraceExtension.Chart.Nectar

set_option autoImplicit false

noncomputable section

namespace DTYM.TraceField

open YM YM.Trace StressFlux Labels Gauge Maxwell Tensor Analysis Function Set MeasureTheory
  Table Climb Wick DTYM.SU3

/-- YM's Lie-algebra dimension for DT's colour group is 8. -/
theorem su3_lieDim : SUthree.lieDim = 8 := DTYM.Existence.su3_finrank

/-- YM's free comparison field for DT's colour group is ¼ Σ_{μν} F^a_{μν} F^a_{μν}. -/
theorem square4_su3 :
    square4 SUthree = (1 / 4 : ℝ) • ∑ i, ∑ j, pair SUthree i j i j := rfl

/-- **The free two-point function of DT's action density for SU(3).** For every free
comparison register and every pair of distinct points,
`⟨(¼F^aF^a)(x) (¼F^aF^a)(y)⟩_free = 24 / (π⁴ |x − y|⁸)`. -/
theorem dt_free_density_correlator {L : Register SUthree} {x : Points 2} (hx : x 0 ≠ x 1) :
    quad (Bel L) x (fun _ => fromPol (Bel L) (square4 SUthree)) =
      ((24 / Real.pi ^ 4 * (‖x 0 - x 1‖ ^ 8)⁻¹ : ℝ) : ℂ) := by
  rw [wick_norm hx, su3_lieDim]
  norm_num

/-- **The trace-anomaly coefficient for DT's colour group.** YM's `Scribe.goal` sends the
rescaled stress trace to `(4 · d2 G) • OScale`, with `OScale` the field `square4`
(¼ Σ F^aF^a) and `d2 G = forceR G = −slopeConstant/4 = −b₀/2`. For SU(3), with
`su3_casimir = 18`: `d2 = −33/(16π²)`. -/
theorem su3_d2 : YM.Trace.Over.d2 SUthree = -33 / (16 * Real.pi ^ 2) := by
  show -(11 * SUthree.casimir / (24 * Real.pi ^ 2)) / 4 = _
  rw [DTYM.OneLoop.su3_casimir]
  have : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- `4 d2 = −(2 b₀)`: the anomaly coefficient is minus YM's running slope
(`2 b₀ = 33/(4π²)`), i.e. Θ ≈ (β(g)/2g) F^aF^a at one loop. -/
theorem su3_four_d2 : 4 * YM.Trace.Over.d2 SUthree = -(2 * Pert.Asymptotics.b0 SUthree) := by
  rw [su3_d2, DTYM.OneLoop.su3_slope]
  ring

end DTYM.TraceField
