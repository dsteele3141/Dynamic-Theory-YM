/-
  DT-YM bridge, milestone 6: DT's action-density observable on YM's lattice

  The DT pure-gauge sector's basic local gauge-invariant observable is its action
  density `½ Σ_a F^a_{μν} F^a_{μν}` (T_Q15, `su3_density`). Its lattice form, by
  `wilson_beta_matching`, is the plaquette energy at a site,
      e_x(U) = Σ_{μ<ν} (1 − Re tr U_p(x; μ, ν) / N),
  and YM's Wilson energy is exactly `Σ_x e_x` (`wilsonEnergy_eq_sum`).

  Proved: `e_x` satisfies, in YM's own formulation, the three conditions YM's
  `WilsonRegularity` imposes on every lattice insertion: continuity, invariance under
  YM's gauge action `U(x,i) ↦ t(x) U(x,i) t(x + e_i)⁻¹`, and local support on a fixed
  stencil (`actionDensity_admissible`).

  NOT proved (and not provable from YM's public interface): that `e_x` is one of the
  tokens of the constructed family, or that the reconstructed field
  `Hierarchy.centeredTrace` is the continuum limit of `e_x` (DT's tr 𝔉²). YM's tokens
  are internal (`C.book.Token`) and `centeredTrace := TraceExtension.center F` has no
  public identification. Stated as an open proposition in the bridge docs.
-/

import PublicWilson
import ChallengeSpec

set_option autoImplicit false

noncomputable section

namespace DTYM.Observables

open YangMills

variable {g : GaugeGroup} {l : ℕ+}

/-- DT's action density at a site, in YM's normalisation. -/
def actionDensity (U : Configuration g l) (x : Site l) : ℝ :=
  ∑ d : Directions,
    (1 - ((plaquette U x d.val.1 d.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ))

/-- YM's Wilson energy is the sum of the DT action density over sites. -/
theorem wilsonEnergy_eq_sum (U : Configuration g l) :
    wilsonEnergy U = ∑ x, actionDensity U x := by
  unfold wilsonEnergy actionDensity
  rw [Fintype.sum_prod_type]

/-- YM's lattice gauge action (as in `WilsonRegularity.invariant`). -/
def gaugeAct (t : Site l → g.image) (U : Configuration g l) : Configuration g l :=
  fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹

lemma plaquette_gaugeAct (t : Site l → g.image) (U : Configuration g l) (x : Site l)
    (i j : Axis) :
    plaquette (gaugeAct t U) x i j = t x * plaquette U x i j * (t x)⁻¹ := by
  simp only [plaquette, gaugeAct]
  rw [add_right_comm x (Pi.single i 1) (Pi.single j 1)]
  group

lemma trace_conj (t q : g.image) :
    ((t * q * t⁻¹).val.val).trace = (q.val.val).trace := by
  calc ((t * q * t⁻¹).val.val).trace = ((t * q).val.val * (t⁻¹).val.val).trace := rfl
    _ = ((t⁻¹).val.val * (t * q).val.val).trace := Matrix.trace_mul_comm _ _
    _ = ((t⁻¹ * (t * q)).val.val).trace := rfl
    _ = (q.val.val).trace := by rw [inv_mul_cancel_left]

/-- **Gauge invariance** under YM's gauge action. -/
theorem actionDensity_invariant (t : Site l → g.image) (U : Configuration g l) (x : Site l) :
    actionDensity (gaugeAct t U) x = actionDensity U x := by
  unfold actionDensity
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [plaquette_gaugeAct, trace_conj]

/-- **Continuity** in the link variables. -/
theorem actionDensity_continuous (x : Site l) :
    Continuous fun U : Configuration g l => actionDensity U x := by
  unfold actionDensity plaquette
  refine continuous_finsetSum _ fun d _ => ?_
  refine continuous_const.sub (Continuous.div_const ?_ _)
  refine Complex.continuous_re.comp (Continuous.matrix_trace ?_)
  refine continuous_subtype_val.comp (continuous_subtype_val.comp ?_)
  fun_prop

/-- **Locality**: `e_x` depends only on the links leaving `x` and the sites `x + e_i`. -/
theorem actionDensity_local (U V : Configuration g l) (x : Site l)
    (h : ∀ i j : Axis, U (x, i) = V (x, i) ∧ U (x + Pi.single i 1, j) = V (x + Pi.single i 1, j)) :
    actionDensity U x = actionDensity V x := by
  unfold actionDensity plaquette
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [(h d.val.1 d.val.2).1, (h d.val.1 d.val.2).2, (h d.val.2 d.val.1).1,
    (h d.val.2 d.val.1).2]

/-- The complex-valued insertion `x ↦ e_x` YM's families use. -/
def insertion (x : Site l) (U : Configuration g l) : ℂ := (actionDensity U x : ℂ)

/-- **Admissibility.** The DT action-density insertion satisfies YM's
`WilsonRegularity` conditions on insertions: continuity, gauge invariance in YM's
exact form, and locality (stencil `{0} ∪ {e_i}`, with every link `(y, i)` whose
base `y` is in the stencil). -/
theorem actionDensity_admissible (x : Site l) :
    Continuous (insertion (g := g) x) ∧
    (∀ (t : Site l → g.image) (U : Configuration g l),
      insertion x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) = insertion x U) ∧
    (∀ U V : Configuration g l,
      (∀ e : Site l × Axis, (e.1 = x ∨ ∃ i, e.1 = x + Pi.single i 1) → U e = V e) →
        insertion x U = insertion x V) := by
  refine ⟨Complex.continuous_ofReal.comp (actionDensity_continuous x), fun t U => ?_,
    fun U V h => ?_⟩
  · exact congrArg (fun r : ℝ => (r : ℂ)) (actionDensity_invariant t U x)
  · refine congrArg (fun r : ℝ => (r : ℂ)) (actionDensity_local U V x fun i j => ⟨?_, ?_⟩)
    · exact h (x, i) (Or.inl rfl)
    · exact h (x + Pi.single i 1, j) (Or.inr ⟨i, rfl⟩)

end DTYM.Observables
