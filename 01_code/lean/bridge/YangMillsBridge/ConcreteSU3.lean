import Solution
import Construction
import YangMillsBridge.SU3

/-!
# SU(3) instance of the YM construction (DT-YM bridge, milestone 3)

Specialises the Apache-2.0 YM results (yang-mills-group/YM, commit 3456e5e) to the
defining representation of SU(3), following `ConcreteSU2.lean`.
-/

set_option autoImplicit false
noncomputable section
namespace DTYM
universe u v

/-- The defining complex three-dimensional representation of SU(3). -/
def su3 : YangMills.GaugeGroup :=
  let G := DTYM.SU3.SUthree
  ⟨G.n, G.imageGroup, G.closed_imageGroup, G.lie, fun _ => Iff.rfl⟩

theorem su3Simple : su3.IsSimple := DTYM.SU3.simple

/-- Public-interface statement for SU(3). -/
theorem su3Theory : ∃ C : YangMills.WilsonFamily su3, YangMills.WilsonRegularity C ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : YangMills.Hierarchy C, T.Properties (p ∘ q) :=
  YangMills.jointExistence su3 su3Simple

/-- The internal headline (full Wightman/OPE specification) for SU(3), penalty 1. -/
theorem su3Existence :
    type_of% (YM.Nonperturbative.existence.{u,v} DTYM.SU3.SUthree DTYM.SU3.simple 1 one_pos) :=
  YM.Nonperturbative.existence DTYM.SU3.SUthree DTYM.SU3.simple 1 one_pos

/-- The stronger construction witness for SU(3), penalty 1. -/
theorem su3Constructed :
    type_of% (YangMills.constructed.{u,v} su3 su3Simple 1 one_pos) :=
  YangMills.constructed su3 su3Simple 1 one_pos

end DTYM

#print axioms DTYM.su3Simple
#print axioms DTYM.su3Theory
#print axioms DTYM.su3Existence
#print axioms DTYM.su3Constructed
