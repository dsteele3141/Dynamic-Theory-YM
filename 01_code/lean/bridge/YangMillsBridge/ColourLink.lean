import YangMillsBridge.SU3
import Layer3.Lean.T_Q14_ColourCommutant

/-!
# DT colour symmetry = SUthree (DT-YM bridge, step 3b)

`DTColour` (Mathlib-only, identical copy compiled in DT on Lean v4.34.1) shows the
unitary symmetries of DT's colour field `Γ j = γ j ⊗ 1₃` are exactly `1₄ ⊗ V`,
`V ∈ U(3)`. Here: those with unit colour determinant are exactly `SUthree`, the gauge
group to which `ConcreteSU3` applies the YM construction.
-/

set_option autoImplicit false
noncomputable section
namespace DTYM
open Matrix

theorem dt_colour_symmetry_eq_SUthree (U : DTWilliams.Colour.B) :
    (U ∈ unitary DTWilliams.Colour.B ∧ (∀ j, Commute (DTWilliams.Colour.Γ j) U) ∧ (U 0 0).det = 1) ↔
      ∃ g ∈ SU3.SUthree.imageGroup, U = Matrix.scalar (Fin 4) (g.val : DTWilliams.Colour.M3) := by
  constructor
  · rintro ⟨hu, hc, hd⟩
    obtain ⟨V, rfl⟩ := (DTWilliams.Colour.commutant U).mp hc
    have hV : V ∈ unitary DTWilliams.Colour.M3 := (DTWilliams.Colour.unitary_iff V).mp hu
    refine ⟨⟨V, hV⟩, ?_, rfl⟩
    change V.det = 1
    simpa [Matrix.scalar_apply] using hd
  · rintro ⟨g, hg, rfl⟩
    refine ⟨(DTWilliams.Colour.unitary_iff _).mpr g.property, (DTWilliams.Colour.commutant _).mpr ⟨_, rfl⟩, ?_⟩
    have h : (g.val : DTWilliams.Colour.M3).det = 1 := hg
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq]; exact h

end DTYM

#print axioms DTYM.dt_colour_symmetry_eq_SUthree
#print axioms DTWilliams.Colour.commutant
#print axioms DTWilliams.Colour.clifford
