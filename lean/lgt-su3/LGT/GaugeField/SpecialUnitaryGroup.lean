/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
SU(n) port of `LGT.GaugeField.UnitaryGroup` (Michael R. Douglas).

# The special unitary group SU(n) as a gauge group

Everything the strong-coupling mass-gap theorem needs, for Mathlib's
`Matrix.specialUnitaryGroup (Fin n) ℂ` (which Mathlib equips only with a
`Group` structure):

* `instHasGaugeTraceSpecialUnitaryGroup` -- fundamental representation
* `specialUnitaryGroup_gaugeReTr_le`, `specialUnitaryGroup_gaugeReTr_neg_le` -- `|Re Tr g| ≤ n`
* `specialUnitaryGroup_rep_continuous`
* `IsTopologicalGroup`, `CompactSpace`, `SecondCountableTopology`, Borel structure
* `suHaar n` -- the genuine (left-invariant) Haar probability measure,
  and `instHasHaarProbabilitySpecialUnitaryGroup`.
-/

import LGT.GaugeField.UnitaryGroup

open Matrix Complex Finset MeasureTheory Measure TopologicalSpace

noncomputable section

variable (n : ℕ)

/-- Shorthand for SU(n) as a type. -/
abbrev SU := Matrix.specialUnitaryGroup (Fin n) ℂ

/-- An element of SU(n), viewed in U(n). -/
def SU.toU (g : SU n) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨g.val, ((Matrix.mem_specialUnitaryGroup_iff).mp g.2).1⟩

lemma SU.det_eq_one (g : SU n) : g.val.det = 1 :=
  ((Matrix.mem_specialUnitaryGroup_iff).mp g.2).2

/-- The inclusion `SU(n) → M_n(ℂ)` as a monoid homomorphism. -/
def specialUnitaryGroupIncl : SU n →* Matrix (Fin n) (Fin n) ℂ where
  toFun U := U.val
  map_one' := rfl
  map_mul' _ _ := rfl

instance instHasGaugeTraceSpecialUnitaryGroup : HasGaugeTrace (SU n) n where
  rep := specialUnitaryGroupIncl n

/-- The SU(n) trace is the U(n) trace of the same matrix. -/
lemma specialUnitaryGroup_gaugeReTr_eq (g : SU n) :
    gaugeReTr (SU n) n g = gaugeReTr (Matrix.unitaryGroup (Fin n) ℂ) n (SU.toU n g) := rfl

theorem specialUnitaryGroup_gaugeReTr_le (g : SU n) : gaugeReTr (SU n) n g ≤ ↑n := by
  rw [specialUnitaryGroup_gaugeReTr_eq]; exact unitaryGroup_gaugeReTr_le n _

theorem specialUnitaryGroup_gaugeReTr_neg_le (g : SU n) : -↑n ≤ gaugeReTr (SU n) n g := by
  rw [specialUnitaryGroup_gaugeReTr_eq]; exact unitaryGroup_gaugeReTr_neg_le n _

/-! ### Topology -/

theorem specialUnitaryGroup_rep_continuous :
    Continuous (HasGaugeTrace.rep (G := SU n) (n := n)) :=
  continuous_subtype_val

instance instContinuousInvSpecialUnitaryGroup : ContinuousInv (SU n) where
  continuous_inv := by
    refine continuous_induced_rng.2 ?_
    show Continuous fun g : SU n => star g.val
    exact continuous_star.comp continuous_subtype_val

instance instIsTopologicalGroupSpecialUnitaryGroup : IsTopologicalGroup (SU n) where
  toContinuousMul := inferInstance
  toContinuousInv := inferInstance

/-- The carrier of SU(n) is closed in `M_n(ℂ)`. -/
lemma specialUnitaryGroup_isClosed :
    IsClosed ((Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))) := by
  have h : ((Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))) =
      (unitaryGroup (Fin n) ℂ : Set _) ∩ (fun A : Matrix (Fin n) (Fin n) ℂ => A.det) ⁻¹' {1} := by
    ext A; simp [Matrix.mem_specialUnitaryGroup_iff]
  rw [h]
  exact isClosed_unitary.inter (isClosed_singleton.preimage (continuous_id.matrix_det))

lemma specialUnitaryGroup_subset_closedBall :
    ((Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))) ⊆
      (Metric.closedBall (0 : ℂ) 1).matrix := by
  intro A hA i j
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact unitaryGroup_entry_norm_le n (SU.toU n ⟨A, hA⟩) i j

instance instCompactSpaceSpecialUnitaryGroup : CompactSpace (SU n) :=
  isCompact_iff_compactSpace.mp
    (IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1).matrix
      (specialUnitaryGroup_isClosed n) (specialUnitaryGroup_subset_closedBall n))

instance instSecondCountableTopologySpecialUnitaryGroup : SecondCountableTopology (SU n) :=
  Topology.IsInducing.secondCountableTopology (f := Subtype.val) ⟨rfl⟩

/-! ### Haar probability measure -/

instance instMeasurableSpaceSpecialUnitaryGroup : MeasurableSpace (SU n) := borel _

instance instBorelSpaceSpecialUnitaryGroup : BorelSpace (SU n) := ⟨rfl⟩

private def specialUnitaryGroupUniv : PositiveCompacts (SU n) where
  toCompacts := ⟨Set.univ, isCompact_univ⟩
  interior_nonempty' := by rw [interior_univ]; exact Set.univ_nonempty

/-- The Haar probability measure on SU(n). -/
def suHaar : Measure (SU n) := haarMeasure (specialUnitaryGroupUniv n)

instance instIsProbabilityMeasureSuHaar : IsProbabilityMeasure (suHaar n) := by
  constructor
  show suHaar n Set.univ = 1
  unfold suHaar
  have h := haarMeasure_self (G := SU n) (K₀ := specialUnitaryGroupUniv n)
  simpa [specialUnitaryGroupUniv] using h

/-- `suHaar` really is a Haar measure (left-invariant). -/
instance instIsMulLeftInvariantSuHaar : (suHaar n).IsMulLeftInvariant := by
  unfold suHaar; infer_instance

instance instHasHaarProbabilitySpecialUnitaryGroup : HasHaarProbability (SU n) where
  haar := suHaar n
  isProb := instIsProbabilityMeasureSuHaar n

end
