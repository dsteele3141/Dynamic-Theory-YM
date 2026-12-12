-- Explainer check for the DT-YM paper (not part of the paper's code). Compile inside lean/lgt-su3 at
-- commit 296561f with `lake env lean webpages/lean/GibbsUnique.lean`.
import LGT.General.GenStrongCoupling

/-!
# Uniqueness of the Gibbs measure on a finite periodic lattice

On a finite lattice, the DLR condition for the region Λ = every link says
μ(A) = ∫ γ(univ, σ)(A) dμ(σ). Nothing lies outside Λ, so (by the specification's own
consistency axiom) γ(univ, σ) does not depend on σ, and μ(A) is a fixed number.
Hence there is at most one Gibbs measure, at every coupling β; no smallness is needed.
-/

open MeasureTheory

namespace Explainer.DLR

/-- On a finite index set, a Gibbs specification has at most one Gibbs measure. -/
theorem gibbs_unique_finite {I S : Type*} [DecidableEq I] [Fintype I]
    [MeasurableSpace S] (γ : GibbsSpec I S)
    (μ₁ μ₂ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : IsGibbsMeasure γ μ₁) (h₂ : IsGibbsMeasure γ μ₂) : μ₁ = μ₂ := by
  have hconst : ∀ σ τ : SpinConfig I S,
      γ.condDist Finset.univ σ = γ.condDist Finset.univ τ :=
    fun σ τ => γ.consistent _ σ τ (fun x hx => absurd (Finset.mem_univ x) hx)
  ext A hA
  have e₁ := h₁.dlr Finset.univ A hA
  have e₂ := h₂.dlr Finset.univ A hA
  obtain ⟨σ₀⟩ : Nonempty (SpinConfig I S) := ⟨fun i => (μ₁.nonempty_of_neZero).some i⟩
  simp only [hconst _ σ₀, integral_const, smul_eq_mul, one_mul, probReal_univ] at e₁ e₂
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), e₁, e₂]

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable [SecondCountableTopology G] [HasHaarProbability G]
variable (d N : ℕ) [Fintype (LatticeLink d N)] [DecidableEq (LatticeLink d N)]

/-- The lattice measure with weight w (for example the Wilson weight e^{−βS}) is the
only probability measure with its single-region conditionals: any μ satisfying DLR
for `genSpec` equals `genMeasure`. -/
theorem genMeasure_unique (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hw_cont : Continuous w) (M : ℝ) (hw_le : ∀ U, w U ≤ M)
    (μ : Measure (GaugeConnection G d N)) (hP : IsProbabilityMeasure μ)
    (hμ : @IsGibbsMeasure _ _ _ _ (genSpec G d N w hw_pos hw_cont M hw_le) μ hP) :
    μ = genMeasure G d N w :=
  @gibbs_unique_finite _ _ _ _ _ _ μ _ hP
    (genMeasure_isProbabilityMeasure G d N w hw_pos
      (genW_integrable G d N w hw_pos hw_cont M hw_le) hw_cont.measurable)
    hμ (genSpec_isGibbs G d N w hw_pos hw_cont M hw_le)

/-- With the Wilson weight, `genMeasure` is the Yang–Mills measure `ymMeasure` whose
correlations step A bounds. -/
theorem genMeasure_wilson (n : ℕ) [HasGaugeTrace G n] (β : ℝ)
    (plaq : Finset (LatticePlaquette d N)) :
    genMeasure G d N (fun U => boltzmannWeight G n d N β U plaq) = ymMeasure G n d N β plaq := by
  rfl

end Explainer.DLR

#print axioms Explainer.DLR.gibbs_unique_finite
#print axioms Explainer.DLR.genMeasure_unique
#print axioms Explainer.DLR.genMeasure_wilson
