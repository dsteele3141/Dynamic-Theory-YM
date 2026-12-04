/-
Copyright (c) 2026 Michael R. Douglas; SU(n) port and general-action version 2026 dsteele3141.
Released under Apache 2.0 license as described in the file LICENSE.

# Unitary gauge for the lattice gauge–Higgs model

A fixed-length Higgs field in the fundamental of SU(2) is a unit vector of `ℂ²`, i.e. an
element of `S³ ≅ SU(2)`, and the uniform measure on `S³` is the Haar measure. So we model
the Higgs field as a `G`-valued field `φ` on sites, with product Haar measure, transforming
as `φ(x) ↦ g(x) φ(x)` while links transform as `U_l ↦ g(x) U_l g(x+μ)⁻¹`.

Main results:
- `measurePreserving_gaugeTransform`: gauge transformations preserve the product Haar
  measure on links (for a bi-invariant Haar measure).
- `suHaar_biInvariant`: the Haar probability measure on `SU(n)` is bi-invariant
  (right-invariance from uniqueness of Haar probability measures).
- `unitary_gauge_integral`, `unitary_gauge_iterated`: for a jointly gauge-invariant
  integrand, integrating the links at fixed `φ` gives the same as at `φ = 1`, so the Higgs
  integral drops out.
- `higgsHopping_gauge_invariant`, `higgsHopping_unitary`: the hopping action
  `−κ ∑_l Re tr(φ(x)⁻¹ U_l φ(x+μ))` is gauge invariant and equals the single-link sum
  `∑_l (−κ Re tr U_l)` at `φ = 1`.
- `gaugeHiggsExpect_unitary`: the gauge–Higgs expectation of a gauge-invariant observable
  equals the expectation in the pure link model with weight `exp(−S − ∑_l (−κ Re tr U_l))`.
  Together with `gen_covariance_decay_withLinks` (SiteTerms), this gives clustering of
  gauge-invariant observables in the gauge–Higgs model wherever the pure gauge action
  satisfies the Dobrushin condition, for every hopping `κ`.
-/

import LGT.General.SiteTerms
import LGT.WilsonAction.GaugeInvariance
import LGT.GaugeField.SpecialUnitaryGroup

set_option linter.unusedSectionVars false

open MeasureTheory GaussianField

section General

variable (G : Type*) [Group G] [MeasurableSpace G] [HasHaarProbability G]
variable (d N : ℕ) [Fintype (LatticeLink d N)] [Fintype (FinLatticeSites d N)]

/-- The Haar probability measure is invariant under left and right multiplication. -/
def HaarBiInvariant : Prop :=
  (∀ a : G, MeasurePreserving (fun x => a * x) (haarG G) (haarG G)) ∧
    (∀ a : G, MeasurePreserving (fun x => x * a) (haarG G) (haarG G))

/-- A fixed-length Higgs field: one group element per site. -/
abbrev HiggsField := FinLatticeSites d N → G

/-- Product Haar measure on Higgs configurations. -/
noncomputable def higgsHaar : Measure (HiggsField G d N) :=
  Measure.pi (fun _ : FinLatticeSites d N => haarG G)

instance : IsProbabilityMeasure (higgsHaar G d N) := by
  unfold higgsHaar; infer_instance

variable {G d N}

/-- Gauge action on the Higgs field: `φ(x) ↦ g(x) φ(x)`. -/
def higgsGauge (g : GaugeTransform G d N) (φ : HiggsField G d N) : HiggsField G d N :=
  fun x => g x * φ x

/-- **Gauge transformations preserve the product Haar measure on links.** -/
theorem measurePreserving_gaugeTransform (hG : HaarBiInvariant G) (g : GaugeTransform G d N) :
    MeasurePreserving (gaugeTransformConnection g) (productHaar G d N) (productHaar G d N) := by
  have h : ∀ l : LatticeLink d N,
      MeasurePreserving (fun x => g l.site * x * (g l.target)⁻¹) (haarG G) (haarG G) :=
    fun l => (hG.2 (g l.target)⁻¹).comp (hG.1 (g l.site))
  exact measurePreserving_pi (fun _ => haarG G) (fun _ => haarG G) h

/-- A gauge transformation as a measurable equivalence of link configurations. -/
def gaugeTransformEquiv (hG : HaarBiInvariant G) (g : GaugeTransform G d N) :
    GaugeConnection G d N ≃ᵐ GaugeConnection G d N where
  toFun := gaugeTransformConnection g
  invFun := gaugeTransformConnection (fun x => (g x)⁻¹)
  left_inv U := funext fun l => by simp only [gaugeTransformConnection]; group
  right_inv U := funext fun l => by simp only [gaugeTransformConnection]; group
  measurable_toFun := (measurePreserving_gaugeTransform hG g).measurable
  measurable_invFun := (measurePreserving_gaugeTransform hG (fun x => (g x)⁻¹)).measurable

/-- Integrals over links are invariant under gauge transformations. -/
theorem integral_gaugeTransform (hG : HaarBiInvariant G) (g : GaugeTransform G d N)
    (f : GaugeConnection G d N → ℝ) :
    ∫ U, f (gaugeTransformConnection g U) ∂(productHaar G d N) =
      ∫ U, f U ∂(productHaar G d N) :=
  (measurePreserving_gaugeTransform hG g).integral_comp
    (gaugeTransformEquiv hG g).measurableEmbedding f

/-- Joint gauge invariance of a function of links and Higgs field. -/
def IsJointGaugeInvariant (F : GaugeConnection G d N → HiggsField G d N → ℝ) : Prop :=
  ∀ (g : GaugeTransform G d N) U φ, F (gaugeTransformConnection g U) (higgsGauge g φ) = F U φ

/-- Pointwise unitary gauge: the transformation `g = φ⁻¹` sends `φ` to `1`. -/
theorem unitary_gauge_pointwise {F : GaugeConnection G d N → HiggsField G d N → ℝ}
    (hF : IsJointGaugeInvariant F) (U : GaugeConnection G d N) (φ : HiggsField G d N) :
    F U φ = F (gaugeTransformConnection (fun x => (φ x)⁻¹) U) 1 := by
  have h := hF (fun x => (φ x)⁻¹) U φ
  have h1 : higgsGauge (fun x => (φ x)⁻¹) φ = 1 :=
    funext fun x => by simp [higgsGauge]
  rw [h1] at h
  exact h.symm

/-- **Unitary gauge.** For a jointly gauge-invariant integrand, the link integral at any
fixed Higgs configuration equals the link integral at `φ = 1`. -/
theorem unitary_gauge_integral (hG : HaarBiInvariant G)
    {F : GaugeConnection G d N → HiggsField G d N → ℝ} (hF : IsJointGaugeInvariant F)
    (φ : HiggsField G d N) :
    ∫ U, F U φ ∂(productHaar G d N) = ∫ U, F U 1 ∂(productHaar G d N) := by
  calc ∫ U, F U φ ∂(productHaar G d N)
      = ∫ U, (fun V => F V 1) (gaugeTransformConnection (fun x => (φ x)⁻¹) U)
          ∂(productHaar G d N) := by
        congr 1; funext U; exact unitary_gauge_pointwise hF U φ
    _ = ∫ U, F U 1 ∂(productHaar G d N) :=
        integral_gaugeTransform hG (fun x => (φ x)⁻¹) (fun V => F V 1)

/-- **The Higgs integral drops out.** -/
theorem unitary_gauge_iterated (hG : HaarBiInvariant G)
    {F : GaugeConnection G d N → HiggsField G d N → ℝ} (hF : IsJointGaugeInvariant F) :
    ∫ φ, (∫ U, F U φ ∂(productHaar G d N)) ∂(higgsHaar G d N) =
      ∫ U, F U 1 ∂(productHaar G d N) := by
  simp only [unitary_gauge_integral hG hF]
  simp

section Hopping

variable (n : ℕ) [HasGaugeTrace G n]

/-- The Higgs hopping action `−κ ∑_l Re tr(φ(x)⁻¹ U_l φ(x+μ))`. -/
def higgsHopping (κ : ℝ) (U : GaugeConnection G d N) (φ : HiggsField G d N) : ℝ :=
  -κ * ∑ l : LatticeLink d N, gaugeReTr G n ((φ l.site)⁻¹ * U l * φ l.target)

/-- The hopping action is gauge invariant. -/
theorem higgsHopping_gauge_invariant (κ : ℝ) :
    IsJointGaugeInvariant (higgsHopping (G := G) (d := d) (N := N) n κ) := by
  intro g U φ
  simp only [higgsHopping, gaugeTransformConnection, higgsGauge]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  group

/-- One single-link term of the hopping action in unitary gauge. -/
def hopLink (κ : ℝ) (l : LatticeLink d N) (U : GaugeConnection G d N) : ℝ :=
  -κ * gaugeReTr G n (U l)

/-- Each unitary-gauge hopping term depends on one link only. -/
theorem hopLink_local (κ : ℝ) (l : LatticeLink d N) (U V : GaugeConnection G d N)
    (h : U l = V l) : hopLink n κ l U = hopLink n κ l V := by
  simp only [hopLink, h]

/-- In unitary gauge the hopping action is a sum of single-link terms. -/
theorem higgsHopping_unitary (κ : ℝ) (U : GaugeConnection G d N) :
    higgsHopping n κ U 1 = ∑ l, hopLink n κ l U := by
  simp [higgsHopping, hopLink, Finset.mul_sum]

/-- Gauge–Higgs expectation of `f` with gauge action `S` and hopping `κ`
(Higgs integrated last). -/
noncomputable def gaugeHiggsExpect (S : GaugeConnection G d N → ℝ) (κ : ℝ)
    (f : GaugeConnection G d N → HiggsField G d N → ℝ) : ℝ :=
  (∫ φ, (∫ U, f U φ * Real.exp (-(S U + higgsHopping n κ U φ)) ∂(productHaar G d N))
      ∂(higgsHaar G d N)) /
    (∫ φ, (∫ U, Real.exp (-(S U + higgsHopping n κ U φ)) ∂(productHaar G d N))
      ∂(higgsHaar G d N))

/-- **Gauge–Higgs expectations are pure-link expectations with single-link terms.** For a
gauge-invariant action `S` and a jointly gauge-invariant observable `f`, the gauge–Higgs
expectation equals `genExpect` with weight `exp(−S − ∑_l hopLink l)`, of `f(·, 1)`. -/
theorem gaugeHiggsExpect_unitary (hG : HaarBiInvariant G) {S : GaugeConnection G d N → ℝ}
    (hS : IsGaugeInvariant S) (κ : ℝ) {f : GaugeConnection G d N → HiggsField G d N → ℝ}
    (hf : IsJointGaugeInvariant f) :
    gaugeHiggsExpect n S κ f =
      genExpect G d N (fun U => Real.exp (-(S U + ∑ l, hopLink n κ l U))) (fun U => f U 1) := by
  have h1 := unitary_gauge_iterated hG
    (F := fun U φ => f U φ * Real.exp (-(S U + higgsHopping n κ U φ)))
    (fun g U φ => by
      simp only [hS g U, hf g U φ, higgsHopping_gauge_invariant n κ g U φ])
  have h2 := unitary_gauge_iterated hG
    (F := fun U φ => Real.exp (-(S U + higgsHopping n κ U φ)))
    (fun g U φ => by simp only [hS g U, higgsHopping_gauge_invariant n κ g U φ])
  unfold gaugeHiggsExpect genExpect genZ
  rw [h1, h2]
  simp only [higgsHopping_unitary]

end Hopping

end General

section SU

variable (n : ℕ)

/-- **The Haar probability measure on `SU(n)` is bi-invariant.** Right-invariance: the image
under `· * a` is again a Haar probability measure, and such measures are unique. -/
theorem suHaar_biInvariant : HaarBiInvariant (SU n) := by
  show (∀ a : SU n, MeasurePreserving (fun x => a * x) (suHaar n) (suHaar n)) ∧
    ∀ a : SU n, MeasurePreserving (fun x => x * a) (suHaar n) (suHaar n)
  haveI : (suHaar n).IsHaarMeasure := by unfold suHaar; infer_instance
  refine ⟨fun a => ⟨measurable_const_mul a, Measure.IsMulLeftInvariant.map_mul_left_eq_self a⟩,
    fun a => ⟨measurable_mul_const a, ?_⟩⟩
  haveI : IsProbabilityMeasure (Measure.map (· * a) (suHaar n)) :=
    Measure.isProbabilityMeasure_map (measurable_mul_const a).aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end SU
