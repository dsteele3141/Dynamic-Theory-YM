/-
Copyright (c) 2026 Michael R. Douglas; SU(n) port and general-action version 2026 dsteele3141.
Released under Apache 2.0 license as described in the file LICENSE.

# Gibbs specification for a general positive weight

The Wilson-specific layer `YMMeasure`/`YMSpec`/`YMIsGibbs` with the Boltzmann weight
`exp(-S_Wilson)` replaced by an arbitrary positive measurable weight
`w : GaugeConnection G d N → ℝ`.  The proofs are those of the Wilson files with
`boltzmannWeight_pos` replaced by the hypothesis `hw_pos`; the gluing and Fubini lemmas,
which do not see the weight, are reused from those files.

Main results: `genGibbsSpec` (the specification), `genMeasure_isGibbs` (the
finite-volume measure `w · Haar / Z` is Gibbs for it).
-/

import LGT.Gibbs.YMIsGibbs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable [HasHaarProbability G]
variable (d N : ℕ) [Fintype (LatticeLink d N)]
variable [DecidableEq (LatticeLink d N)]


/-! ## Partition function -/

/-- The partition function: Z = ∫ exp(-S(U)) dμ_Haar(U).
This is the normalizing constant for the YM measure. -/
def genZ (w : GaugeConnection G d N → ℝ) : ℝ :=
  ∫ U, w U ∂(productHaar G d N)


/-- **The partition function is positive.**

Z > 0 because the integrand is strictly positive everywhere and the product
Haar measure is a probability measure. -/
theorem genZ_pos (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hIntegrable : Integrable (fun U => w U)
        (productHaar G d N)) :
    0 < genZ G d N w := by
  unfold genZ
  have hsupp : Function.support (fun U => w U) = Set.univ :=
    Set.eq_univ_of_forall (fun U => (hw_pos U).ne')
  rw [integral_pos_iff_support_of_nonneg (fun U => (hw_pos U).le) hIntegrable, hsupp]
  simp

/-! ## The Yang-Mills probability measure -/

/-- **The Yang-Mills probability measure.**

μ_YM has density (1/Z) · exp(-S(U)) with respect to the product
Haar measure on G^{links}.

This is the finite-volume Gibbs measure for the Wilson lattice
gauge theory. -/
def genDensity (w : GaugeConnection G d N → ℝ) (U : GaugeConnection G d N) : ℝ :=
  w U / genZ G d N w

/-- The YM expectation: ⟨f⟩ = (1/Z) ∫ f · exp(-S) dμ_Haar. -/
def genExpect (w : GaugeConnection G d N → ℝ) (f : GaugeConnection G d N → ℝ) : ℝ :=
  (∫ U, f U * w U ∂(productHaar G d N)) /
  genZ G d N w

/-- ⟨1⟩ = 1 (the expectation of the constant 1 is 1). -/
theorem genExpect_one (w : GaugeConnection G d N → ℝ) (hZ : genZ G d N w ≠ 0) :
    genExpect G d N w (fun _ => 1) = 1 := by
  unfold genExpect genZ
  simp only [one_mul]
  exact div_self hZ

/-! ## The Yang-Mills measure as a `Measure` on gauge configurations

We package the finite-volume Boltzmann-weighted probability
distribution as an honest `Measure`, so it plugs into the abstract
`IsGibbsMeasure` framework in `markov-semigroups`. This is W1' of
`PLAN_PHASE3.md`. -/

/-- The Yang-Mills probability measure:
`μ_YM = (1/Z) · exp(-S) · productHaar`. -/
def genMeasure (w : GaugeConnection G d N → ℝ) :
    Measure (GaugeConnection G d N) :=
  (productHaar G d N).withDensity
    (fun U => ENNReal.ofReal (genDensity G d N w U))

/-- `genDensity` is nonnegative. -/
theorem genDensity_nonneg (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hIntegrable : Integrable (fun U => w U)
        (productHaar G d N))
    (U : GaugeConnection G d N) :
    0 ≤ genDensity G d N w U := by
  unfold genDensity
  have hZ : 0 < genZ G d N w :=
    genZ_pos G d N w hw_pos hIntegrable
  exact div_nonneg (hw_pos U).le hZ.le

/-- `genExpect f = ∫ f ∂genMeasure` for integrable `f`.

This is the bridge: ratios of Haar integrals become a single
integral against `genMeasure`. -/
theorem genExpect_eq_integral_genMeasure
    (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hIntegrable_w : Integrable (fun U => w U)
        (productHaar G d N))
    (hw_meas : Measurable (fun U => w U))
    (f : GaugeConnection G d N → ℝ)
    (_hf_meas : Measurable f)
    (_hfw_integrable : Integrable (fun U => f U * w U)
        (productHaar G d N)) :
    genExpect G d N w f = ∫ U, f U ∂(genMeasure G d N w) := by
  have hZ_pos : 0 < genZ G d N w :=
    genZ_pos G d N w hw_pos hIntegrable_w
  have hZ_ne : genZ G d N w ≠ 0 := hZ_pos.ne'
  -- Integral of f against `withDensity (ofReal (w/Z))` = ∫ f · (w/Z) ∂productHaar
  have hdens_meas : Measurable
      (fun U => ENNReal.ofReal (genDensity G d N w U)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold genDensity
    exact hw_meas.div_const _
  have hdens_nn : ∀ U, 0 ≤ genDensity G d N w U :=
    fun U => genDensity_nonneg G d N w hw_pos
      hIntegrable_w U
  -- Rewrite ∫ f d(withDensity (ofReal dens)) = ∫ f · dens dHaar.
  have hstep :
      ∫ U, f U ∂(genMeasure G d N w) =
        ∫ U, genDensity G d N w U * f U ∂(productHaar G d N) := by
    unfold genMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
          (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f]
    refine integral_congr_ae ?_
    refine Filter.Eventually.of_forall (fun U => ?_)
    simp [ENNReal.toReal_ofReal (hdens_nn U), smul_eq_mul]
  rw [hstep]
  -- genDensity · f = f · w / Z, and integral / Z = integral-of-f·w / Z = genExpect.
  have hrewrite :
      ∫ U, genDensity G d N w U * f U ∂(productHaar G d N) =
        (∫ U, f U * w U ∂(productHaar G d N)) /
          genZ G d N w := by
    unfold genDensity
    rw [show (fun U => w U /
          genZ G d N w * f U)
        = (fun U => (f U * w U) /
          genZ G d N w) from funext (fun U => by ring)]
    rw [integral_div]
  rw [hrewrite]
  rfl

/-- `genMeasure` is a probability measure. -/
theorem genMeasure_isProbabilityMeasure
    (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hIntegrable_w : Integrable (fun U => w U)
        (productHaar G d N))
    (hw_meas : Measurable (fun U => w U)) :
    IsProbabilityMeasure (genMeasure G d N w) := by
  -- total mass = ∫ 1 ∂genMeasure = genExpect 1 = 1.
  constructor
  have hZ_pos : 0 < genZ G d N w :=
    genZ_pos G d N w hw_pos hIntegrable_w
  have hZ_ne : genZ G d N w ≠ 0 := hZ_pos.ne'
  have hone_integrable :
      Integrable (fun U => (fun _ : GaugeConnection G d N => (1 : ℝ)) U *
          w U) (productHaar G d N) := by
    simpa using hIntegrable_w
  have hone_meas :
      Measurable (fun _ : GaugeConnection G d N => (1 : ℝ)) := measurable_const
  have hEq := genExpect_eq_integral_genMeasure G d N w hw_pos
    hIntegrable_w hw_meas
    (fun _ => (1 : ℝ)) hone_meas hone_integrable
  have hOne := genExpect_one G d N w hZ_ne
  -- So ∫ 1 ∂genMeasure = 1, hence the measure of univ is 1.
  have hInt : ∫ _, (1 : ℝ) ∂(genMeasure G d N w) = 1 := by rw [← hEq]; exact hOne
  -- Turn ∫ 1 = 1 into (genMeasure univ) = 1.
  have : ((genMeasure G d N w) Set.univ).toReal = 1 := by
    have := hInt
    simpa [integral_const, Measure.restrict_univ] using this
  -- Upgrade toReal = 1 to the ENNReal value = 1.
  have hlt : (genMeasure G d N w) Set.univ < ⊤ := by
    -- If univ had measure ⊤, toReal would be 0, contradicting 1.
    by_contra h
    push Not at h
    have htop : (genMeasure G d N w) Set.univ = ⊤ := le_antisymm le_top h
    rw [htop] at this
    norm_num at this
  exact (ENNReal.toReal_eq_one_iff _).1 this

/-! ## Conditional Boltzmann weight and partition function

The conditional weight integrates the full Wilson Boltzmann weight
over Λ-configurations, with boundary fixed to σ on Λᶜ. -/

/-- The conditional Boltzmann weight for a Λ-config given boundary σ.
This is exp(-S(U)) where U = glue(uΛ, σ). -/
def genCondWeight (w : GaugeConnection G d N → ℝ)
    (Λ : Finset (LatticeLink d N))
    (σ : GaugeConnection G d N)
    (uΛ : LatticeLink d N → G) : ℝ :=
  w (gluedConfig G d N Λ uΛ σ)

/-- Conditional partition function: integrates the weight over Λ-configs. -/
def genCondZ (w : GaugeConnection G d N → ℝ)
    (Λ : Finset (LatticeLink d N))
    (σ : GaugeConnection G d N) : ℝ :=
  ∫ uΛ : LatticeLink d N → G,
    genCondWeight G d N w Λ σ uΛ
    ∂(Measure.pi (fun _ : LatticeLink d N => haarG G))

/-! ## The YM Gibbs specification

The conditional distribution γ(Λ, σ) is obtained by:
1. taking the product Haar measure on `LatticeLink d N → G`,
2. pushing it forward through `glue σ : uΛ ↦ gluedConfig Λ uΛ σ`
   (so the resulting measure is supported on configurations
   agreeing with σ outside Λ),
3. reweighting by the normalized Boltzmann density
   `exp(-S(U)) / Z_Λ(σ)`.

This gives the DLR conditional Boltzmann distribution for Wilson
gauge theory restricted to the finite region Λ with boundary σ.

### Conditional probability measure

The structure axioms require:

- `isProb`: ∫ (w/Z) d(pushforward) = 1, i.e. Z/Z = 1.
- `consistent`: `gluedConfig Λ uΛ σ` only reads σ on `Λᶜ`, so the
  pushforward (and Boltzmann weight through it) depends on σ only
  outside Λ.
- `proper`: every point in the image of `glue σ` agrees with σ
  outside Λ, so the pushforward is concentrated on that set.
- `measurable_condDist`: σ ↦ γ(Λ,σ)(A) is measurable via
  measurability of the product-measure integral and Z(σ). -/

/-- The conditional Boltzmann measure on full configurations for region Λ
with boundary σ.

`((productHaar).map (glue σ)).withDensity (ENNReal.ofReal (w/Z))`.

The pushforward through `glue σ` places the measure on configurations
that agree with σ outside Λ; reweighting by `exp(-S)/Z` gives the
Boltzmann conditional. -/
def genCondMeasure (w : GaugeConnection G d N → ℝ)
    (Λ : Finset (LatticeLink d N))
    (σ : GaugeConnection G d N) : Measure (GaugeConnection G d N) :=
  ((productHaar G d N).map
      (fun uΛ : LatticeLink d N → G => gluedConfig G d N Λ uΛ σ)).withDensity
    (fun U => ENNReal.ofReal
      (w U /
        genCondZ G d N w Λ σ))

/-- Properness reduces to being a probability measure.

The pushforward `(productHaar).map (glue σ)` is concentrated on
`{τ | ∀ x ∉ Λ, τ x = σ x}` (its complement has measure 0, by
`map_glue_compl_eq_zero`), and `withDensity` is absolutely continuous
with respect to its base measure. So the complement of the set has
measure 0, and the measure of the set itself equals the total mass. -/
theorem genCondMeasure_proper_of_total (w : GaugeConnection G d N → ℝ)
    (Λ : Finset (LatticeLink d N))
    (σ : GaugeConnection G d N)
    (htot : genCondMeasure G d N w Λ σ Set.univ = 1) :
    genCondMeasure G d N w Λ σ
        {τ | ∀ x, x ∉ Λ → τ x = σ x} = 1 := by
  set S : Set (GaugeConnection G d N) := {τ | ∀ x, x ∉ Λ → τ x = σ x}
  have hS : MeasurableSet S := measurableSet_agreesOutside G d N Λ σ
  -- `(genCondMeasure)(Sᶜ) = ∫⁻ a in Sᶜ, fdens a ∂(map glue)`.
  have hSc_zero : genCondMeasure G d N w Λ σ Sᶜ = 0 := by
    unfold genCondMeasure
    rw [withDensity_apply _ hS.compl]
    -- Integrate a nonneg function over a set of measure 0.
    have hμmap_Sc :
        ((productHaar G d N).map
            (fun uΛ : LatticeLink d N → G => gluedConfig G d N Λ uΛ σ)) Sᶜ = 0 :=
      map_glue_compl_eq_zero G d N Λ σ
    -- lintegral over a null set is 0.
    have hrest :
        ((productHaar G d N).map
            (fun uΛ : LatticeLink d N → G => gluedConfig G d N Λ uΛ σ)).restrict Sᶜ = 0 := by
      rw [Measure.restrict_eq_zero]; exact hμmap_Sc
    rw [hrest, lintegral_zero_measure]
  -- Total mass: `S ∪ Sᶜ = univ`, disjoint, so `measure univ = measure S + measure Sᶜ`.
  have hunion : S ∪ Sᶜ = Set.univ := Set.union_compl_self S
  have hdisj : Disjoint S Sᶜ := disjoint_compl_right
  have hmeas_union :
      genCondMeasure G d N w Λ σ Set.univ
        = genCondMeasure G d N w Λ σ S
          + genCondMeasure G d N w Λ σ Sᶜ := by
    rw [← hunion, measure_union hdisj hS.compl]
  rw [htot, hSc_zero, add_zero] at hmeas_union
  exact hmeas_union.symm

/-- Consistency of the conditional measure: if σ and τ agree
outside Λ, the conditional measures coincide.

Proof: `gluedConfig Λ uΛ σ e = uΛ e` if `e ∈ Λ`, else `σ e`; since
σ and τ agree on `Λᶜ`, `gluedConfig Λ uΛ σ = gluedConfig Λ uΛ τ`
pointwise, hence as functions, so the pushforward and density agree. -/
theorem genCondMeasure_consistent (w : GaugeConnection G d N → ℝ)
    (Λ : Finset (LatticeLink d N))
    (σ τ : GaugeConnection G d N)
    (h : ∀ x, x ∉ Λ → σ x = τ x) :
    genCondMeasure G d N w Λ σ =
      genCondMeasure G d N w Λ τ := by
  have hglue : (fun uΛ : LatticeLink d N → G => gluedConfig G d N Λ uΛ σ) =
      (fun uΛ : LatticeLink d N → G => gluedConfig G d N Λ uΛ τ) := by
    funext uΛ
    funext e
    by_cases he : e ∈ Λ
    · simp [gluedConfig, he]
    · simp [gluedConfig, he, h e he]
  have hglue_pt : ∀ uΛ : LatticeLink d N → G,
      gluedConfig G d N Λ uΛ σ = gluedConfig G d N Λ uΛ τ := by
    intro uΛ
    funext e
    by_cases he : e ∈ Λ
    · simp [gluedConfig, he]
    · simp [gluedConfig, he, h e he]
  have hZ : genCondZ G d N w Λ σ =
      genCondZ G d N w Λ τ := by
    unfold genCondZ genCondWeight
    congr 1
    funext uΛ
    rw [hglue_pt uΛ]
  unfold genCondMeasure
  rw [hglue, hZ]

/-- Normalization: total mass of `genCondMeasure` is 1, given
positivity of the partition function and measurability of the
Boltzmann weight.

This is the analytic content of `isProb`:

1. Total mass = `(withDensity (w/Z)) (univ) = ∫⁻ U, (w(U)/Z) ∂(map glue)`.
2. By `lintegral_map`, this equals `∫⁻ uΛ, (w(glue uΛ σ)/Z) ∂productHaar`
   (using that the density is measurable).
3. Since `Z > 0`, we factor `1/Z` out of the integral:
   `(1/Z) · ∫⁻ uΛ, w(glue uΛ σ) ∂productHaar`.
4. The remaining integral is exactly `Z = genCondZ`
   (as an lintegral of a nonneg real function), so the ratio is 1. -/
theorem genCondMeasure_total
    (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U) (Λ : Finset (LatticeLink d N))
    (σ : GaugeConnection G d N)
    (hZ_pos : 0 < genCondZ G d N w Λ σ)
    (hw_meas : Measurable
        (fun U : GaugeConnection G d N =>
          w U))
    (hw_integrable :
        Integrable (fun uΛ : LatticeLink d N → G =>
            genCondWeight G d N w Λ σ uΛ)
          (Measure.pi (fun _ : LatticeLink d N => haarG G))) :
    genCondMeasure G d N w Λ σ Set.univ = 1 := by
  unfold genCondMeasure
  set μ := Measure.pi (fun _ : LatticeLink d N => haarG G)
    with hμ_def
  set glue : (LatticeLink d N → G) → GaugeConnection G d N :=
    fun uΛ => gluedConfig G d N Λ uΛ σ
  set Z := genCondZ G d N w Λ σ with hZ_def
  have hglue_meas : Measurable glue := measurable_gluedConfig G d N Λ σ
  have hZne : (Z : ℝ) ≠ 0 := ne_of_gt hZ_pos
  -- Density function as a measurable ℝ≥0∞-valued function.
  let fdens : GaugeConnection G d N → ENNReal := fun U => ENNReal.ofReal
      (w U / Z)
  have hfdens_meas : Measurable fdens :=
    (hw_meas.div_const Z).ennreal_ofReal
  -- Step 1: Apply withDensity on univ.
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  -- Step 2: Change of variables through `map glue`.
  -- ∫⁻ U, fdens U ∂(map glue μ) = ∫⁻ uΛ, fdens (glue uΛ) ∂μ.
  have hmap_eq : (productHaar G d N).map glue = μ.map glue := by
    rfl
  rw [hmap_eq, lintegral_map hfdens_meas hglue_meas]
  -- Step 3: Rewrite the integrand using boltzmannWeight of glued config.
  -- `fdens (glue uΛ) = ENNReal.ofReal (w(glue uΛ σ) / Z)`, and
  -- `w(glue uΛ σ) = genCondWeight β Λ σ uΛ` by definition.
  have hrewrite :
      (fun uΛ => fdens (glue uΛ))
        = fun uΛ : LatticeLink d N → G => ENNReal.ofReal
            (genCondWeight G d N w Λ σ uΛ / Z) := by
    funext uΛ; rfl
  rw [hrewrite]
  -- Step 4: Factor out 1/Z from the integrand.
  have hw_nonneg : ∀ uΛ, 0 ≤ genCondWeight G d N w Λ σ uΛ :=
    fun uΛ => (hw_pos _).le
  have hZ_inv_nn : (0 : ℝ) ≤ 1 / Z := by positivity
  have hw_comp_meas : Measurable (fun uΛ : LatticeLink d N → G =>
      genCondWeight G d N w Λ σ uΛ) := by
    unfold genCondWeight
    exact hw_meas.comp hglue_meas
  have hdiv :
      (fun uΛ : LatticeLink d N → G =>
          ENNReal.ofReal (genCondWeight G d N w Λ σ uΛ / Z))
        = fun uΛ => ENNReal.ofReal (1 / Z) *
            ENNReal.ofReal (genCondWeight G d N w Λ σ uΛ) := by
    funext uΛ
    rw [← ENNReal.ofReal_mul hZ_inv_nn]
    congr 1
    field_simp
  rw [hdiv]
  rw [lintegral_const_mul _ hw_comp_meas.ennreal_ofReal]
  -- Step 5: Identify the remaining integral with Z.
  have hZ_integral :
      (∫⁻ uΛ : LatticeLink d N → G,
          ENNReal.ofReal (genCondWeight G d N w Λ σ uΛ) ∂μ)
        = ENNReal.ofReal Z := by
    rw [hZ_def]
    unfold genCondZ
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hw_integrable
      (Filter.Eventually.of_forall hw_nonneg)]
  rw [hZ_integral]
  -- Step 6: (1/Z) · Z = 1 in ENNReal.
  rw [← ENNReal.ofReal_mul hZ_inv_nn,
    one_div_mul_cancel hZne, ENNReal.ofReal_one]

/-- **The YM Gibbs specification on the link lattice.**

The conditional distribution γ(Λ, σ) is the conditional Boltzmann
measure `genCondMeasure Λ σ`, obtained by pushing product Haar
through the `glue σ` map and reweighting by the Boltzmann density.

The four structure axioms are:

- `isProb`: normalization `∫ w/Z d(pushforward) = Z/Z = 1`. Proved by
  `genCondMeasure_total`, given `Z > 0` and measurability/integrability
  of the Boltzmann weight (provided as hypotheses).
- `consistent`: `genCondMeasure_consistent`.
- `proper`: `genCondMeasure_proper_of_total`, reduced to `isProb`.
- `measurable_condDist`: σ ↦ (γ(Λ,σ) A).toReal is measurable. The full
  analytic argument (parametrized lintegral + ratio + Fubini-Tonelli)
  is provided as a hypothesis `hmeas_condDist`, which we do not prove
  here; a fully unconditional proof requires substantial extra
  measure-theoretic infrastructure (see the detailed sketch below). -/
def genGibbsSpec (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hZ_pos : ∀ (Λ : Finset (LatticeLink d N)) (σ : GaugeConnection G d N),
      0 < genCondZ G d N w Λ σ)
    (hw_meas : Measurable
        (fun U : GaugeConnection G d N =>
          w U))
    (hw_integrable : ∀ (Λ : Finset (LatticeLink d N))
        (σ : GaugeConnection G d N),
        Integrable (fun uΛ : LatticeLink d N → G =>
            genCondWeight G d N w Λ σ uΛ)
          (Measure.pi (fun _ : LatticeLink d N => haarG G)))
    (hmeas_condDist : ∀ (Λ : Finset (LatticeLink d N))
        (A : Set (GaugeConnection G d N)),
        MeasurableSet A →
        Measurable (fun σ : GaugeConnection G d N =>
          (genCondMeasure G d N w Λ σ A).toReal)) :
    GibbsSpec (LatticeLink d N) G where
  condDist := fun Λ σ => genCondMeasure G d N w Λ σ
  isProb := by
    intro Λ σ
    -- `genCondMeasure Λ σ Set.univ = 1` via `genCondMeasure_total`.
    refine ⟨?_⟩
    exact genCondMeasure_total G d N w hw_pos Λ σ
      (hZ_pos Λ σ) hw_meas (hw_integrable Λ σ)
  consistent := genCondMeasure_consistent G d N w
  proper := by
    intro Λ σ
    -- Proper follows from `isProb` via `genCondMeasure_proper_of_total`.
    refine genCondMeasure_proper_of_total G d N w Λ σ ?_
    exact genCondMeasure_total G d N w hw_pos Λ σ
      (hZ_pos Λ σ) hw_meas (hw_integrable Λ σ)
  measurable_condDist := hmeas_condDist


/-! ## Intermediate lemmas for the DLR identity -/

/-- The conditional partition function depends only on the boundary
`σ|_{Λᶜ}`.

If `σ` and `τ` agree outside `Λ`, then
`genCondZ Λ σ = genCondZ Λ τ`. This is a
direct consequence of the definition of `gluedConfig`, which
reads `σ` only on `Λᶜ`. -/
theorem genCondZ_eq_of_agrees_outside
    (w : GaugeConnection G d N → ℝ) (Λ : Finset (LatticeLink d N))
    (σ τ : GaugeConnection G d N)
    (hστ : ∀ x, x ∉ Λ → σ x = τ x) :
    genCondZ G d N w Λ σ =
      genCondZ G d N w Λ τ := by
  unfold genCondZ genCondWeight
  congr 1
  funext uΛ
  congr 1
  funext e
  by_cases he : e ∈ Λ
  · simp [gluedConfig, he]
  · simp [gluedConfig, he, hστ e he]

/-- **Key identity.** The integral of the Boltzmann weight equals
`∫ σ Z(σ) dHaar(σ)`, the σ-average of the conditional partition
function.

### Proof sketch (Fubini over `piEquivPiSubtypeProd`)

Let `p := fun e : LatticeLink d N => e ∈ Λ`. Then
`MeasurableEquiv.piEquivPiSubtypeProd _ p` gives a measurable
equivalence `(LatticeLink → G) ≃ᵐ (Λ → G) × (Λᶜ → G)`, and
`MeasureTheory.measurePreserving_piEquivPiSubtypeProd` says it is
measure-preserving from `productHaar` to `(Measure.pi Λ haarG) ⊗
(Measure.pi Λᶜ haarG)`.

Under this equivalence:
- `genZ = ∫ U w(U) dHaar = ∫ (uΛ, uΛᶜ) w(combine uΛ uΛᶜ) d(μΛ ⊗ μΛᶜ)`
- `genCondZ Λ σ = ∫ uΛ_all w(glue uΛ_all σ) dHaar`; the integrand
  depends only on `uΛ_all|_Λ` and `σ|_Λᶜ`, so by the split +
  `μΛᶜ(univ) = 1`:
    `= ∫ uΛ w(combine uΛ σ|_Λᶜ) dμΛ`
- `∫ σ Z(σ) dHaar = ∫ (σΛ, σΛᶜ) Z(σ) d(μΛ ⊗ μΛᶜ)`, integrand
  depends only on `σΛᶜ`, so by `μΛ(univ) = 1`:
    `= ∫ σΛᶜ (∫ uΛ w(combine uΛ σΛᶜ) dμΛ) dμΛᶜ`
- Fubini combines the two into `∫ (uΛ, σΛᶜ) w(combine) d(μΛ ⊗ μΛᶜ)
  = genZ` via the inverse equivalence.

Estimated ~80 lines. Uses: `MeasurePreserving.integral_map_equiv`,
`integral_prod`, `integral_const` over probability measures. -/
theorem genZ_eq_integral_genCondZ
    (w : GaugeConnection G d N → ℝ) (Λ : Finset (LatticeLink d N))
    (hw_meas : Measurable (fun U => w U))
    (hw_int : Integrable (fun U => w U)
        (productHaar G d N)) :
    genZ G d N w =
      ∫ σ, genCondZ G d N w Λ σ ∂(productHaar G d N) := by
  unfold genZ genCondZ genCondWeight
  -- The RHS has an inner integral over `Measure.pi (fun _ => haarG G)`,
  -- which definitionally equals `productHaar G d N`.
  exact (integral_glue_split_eq G d N Λ
    (fun U => w U) hw_meas hw_int).symm

/-- **Identity A.** For any observable `h` that depends on `σ`
only through `σ|_Λᶜ`:
```
∫ σ h(σ) · Z_Λ(σ) ∂productHaar = ∫ U h(U) · w(U) ∂productHaar
```

Direct consequence of `integral_glue_split_eq` applied to
`F(U) := h(U) · w(U)`: the inner integral over `uΛ` produces
`h(σ) · genCondZ Λ σ` (since `h` is constant along the
glued `Λ`-fibre). -/
theorem gen_integral_smul_condZ
    (w : GaugeConnection G d N → ℝ) (Λ : Finset (LatticeLink d N))
    (h : GaugeConnection G d N → ℝ)
    (hh_outside : ∀ (uΛ : LatticeLink d N → G)
        (σ : GaugeConnection G d N),
        h (gluedConfig G d N Λ uΛ σ) = h σ)
    (hh_meas : Measurable h)
    (hw_meas : Measurable (fun U => w U))
    (hhw_int : Integrable
        (fun U => h U * w U)
        (productHaar G d N)) :
    ∫ σ, h σ * genCondZ G d N w Λ σ
        ∂(productHaar G d N) =
    ∫ U, h U * w U
        ∂(productHaar G d N) := by
  have hhw_meas : Measurable
      (fun U => h U * w U) :=
    hh_meas.mul hw_meas
  have hsplit := integral_glue_split_eq G d N Λ
    (fun U => h U * w U)
    hhw_meas hhw_int
  -- LHS via split: outer σ integral of inner `h · w` through glue.
  -- The integrand `h(glue uΛ σ) · w(glue uΛ σ) = h(σ) · w(glue uΛ σ)`
  -- since h is constant along glue fibres.
  -- Key step: for fixed σ, the inner integral equals h(σ) · Z_Λ(σ).
  have hrewrite :
      ∀ σ : GaugeConnection G d N,
        (∫ uΛ, h (gluedConfig G d N Λ uΛ σ)
                * w (gluedConfig G d N Λ uΛ σ)
              ∂(productHaar G d N))
        = h σ * genCondZ G d N w Λ σ := by
    intro σ
    -- Substitute h(glue _ σ) = h(σ) inside the integrand via integral_congr.
    have heq :
        ∫ uΛ, h (gluedConfig G d N Λ uΛ σ)
                * w (gluedConfig G d N Λ uΛ σ)
            ∂(productHaar G d N) =
        ∫ uΛ, h σ
                * w (gluedConfig G d N Λ uΛ σ)
            ∂(productHaar G d N) := by
      refine integral_congr_ae (Filter.Eventually.of_forall ?_)
      intro uΛ
      show h (gluedConfig G d N Λ uΛ σ)
              * w (gluedConfig G d N Λ uΛ σ)
            = h σ
              * w (gluedConfig G d N Λ uΛ σ)
      rw [hh_outside uΛ σ]
    rw [heq, MeasureTheory.integral_const_mul]
    rfl
  calc ∫ σ, h σ * genCondZ G d N w Λ σ
          ∂(productHaar G d N)
      = ∫ σ, (∫ uΛ, h (gluedConfig G d N Λ uΛ σ)
                    * w (gluedConfig G d N Λ uΛ σ)
                  ∂(productHaar G d N)) ∂(productHaar G d N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall ?_)
        intro σ; exact (hrewrite σ).symm
    _ = ∫ U, h U * w U
            ∂(productHaar G d N) := hsplit

/-- **S2 — Cancellation identity.** For any `h` that depends on
`σ` only through `σ|_Λᶜ`, the Boltzmann-density-normalized σ-average
collapses to the plain average:
```
∫ σ, h(σ) · w(σ) / Z_Λ(σ) ∂productHaar = ∫ σ, h(σ) ∂productHaar
```

Proof: apply Identity A with `h' := h / Z_Λ`. Then
`h'(σ) · Z_Λ(σ) = h(σ)` pointwise (when `Z_Λ > 0`), and
`h'(U) · w(U) = h(U) · w(U) / Z_Λ(U)`, giving the identity. -/
theorem gen_cancellation_identity
    (w : GaugeConnection G d N → ℝ) (Λ : Finset (LatticeLink d N))
    (h : GaugeConnection G d N → ℝ)
    (hh_outside : ∀ (uΛ : LatticeLink d N → G)
        (σ : GaugeConnection G d N),
        h (gluedConfig G d N Λ uΛ σ) = h σ)
    (hh_meas : Measurable h)
    (hw_meas : Measurable (fun U => w U))
    (hZ_pos : ∀ σ : GaugeConnection G d N,
        0 < genCondZ G d N w Λ σ)
    (hZ_meas : Measurable (fun σ : GaugeConnection G d N =>
        genCondZ G d N w Λ σ))
    (hhw_over_Z_int : Integrable
        (fun U : GaugeConnection G d N => h U / genCondZ G d N w Λ U
              * w U)
        (productHaar G d N)) :
    ∫ σ, h σ * w σ
          / genCondZ G d N w Λ σ
        ∂(productHaar G d N) =
    ∫ σ, h σ ∂(productHaar G d N) := by
  -- `h' := h / Z_Λ` respects `gluedConfig` since both `h` and `Z_Λ` do.
  have hh'_outside : ∀ (uΛ : LatticeLink d N → G)
      (σ : GaugeConnection G d N),
      (fun τ => h τ / genCondZ G d N w Λ τ)
          (gluedConfig G d N Λ uΛ σ)
      = (fun τ => h τ / genCondZ G d N w Λ τ) σ := by
    intro uΛ σ
    show h (gluedConfig G d N Λ uΛ σ) /
            genCondZ G d N w Λ (gluedConfig G d N Λ uΛ σ)
        = h σ / genCondZ G d N w Λ σ
    rw [hh_outside uΛ σ]
    congr 1
    exact genCondZ_eq_of_agrees_outside G d N w Λ
      (gluedConfig G d N Λ uΛ σ) σ (fun e he =>
        gluedConfig_eq_outside G d N Λ uΛ σ e he)
  have hh'_meas :
      Measurable (fun σ : GaugeConnection G d N =>
        h σ / genCondZ G d N w Λ σ) :=
    hh_meas.div hZ_meas
  -- Apply Identity A with h' = h/Z.
  have hA := gen_integral_smul_condZ G d N w Λ
    (fun σ => h σ / genCondZ G d N w Λ σ)
    hh'_outside hh'_meas hw_meas hhw_over_Z_int
  -- Simplify the LHS of Identity A: (h/Z) · Z = h (since Z > 0).
  have hLHS_simp :
      ∫ σ, h σ / genCondZ G d N w Λ σ
            * genCondZ G d N w Λ σ
          ∂(productHaar G d N)
        = ∫ σ, h σ ∂(productHaar G d N) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro σ
    field_simp [(hZ_pos σ).ne']
  rw [hLHS_simp] at hA
  -- Now hA : ∫ σ h σ = ∫ U (h U / Z U) · w U.
  -- Rewrite our goal's LHS to the shape `(h/Z) · w` matching hA's RHS.
  have hgoal :
      ∫ σ, h σ * w σ
            / genCondZ G d N w Λ σ
          ∂(productHaar G d N)
        = ∫ σ, h σ / genCondZ G d N w Λ σ
              * w σ
            ∂(productHaar G d N) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro σ; ring
  rw [hgoal]
  exact hA.symm

/-- **Key identity.** Fubini on `Haar^Λ × Haar^Λᶜ` for the
indicator × Boltzmann integrand:
```
∫ U, 1_A(U) · w(U) dHaar
  = ∫ σ [∫ uΛ, 1_A(glue Λ uΛ σ) · w(glue Λ uΛ σ) dHaar(uΛ)] dHaar(σ)
```

### Proof sketch

Same decomposition as `genZ_eq_integral_genCondZ`,
applied to `F(U) := 1_A(U) · w(U)` instead of `w(U)`:
- Split `productHaar ≃ᵐ μΛ ⊗ μΛᶜ` via `piEquivPiSubtypeProd`.
- Under the equivalence, the LHS integrand is `F(combine uΛ uΛᶜ)`,
  depending on both coordinates.
- The inner integral on the RHS, `∫ uΛ F(glue Λ uΛ σ) dHaar(uΛ)`,
  decomposes as `∫ (uΛ_Λ, uΛ_Λᶜ) F(combine uΛ_Λ σ_Λᶜ) d(μΛ ⊗ μΛᶜ)`.
  Integrand doesn't depend on `uΛ_Λᶜ`, so equals
  `∫ uΛ_Λ F(combine uΛ_Λ σ_Λᶜ) dμΛ`.
- Outer integral over σ: split `σ = (σΛ, σΛᶜ)`. The inner
  integral depends on σ only via σ_Λᶜ. So `∫ σ [...] dHaar =
  ∫ σΛᶜ [...] dμΛᶜ`.
- Combining: RHS = `∫ (uΛ_Λ, σΛᶜ) F(combine uΛ_Λ σΛᶜ) d(μΛ ⊗ μΛᶜ)
  = ∫ U F(U) dHaar(U) = LHS`.

Estimated ~100 lines, structurally identical to
`genZ_eq_integral_genCondZ`. Could be factored
through a general `integral_split_glue` helper lemma. -/
theorem gen_integral_indicator_fubini
    (w : GaugeConnection G d N → ℝ) (Λ : Finset (LatticeLink d N))
    (A : Set (GaugeConnection G d N)) (hA : MeasurableSet A)
    (hw_meas : Measurable (fun U => w U))
    (hFA_int : Integrable
        (Set.indicator A (fun U => w U))
        (productHaar G d N)) :
    ∫ U, Set.indicator A (fun U => w U) U
        ∂(productHaar G d N) =
    ∫ σ, (∫ uΛ,
        Set.indicator A
          (fun U => w U)
          (gluedConfig G d N Λ uΛ σ)
        ∂(Measure.pi (fun _ : LatticeLink d N => haarG G)))
      ∂(productHaar G d N) := by
  have hFA_meas : Measurable
      (Set.indicator A (fun U => w U)) :=
    (hw_meas.indicator hA)
  exact (integral_glue_split_eq G d N Λ
    (Set.indicator A (fun U => w U))
    hFA_meas hFA_int).symm

/-- Reformulation of `(genMeasure A).toReal` as an explicit
`(1/Z)·∫ 1_A · w dph` integral. Follows from
`genExpect_eq_integral_genMeasure` applied to the indicator `1_A`. -/
theorem genMeasure_apply_toReal
    (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hIntegrable_w : Integrable (fun U => w U)
        (productHaar G d N))
    (hw_meas : Measurable (fun U => w U))
    (A : Set (GaugeConnection G d N)) (hA : MeasurableSet A) :
    ((genMeasure G d N w) A).toReal =
      (∫ U, Set.indicator A
              (fun U => w U) U
          ∂(productHaar G d N))
        / genZ G d N w := by
  haveI : IsProbabilityMeasure (genMeasure G d N w) :=
    genMeasure_isProbabilityMeasure G d N w hw_pos
      hIntegrable_w hw_meas
  -- (genMeasure A).toReal = ∫ 1_A ∂genMeasure.
  have h1 : ((genMeasure G d N w) A).toReal
      = ∫ U, Set.indicator A (fun _ => (1 : ℝ)) U ∂(genMeasure G d N w) := by
    rw [show (fun _ : GaugeConnection G d N => (1 : ℝ)) = (1 : GaugeConnection G d N → ℝ)
        from rfl,
      integral_indicator_one hA]
    rfl
  -- ∫ 1_A ∂genMeasure = genExpect 1_A via the bridge.
  have hind_meas : Measurable (Set.indicator A (fun _ : GaugeConnection G d N => (1 : ℝ))) :=
    measurable_const.indicator hA
  have hindw_int : Integrable
      (fun U : GaugeConnection G d N =>
        Set.indicator A (fun _ => (1 : ℝ)) U
        * w U)
      (productHaar G d N) := by
    -- Bounded by |w| everywhere (indicator in [0,1]); reduce to hIntegrable_w.
    refine hIntegrable_w.mono (hind_meas.mul hw_meas).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall ?_
    intro U
    simp only [Real.norm_eq_abs]
    rw [abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    by_cases hU : U ∈ A
    · simp [Set.indicator_of_mem hU]
    · simp [Set.indicator_of_notMem hU]
  have h2 := genExpect_eq_integral_genMeasure G d N w hw_pos
    hIntegrable_w hw_meas
    (Set.indicator A (fun _ => (1 : ℝ))) hind_meas hindw_int
  -- genExpect 1_A = (∫ 1_A · w dph) / Z by definition.
  unfold genExpect at h2
  rw [h1, ← h2]
  -- The integrand `1_A · w` simplifies to Set.indicator A w.
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U
  by_cases hU : U ∈ A
  · simp [Set.indicator_of_mem hU]
  · simp [Set.indicator_of_notMem hU]

/-- **Helper for DLR identity.** Explicit formula for `(genCondMeasure Λ σ A).toReal`.

Unfolds `genCondMeasure = ((ph).map (glue σ)).withDensity (ofReal (w/Z(σ)))`
through `withDensity_apply`, `Measure.restrict_map`, `lintegral_map`, and
`ofReal_integral_eq_lintegral_ofReal`. -/
theorem genCondMeasure_apply_toReal
    (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hw_meas : Measurable (fun U => w U))
    (Λ : Finset (LatticeLink d N))
    (σ : GaugeConnection G d N)
    (hZ_pos : 0 < genCondZ G d N w Λ σ)
    (hw_integrable_cond :
        Integrable (fun uΛ : LatticeLink d N → G =>
            genCondWeight G d N w Λ σ uΛ)
          (Measure.pi (fun _ : LatticeLink d N => haarG G)))
    (A : Set (GaugeConnection G d N)) (hA : MeasurableSet A) :
    (genCondMeasure G d N w Λ σ A).toReal =
      (∫ uΛ, Set.indicator A (fun U => w U)
                (gluedConfig G d N Λ uΛ σ)
           ∂(productHaar G d N))
        / genCondZ G d N w Λ σ := by
  set Z := genCondZ G d N w Λ σ with hZ_def
  set glue : (LatticeLink d N → G) → GaugeConnection G d N :=
    fun uΛ => gluedConfig G d N Λ uΛ σ with hglue_def
  have hglue_meas : Measurable glue := measurable_gluedConfig G d N Λ σ
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  have hZ_inv_nn : (0 : ℝ) ≤ 1 / Z := by positivity
  -- Step 1. Unfold genCondMeasure and apply withDensity_apply.
  have hstep1 :
      genCondMeasure G d N w Λ σ A =
        ∫⁻ U in A, ENNReal.ofReal
            (w U / Z) ∂((productHaar G d N).map glue) := by
    unfold genCondMeasure
    exact withDensity_apply _ hA
  -- Step 2. Turn ∫⁻ U in A, f U ∂((ph).map glue) into ∫⁻ uΛ in glue⁻¹ A, f (glue uΛ) ∂ph.
  have hf_meas : Measurable (fun U : GaugeConnection G d N =>
      ENNReal.ofReal (w U / Z)) :=
    (hw_meas.div_const Z).ennreal_ofReal
  have hstep2 :
      (∫⁻ U in A, ENNReal.ofReal
            (w U / Z) ∂((productHaar G d N).map glue))
        = ∫⁻ uΛ : LatticeLink d N → G in glue ⁻¹' A,
              ENNReal.ofReal (w (glue uΛ) / Z)
            ∂(Measure.pi (fun _ : LatticeLink d N => haarG G)) := by
    exact setLIntegral_map hA hf_meas hglue_meas
  -- Step 3. Convert set-integral to indicator-integral.
  have hpre_meas : MeasurableSet (glue ⁻¹' A) := hglue_meas hA
  have hstep3 :
      (∫⁻ uΛ : LatticeLink d N → G in glue ⁻¹' A,
            ENNReal.ofReal (w (glue uΛ) / Z)
          ∂(Measure.pi (fun _ : LatticeLink d N => haarG G)))
        = ∫⁻ uΛ : LatticeLink d N → G, Set.indicator (glue ⁻¹' A)
              (fun uΛ => ENNReal.ofReal
                  (w (glue uΛ) / Z)) uΛ
            ∂(Measure.pi (fun _ : LatticeLink d N => haarG G)) := by
    rw [← lintegral_indicator hpre_meas]
  -- Step 4. The indicator of glue⁻¹ A through ofReal equals ofReal of the real indicator.
  have hstep4 :
      (fun uΛ => Set.indicator (glue ⁻¹' A)
            (fun uΛ => ENNReal.ofReal
                (w (glue uΛ) / Z)) uΛ)
        = (fun uΛ => ENNReal.ofReal
            (Set.indicator A
              (fun U => w U) (glue uΛ) / Z)) := by
    funext uΛ
    by_cases huΛ : uΛ ∈ glue ⁻¹' A
    · have hglueA : glue uΛ ∈ A := huΛ
      rw [Set.indicator_of_mem huΛ, Set.indicator_of_mem hglueA]
    · have hglueA : glue uΛ ∉ A := huΛ
      rw [Set.indicator_of_notMem huΛ, Set.indicator_of_notMem hglueA]
      simp [ENNReal.ofReal_zero]
  -- Step 5. Convert lintegral of ofReal to ofReal of integral.
  -- Prepare the real-valued integrand and its integrability/nonneg.
  let realInt : (LatticeLink d N → G) → ℝ := fun uΛ =>
    Set.indicator A (fun U => w U) (glue uΛ) / Z
  have hreal_nn : ∀ uΛ, 0 ≤ realInt uΛ := by
    intro uΛ
    have hind_nn : 0 ≤ Set.indicator A
        (fun U => w U) (glue uΛ) := by
      by_cases huΛ : glue uΛ ∈ A
      · rw [Set.indicator_of_mem huΛ]
        exact (hw_pos _).le
      · rw [Set.indicator_of_notMem huΛ]
    exact div_nonneg hind_nn hZ_pos.le
  -- Integrability of realInt: bounded by w (glue uΛ)/Z = genCondWeight/Z.
  have hind_meas : Measurable
      (fun U : GaugeConnection G d N =>
        Set.indicator A (fun U => w U) U) :=
    hw_meas.indicator hA
  have hind_comp_meas : Measurable (fun uΛ : LatticeLink d N → G =>
      Set.indicator A (fun U => w U) (glue uΛ)) :=
    hind_meas.comp hglue_meas
  have hrealInt_meas : Measurable realInt := hind_comp_meas.div_const _
  -- Integrability of `genCondWeight/Z` on Measure.pi = productHaar.
  have hw_comp_int : Integrable (fun uΛ : LatticeLink d N → G =>
      genCondWeight G d N w Λ σ uΛ) (productHaar G d N) := by
    unfold productHaar; exact hw_integrable_cond
  have hwZ_int : Integrable (fun uΛ : LatticeLink d N → G =>
      genCondWeight G d N w Λ σ uΛ / Z) (productHaar G d N) :=
    hw_comp_int.div_const Z
  have hrealInt_int : Integrable realInt (productHaar G d N) := by
    refine hwZ_int.mono hrealInt_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall ?_
    intro uΛ
    simp only [Real.norm_eq_abs, realInt]
    have hnonneg : 0 ≤ genCondWeight G d N w Λ σ uΛ / Z := by
      unfold genCondWeight
      exact div_nonneg (hw_pos _).le hZ_pos.le
    rw [abs_of_nonneg hnonneg]
    have hind_bound :
        Set.indicator A (fun U => w U) (glue uΛ)
          ≤ genCondWeight G d N w Λ σ uΛ := by
      unfold genCondWeight
      by_cases huΛ : glue uΛ ∈ A
      · rw [Set.indicator_of_mem huΛ]
      · rw [Set.indicator_of_notMem huΛ]
        exact (hw_pos _).le
    have hind_nn : 0 ≤ Set.indicator A
        (fun U => w U) (glue uΛ) := by
      by_cases huΛ : glue uΛ ∈ A
      · rw [Set.indicator_of_mem huΛ]
        exact (hw_pos _).le
      · rw [Set.indicator_of_notMem huΛ]
    rw [abs_of_nonneg (div_nonneg hind_nn hZ_pos.le)]
    exact div_le_div_of_nonneg_right hind_bound hZ_pos.le
  -- Now apply ofReal_integral_eq_lintegral_ofReal (backward).
  have hstep5 :
      (∫⁻ uΛ, ENNReal.ofReal (realInt uΛ) ∂(productHaar G d N))
        = ENNReal.ofReal (∫ uΛ, realInt uΛ ∂(productHaar G d N)) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hrealInt_int
      (Filter.Eventually.of_forall hreal_nn)).symm
  -- Chain the steps and take toReal.
  rw [hstep1, hstep2, hstep3, hstep4]
  change
    (∫⁻ uΛ, ENNReal.ofReal (realInt uΛ) ∂(productHaar G d N)).toReal = _
  rw [hstep5]
  rw [ENNReal.toReal_ofReal (by
    -- ∫ realInt ≥ 0.
    exact integral_nonneg hreal_nn)]
  -- Finally divide out the constant 1/Z (or Z).
  show (∫ uΛ, realInt uΛ ∂(productHaar G d N)) = _
  show (∫ uΛ, Set.indicator A
            (fun U => w U) (glue uΛ) / Z
          ∂(productHaar G d N)) = _
  rw [integral_div]

/-- **Main DLR identity: `genMeasure` satisfies DLR for `genGibbsSpec`.**

For every finite `Λ` and measurable `A`:
`(genMeasure A).toReal = ∫ σ, (genCondMeasure Λ σ A).toReal ∂genMeasure`.

### Proof strategy

LHS: unfold `genMeasure = ph.withDensity (ofReal (w/Z))` using
`integral_withDensity_eq_integral_toReal_smul`:
  `(genMeasure A).toReal = ∫ U, 1_A(U) · (w(U)/Z) ∂ph
                       = (1/Z) · ∫ U, 1_A(U) · w(U) ∂ph`

RHS: unfold `genCondMeasure Λ σ = (ph.map (glue Λ · σ)).withDensity
(ofReal (w/Z(σ)))` using `withDensity_apply` + `lintegral_map`:
  `(genCondMeasure Λ σ A).toReal
    = (1/Z(σ)) · ∫ uΛ, 1_A(glue Λ uΛ σ) · w(glue Λ uΛ σ) ∂ph`

Outer σ integral under `genMeasure = ph.withDensity (w/Z)`:
  `∫ σ (ν_σ A).toReal ∂genMeasure
    = (1/Z) · ∫ σ, (w(σ)/Z(σ)) · [inner(σ)] ∂ph`
where `inner(σ) := ∫ uΛ, 1_A(glue Λ uΛ σ) · w(glue Λ uΛ σ) ∂ph`.

Reducing LHS = RHS then reduces to the **cancellation identity**:
  `∫ σ, (w(σ)/Z(σ)) · inner(σ) ∂ph = ∫ σ, inner(σ) ∂ph`
since RHS via `gen_integral_indicator_fubini` equals
`∫ U 1_A(U)·w(U) ∂ph`.

### Assembly

- `genMeasure_apply_toReal`: `(genMeasure A).toReal = (1/Z) · ∫ U 1_A·w ∂ph`.
- `genCondMeasure_apply_toReal`: same for `(ν_σ A).toReal` via
  `withDensity_apply` + `lintegral_map` + `ofReal_integral_eq_lintegral_ofReal`.
- `genExpect_eq_integral_genMeasure` converts the σ-outer integral
  against `genMeasure` into the quotient form.
- `gen_cancellation_identity` (with `h := inner`) collapses the
  `w(σ)/Z_Λ(σ)` factor.
- `gen_integral_indicator_fubini` matches the two sides.

Hypotheses:
- `hβ`, `hTrace_lower`, `hTrace_upper` — for `Z > 0` and trace bounds
- `hIntegrable_w`, `hw_meas` — integrability/measurability of `w`
- `hZcond_pos` — conditional partition functions are positive
- `hw_integrable_cond` — conditional Boltzmann weight integrability
-/
theorem genMeasure_dlr
    (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hIntegrable_w : Integrable (fun U => w U)
        (productHaar G d N))
    (hw_meas : Measurable (fun U => w U))
    (hZcond_pos : ∀ (Λ : Finset (LatticeLink d N)) (σ : GaugeConnection G d N),
        0 < genCondZ G d N w Λ σ)
    (hw_integrable_cond : ∀ (Λ : Finset (LatticeLink d N))
        (σ : GaugeConnection G d N),
        Integrable (fun uΛ : LatticeLink d N → G =>
            genCondWeight G d N w Λ σ uΛ)
          (Measure.pi (fun _ : LatticeLink d N => haarG G)))
    (Λ : Finset (LatticeLink d N))
    (hZ_meas : Measurable (fun σ : GaugeConnection G d N =>
        genCondZ G d N w Λ σ))
    (hinner_meas : ∀ (A : Set (GaugeConnection G d N)), MeasurableSet A →
        Measurable (fun σ : GaugeConnection G d N =>
          ∫ uΛ, Set.indicator A
              (fun U => w U)
              (gluedConfig G d N Λ uΛ σ) ∂(productHaar G d N)))
    (hindA_fub_int : ∀ (A : Set (GaugeConnection G d N)), MeasurableSet A →
        Integrable
          (Set.indicator A (fun U => w U))
          (productHaar G d N))
    (hinner_w_over_Z_int : ∀ (A : Set (GaugeConnection G d N)), MeasurableSet A →
        Integrable (fun σ : GaugeConnection G d N =>
            (∫ uΛ, Set.indicator A
                (fun U => w U)
                (gluedConfig G d N Λ uΛ σ) ∂(productHaar G d N))
              / genCondZ G d N w Λ σ
            * w σ)
          (productHaar G d N))
    (A : Set (GaugeConnection G d N)) (hA : MeasurableSet A) :
    ((genMeasure G d N w) A).toReal =
      ∫ σ, (genCondMeasure G d N w Λ σ A).toReal
        ∂(genMeasure G d N w) := by
  classical
  -- Setup common abbreviations.
  set w : GaugeConnection G d N → ℝ :=
    fun U => w U with hw_def
  set Z : ℝ := genZ G d N w with hZ_def
  set Zσ : GaugeConnection G d N → ℝ :=
    fun σ => genCondZ G d N w Λ σ with hZσ_def
  set indA : GaugeConnection G d N → ℝ :=
    fun U => Set.indicator A w U with hindA_def
  set inner : GaugeConnection G d N → ℝ :=
    fun σ => ∫ uΛ, indA (gluedConfig G d N Λ uΛ σ) ∂(productHaar G d N)
    with hinner_def
  have hZ_pos : 0 < Z :=
    genZ_pos G d N w hw_pos hIntegrable_w
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  have hZσ_pos : ∀ σ, 0 < Zσ σ := fun σ => hZcond_pos Λ σ
  -- Step A. LHS = (∫ U indA U ∂ph) / Z.
  have hLHS :
      ((genMeasure G d N w) A).toReal =
        (∫ U, indA U ∂(productHaar G d N)) / Z := by
    exact genMeasure_apply_toReal G d N w hw_pos
      hIntegrable_w hw_meas A hA
  -- Step B. Pointwise: (genCondMeasure Λ σ A).toReal = inner σ / Zσ σ.
  have hpointwise : ∀ σ,
      (genCondMeasure G d N w Λ σ A).toReal = inner σ / Zσ σ := by
    intro σ
    have := genCondMeasure_apply_toReal G d N w hw_pos hw_meas Λ σ
      (hZcond_pos Λ σ) (hw_integrable_cond Λ σ) A hA
    simpa [inner, indA, w, Zσ] using this
  -- Step C. Rewrite the RHS integrand.
  have hRHS_rewrite :
      (∫ σ, (genCondMeasure G d N w Λ σ A).toReal
          ∂(genMeasure G d N w))
        = ∫ σ, inner σ / Zσ σ ∂(genMeasure G d N w) := by
    refine integral_congr_ae ?_
    exact Filter.Eventually.of_forall hpointwise
  -- Step D. Convert genMeasure-integral to productHaar-integral via genExpect.
  -- Set up measurability/integrability.
  have hZσ_meas : Measurable Zσ := hZ_meas
  have hZσ_ne : ∀ σ, Zσ σ ≠ 0 := fun σ => (hZσ_pos σ).ne'
  have hinner_meas' : Measurable inner := hinner_meas A hA
  have hinner_over_Zσ_meas : Measurable (fun σ => inner σ / Zσ σ) :=
    hinner_meas'.div hZσ_meas
  -- Integrability of (inner / Zσ) * w given as hypothesis.
  have hfw_int : Integrable
      (fun σ => (inner σ / Zσ σ) * w σ) (productHaar G d N) := by
    have := hinner_w_over_Z_int A hA
    simpa [inner, indA, w, Zσ] using this
  -- Apply genExpect_eq_integral_genMeasure.
  have hymExp :
      genExpect G d N w (fun σ => inner σ / Zσ σ)
        = ∫ σ, inner σ / Zσ σ ∂(genMeasure G d N w) :=
    genExpect_eq_integral_genMeasure G d N w hw_pos
      hIntegrable_w hw_meas
      (fun σ => inner σ / Zσ σ) hinner_over_Zσ_meas hfw_int
  -- Unfold genExpect.
  have hRHS_unfold :
      (∫ σ, inner σ / Zσ σ ∂(genMeasure G d N w))
        = (∫ σ, (inner σ / Zσ σ) * w σ ∂(productHaar G d N)) / Z := by
    rw [← hymExp]
    unfold genExpect
    rfl
  -- Step E. Apply gen_cancellation_identity with h := inner.
  -- inner respects glue: glue uΛ (glue vΛ σ) = glue ... with σ|_Λᶜ unchanged.
  have hinner_outside : ∀ (uΛ : LatticeLink d N → G) (σ : GaugeConnection G d N),
      inner (gluedConfig G d N Λ uΛ σ) = inner σ := by
    intro uΛ σ
    -- inner σ = ∫ vΛ, indA (glue vΛ σ) ∂ph.
    -- For any uΛ, gluedConfig Λ vΛ (gluedConfig Λ uΛ σ) = gluedConfig Λ vΛ σ
    -- because the inner glue is overwritten on Λ.
    have hglue_idemp : ∀ vΛ : LatticeLink d N → G,
        gluedConfig G d N Λ vΛ (gluedConfig G d N Λ uΛ σ)
          = gluedConfig G d N Λ vΛ σ := by
      intro vΛ
      funext e
      by_cases he : e ∈ Λ
      · simp [gluedConfig, he]
      · simp [gluedConfig, he]
    show (∫ vΛ, indA (gluedConfig G d N Λ vΛ (gluedConfig G d N Λ uΛ σ))
          ∂(productHaar G d N))
        = ∫ vΛ, indA (gluedConfig G d N Λ vΛ σ) ∂(productHaar G d N)
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro vΛ
    show indA (gluedConfig G d N Λ vΛ (gluedConfig G d N Λ uΛ σ))
        = indA (gluedConfig G d N Λ vΛ σ)
    rw [hglue_idemp vΛ]
  -- Rewrite hfw_int to shape `h · w / Z`.
  have hfw_int' : Integrable
      (fun U : GaugeConnection G d N =>
        inner U / genCondZ G d N w Λ U
          * w U)
      (productHaar G d N) := by
    simpa [Zσ, w] using hfw_int
  have hcanc :=
    gen_cancellation_identity G d N w Λ inner hinner_outside hinner_meas'
      hw_meas (fun σ => hZσ_pos σ) hZσ_meas hfw_int'
  -- hcanc : ∫ σ, inner σ * w σ / Zσ σ ∂ph = ∫ σ, inner σ ∂ph.
  -- Massage: ∫ (inner σ / Zσ σ) * w σ = ∫ inner σ * w σ / Zσ σ.
  have hshape :
      (∫ σ, (inner σ / Zσ σ) * w σ ∂(productHaar G d N))
        = ∫ σ, inner σ * w σ / Zσ σ ∂(productHaar G d N) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro σ; ring
  -- Step F. Apply gen_integral_indicator_fubini.
  have hfubA :
      (∫ U, indA U ∂(productHaar G d N))
        = ∫ σ, (∫ uΛ, indA (gluedConfig G d N Λ uΛ σ)
                  ∂(Measure.pi (fun _ : LatticeLink d N => haarG G)))
              ∂(productHaar G d N) :=
    gen_integral_indicator_fubini G d N w Λ A hA hw_meas
      (hindA_fub_int A hA)
  -- Assemble.
  rw [hRHS_rewrite, hRHS_unfold, hshape, hcanc]
  -- Goal: LHS_toReal = (∫ σ inner σ ∂ph) / Z.
  -- Via gen_integral_indicator_fubini and inner's definition.
  rw [hLHS]
  -- Split the `/Z` and reduce to equality of integrals.
  have hinnerInt :
      (∫ σ, inner σ ∂(productHaar G d N))
        = ∫ U, indA U ∂(productHaar G d N) := by
    have hrewr :
        (fun σ : GaugeConnection G d N => inner σ)
          = fun σ : GaugeConnection G d N =>
              ∫ uΛ : LatticeLink d N → G,
                indA (gluedConfig G d N Λ uΛ σ)
                ∂(Measure.pi (fun _ : LatticeLink d N => haarG G)) := by
      funext σ; rfl
    -- Use hrewr on inner's shape, match hfubA.
    calc (∫ σ, inner σ ∂(productHaar G d N))
        = ∫ σ, (∫ uΛ : LatticeLink d N → G,
                  indA (gluedConfig G d N Λ uΛ σ)
                  ∂(Measure.pi (fun _ : LatticeLink d N => haarG G)))
              ∂(productHaar G d N) := by rw [hrewr]
      _ = ∫ U, indA U ∂(productHaar G d N) := hfubA.symm
  rw [hinnerInt]

/-- **`genMeasure` is a Gibbs measure for `genGibbsSpec`.**

Packages the DLR identity into the `IsGibbsMeasure` structure.

The `genGibbsSpec` constructor takes four hypotheses (`hZ_pos`,
`hw_meas`, `hw_integrable`, `hmeas_condDist`); we require all
four here, but this theorem is the final bridge to the abstract
Dobrushin framework. -/
theorem genMeasure_isGibbs
    (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hIntegrable_w : Integrable (fun U => w U)
        (productHaar G d N))
    (hw_meas : Measurable (fun U => w U))
    (hZcond_pos : ∀ (Λ : Finset (LatticeLink d N)) (σ : GaugeConnection G d N),
        0 < genCondZ G d N w Λ σ)
    (hw_integrable_cond : ∀ (Λ : Finset (LatticeLink d N))
        (σ : GaugeConnection G d N),
        Integrable (fun uΛ : LatticeLink d N → G =>
            genCondWeight G d N w Λ σ uΛ)
          (Measure.pi (fun _ : LatticeLink d N => haarG G)))
    (hmeas_condDist : ∀ (Λ : Finset (LatticeLink d N))
        (A : Set (GaugeConnection G d N)),
        MeasurableSet A →
        Measurable (fun σ : GaugeConnection G d N =>
          (genCondMeasure G d N w Λ σ A).toReal))
    (hZcond_meas : ∀ Λ : Finset (LatticeLink d N),
        Measurable (fun σ : GaugeConnection G d N =>
          genCondZ G d N w Λ σ))
    (hinner_meas : ∀ (Λ : Finset (LatticeLink d N))
        (A : Set (GaugeConnection G d N)), MeasurableSet A →
        Measurable (fun σ : GaugeConnection G d N =>
          ∫ uΛ, Set.indicator A
              (fun U => w U)
              (gluedConfig G d N Λ uΛ σ) ∂(productHaar G d N)))
    (hindA_fub_int : ∀ (A : Set (GaugeConnection G d N)), MeasurableSet A →
        Integrable
          (Set.indicator A (fun U => w U))
          (productHaar G d N))
    (hinner_w_over_Z_int : ∀ (Λ : Finset (LatticeLink d N))
        (A : Set (GaugeConnection G d N)), MeasurableSet A →
        Integrable (fun σ : GaugeConnection G d N =>
            (∫ uΛ, Set.indicator A
                (fun U => w U)
                (gluedConfig G d N Λ uΛ σ) ∂(productHaar G d N))
              / genCondZ G d N w Λ σ
            * w σ)
          (productHaar G d N))
    (hμ_prob : IsProbabilityMeasure (genMeasure G d N w)) :
    @IsGibbsMeasure _ _ _ _
      (genGibbsSpec G d N w hw_pos
        hZcond_pos hw_meas hw_integrable_cond hmeas_condDist)
      (genMeasure G d N w) hμ_prob :=
  @IsGibbsMeasure.mk _ _ _ _
    (genGibbsSpec G d N w hw_pos
      hZcond_pos hw_meas hw_integrable_cond hmeas_condDist)
    (genMeasure G d N w) hμ_prob
    (fun Λ A hA =>
      genMeasure_dlr G d N w hw_pos
        hIntegrable_w hw_meas hZcond_pos hw_integrable_cond Λ
        (hZcond_meas Λ) (hinner_meas Λ) hindA_fub_int
        (hinner_w_over_Z_int Λ) A hA)

end
