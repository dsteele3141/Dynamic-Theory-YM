/-
Copyright (c) 2026 Michael R. Douglas; SU(n) port and general-action version 2026 dsteele3141.
Released under Apache 2.0 license as described in the file LICENSE.

# Strong-coupling decay for general local lattice gauge actions

`LGT.MassGap.StrongCoupling` proves Dobrushin uniqueness and exponential decay of
connected correlations for the Wilson action.  Here the same argument is run for an
arbitrary *local potential*

  `w(U) = exp(-∑ₖ Φₖ(U))`,

where each term `Φₖ` depends only on the links in a finite support `supp k`, is
continuous, and has oscillation at most `osc k`.  The model-specific input of the
Wilson proof (the plaquette oscillation bound) is replaced by the bound

  `influence(x, y) ≤ tanh(K(x,y)/2) = (e^K - 1)/(e^K + 1)`,
  `K(x,y) = ∑_{k : x, y ∈ supp k} osc k`,

and the Dobrushin condition `sup_x ∑_y tanh(K(x,y)/2) < 1` (rows and columns) gives
exponential decay of connected two-point functions of bounded local observables
(`gen_covariance_decay_local`).  This is the criterion applied to blocked (MCRG)
effective actions in the DT-YM paper.

Main results:
* `genInfluence_le_of_two_sided`: influence bound from a two-sided weight-ratio bound
  (any positive continuous bounded weight).
* `pot_influence_le`: the local-potential influence bound above.
* `potDobrushin`: the Dobrushin condition from row/column sums.
* `gen_covariance_decay_local`: covariance decay `≤ 2 Bf Bg ∑ α^dist / (1 - α)`.
-/

import LGT.General.GenGibbs
import LGT.MassGap.StrongCoupling

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable [SecondCountableTopology G] [HasHaarProbability G]
variable (d N : ℕ) [Fintype (LatticeLink d N)] [DecidableEq (LatticeLink d N)]

/-! ## Plumbing for a continuous, positive, bounded weight -/

theorem genCondWeight_integrable (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hw_cont : Continuous w) (M : ℝ) (hw_le : ∀ U, w U ≤ M)
    (Λ : Finset (LatticeLink d N)) (σ : GaugeConnection G d N) :
    Integrable (fun uΛ : LatticeLink d N → G => genCondWeight G d N w Λ σ uΛ)
      (Measure.pi (fun _ : LatticeLink d N => haarG G)) := by
  have hmeas : Measurable (fun uΛ : LatticeLink d N → G => genCondWeight G d N w Λ σ uΛ) :=
    hw_cont.measurable.comp (measurable_gluedConfig G d N Λ σ)
  refine Integrable.of_bound hmeas.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun u => ?_)
  show ‖w (gluedConfig G d N Λ u σ)‖ ≤ M
  rw [Real.norm_of_nonneg (hw_pos _).le]
  exact hw_le _

theorem genW_integrable (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hw_cont : Continuous w) (M : ℝ) (hw_le : ∀ U, w U ≤ M) :
    Integrable (fun U => w U) (productHaar G d N) := by
  refine Integrable.of_bound hw_cont.measurable.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_of_nonneg (hw_pos _).le]
  exact hw_le _

theorem genCondZ_pos (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hw_cont : Continuous w) (M : ℝ) (hw_le : ∀ U, w U ≤ M)
    (Λ : Finset (LatticeLink d N)) (σ : GaugeConnection G d N) :
    0 < genCondZ G d N w Λ σ := by
  unfold genCondZ
  have hsupp : Function.support
      (fun u : LatticeLink d N → G => w (gluedConfig G d N Λ u σ)) = Set.univ :=
    Set.eq_univ_of_forall (fun u => (hw_pos _).ne')
  refine (integral_pos_iff_support_of_nonneg (fun u => (hw_pos _).le)
    (genCondWeight_integrable G d N w hw_pos hw_cont M hw_le Λ σ)).mpr ?_
  rw [hsupp]
  simp

theorem continuous_genCondZ (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hw_cont : Continuous w) (M : ℝ) (hw_le : ∀ U, w U ≤ M)
    (Λ : Finset (LatticeLink d N)) :
    Continuous (fun σ => genCondZ G d N w Λ σ) := by
  unfold genCondZ
  refine continuous_of_dominated (bound := fun _ => M) (fun σ => ?_) (fun σ => ?_)
    (integrable_const M) ?_
  · exact (hw_cont.measurable.comp (measurable_gluedConfig G d N Λ σ)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => ?_
    show ‖w (gluedConfig G d N Λ u σ)‖ ≤ M
    rw [Real.norm_of_nonneg (hw_pos _).le]
    exact hw_le _
  · exact Filter.Eventually.of_forall fun u =>
      hw_cont.comp (continuous_gluedConfig_sigma G d N Λ u)

theorem measurable_genCondZ (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hw_cont : Continuous w) (M : ℝ) (hw_le : ∀ U, w U ≤ M)
    (Λ : Finset (LatticeLink d N)) :
    Measurable (fun σ => genCondZ G d N w Λ σ) :=
  (continuous_genCondZ G d N w hw_pos hw_cont M hw_le Λ).measurable

theorem measurable_gen_inner (w : GaugeConnection G d N → ℝ) (hw_cont : Continuous w)
    (Λ : Finset (LatticeLink d N))
    (A : Set (GaugeConnection G d N)) (hA : MeasurableSet A) :
    Measurable (fun σ : GaugeConnection G d N =>
      ∫ uΛ, Set.indicator A (fun U => w U)
          (gluedConfig G d N Λ uΛ σ) ∂(productHaar G d N)) := by
  unfold productHaar
  have hglue_joint : Measurable
      (fun (p : (LatticeLink d N → G) × (LatticeLink d N → G)) =>
        gluedConfig G d N Λ p.2 p.1) := by
    apply measurable_pi_iff.mpr; intro e
    by_cases he : e ∈ Λ
    · have : (fun p : (LatticeLink d N → G) × (LatticeLink d N → G) =>
          gluedConfig G d N Λ p.2 p.1 e) = fun p => p.2 e := by
        funext p; simp [gluedConfig, he]
      rw [this]; exact (measurable_pi_apply e).comp measurable_snd
    · have : (fun p : (LatticeLink d N → G) × (LatticeLink d N → G) =>
          gluedConfig G d N Λ p.2 p.1 e) = fun p => p.1 e := by
        funext p; simp [gluedConfig, he]
      rw [this]; exact (measurable_pi_apply e).comp measurable_fst
  have hf_meas : Measurable
      (fun (p : (LatticeLink d N → G) × (LatticeLink d N → G)) =>
        Set.indicator A (fun U => w U) (gluedConfig G d N Λ p.2 p.1)) :=
    (hw_cont.measurable.indicator hA).comp hglue_joint
  exact (hf_meas.stronglyMeasurable.integral_prod_right').measurable

theorem measurable_genCondMeasure_toReal (w : GaugeConnection G d N → ℝ)
    (hw_pos : ∀ U, 0 < w U) (hw_cont : Continuous w) (M : ℝ) (hw_le : ∀ U, w U ≤ M)
    (Λ : Finset (LatticeLink d N))
    (A : Set (GaugeConnection G d N)) (hA : MeasurableSet A) :
    Measurable (fun σ : GaugeConnection G d N =>
      (genCondMeasure G d N w Λ σ A).toReal) := by
  have hfun_eq : (fun σ => (genCondMeasure G d N w Λ σ A).toReal) =
      fun σ => (∫ uΛ, Set.indicator A (fun U => w U)
            (gluedConfig G d N Λ uΛ σ) ∂(productHaar G d N))
        / genCondZ G d N w Λ σ := by
    funext σ
    exact genCondMeasure_apply_toReal G d N w hw_pos hw_cont.measurable Λ σ
      (genCondZ_pos G d N w hw_pos hw_cont M hw_le Λ σ)
      (genCondWeight_integrable G d N w hw_pos hw_cont M hw_le Λ σ) A hA
  rw [hfun_eq]
  exact (measurable_gen_inner G d N w hw_cont Λ A hA).div
    (measurable_genCondZ G d N w hw_pos hw_cont M hw_le Λ)

theorem integrable_gen_inner_w_over_Z (w : GaugeConnection G d N → ℝ)
    (hw_pos : ∀ U, 0 < w U) (hw_cont : Continuous w) (M : ℝ) (hw_le : ∀ U, w U ≤ M)
    (Λ : Finset (LatticeLink d N))
    (A : Set (GaugeConnection G d N)) (hA : MeasurableSet A) :
    Integrable (fun σ : GaugeConnection G d N =>
        (∫ uΛ, Set.indicator A (fun U => w U)
            (gluedConfig G d N Λ uΛ σ) ∂(productHaar G d N))
          / genCondZ G d N w Λ σ * w σ) (productHaar G d N) := by
  have hfun_eq : (fun σ : GaugeConnection G d N =>
        (∫ uΛ, Set.indicator A (fun U => w U)
            (gluedConfig G d N Λ uΛ σ) ∂(productHaar G d N))
          / genCondZ G d N w Λ σ * w σ) =
      fun σ => (genCondMeasure G d N w Λ σ A).toReal * w σ := by
    funext σ
    rw [← genCondMeasure_apply_toReal G d N w hw_pos hw_cont.measurable Λ σ
      (genCondZ_pos G d N w hw_pos hw_cont M hw_le Λ σ)
      (genCondWeight_integrable G d N w hw_pos hw_cont M hw_le Λ σ) A hA]
  rw [hfun_eq]
  have hm := measurable_genCondMeasure_toReal G d N w hw_pos hw_cont M hw_le Λ A hA
  refine Integrable.of_bound (hm.mul hw_cont.measurable).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun σ => ?_)
  have hcm_nn : 0 ≤ (genCondMeasure G d N w Λ σ A).toReal := ENNReal.toReal_nonneg
  have hcm_le : (genCondMeasure G d N w Λ σ A).toReal ≤ 1 := by
    apply ENNReal.toReal_le_of_le_ofReal zero_le_one
    calc genCondMeasure G d N w Λ σ A
        ≤ genCondMeasure G d N w Λ σ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := genCondMeasure_total G d N w hw_pos Λ σ
          (genCondZ_pos G d N w hw_pos hw_cont M hw_le Λ σ) hw_cont.measurable
          (genCondWeight_integrable G d N w hw_pos hw_cont M hw_le Λ σ)
      _ = ENNReal.ofReal 1 := by simp
  rw [Real.norm_of_nonneg (mul_nonneg hcm_nn (hw_pos σ).le)]
  calc (genCondMeasure G d N w Λ σ A).toReal * w σ ≤ 1 * w σ :=
        mul_le_mul_of_nonneg_right hcm_le (hw_pos σ).le
    _ ≤ M := by rw [one_mul]; exact hw_le σ

theorem genIndicator_integrable (w : GaugeConnection G d N → ℝ)
    (hw_pos : ∀ U, 0 < w U) (hw_cont : Continuous w) (M : ℝ) (hw_le : ∀ U, w U ≤ M)
    (A : Set (GaugeConnection G d N)) (hA : MeasurableSet A) :
    Integrable (Set.indicator A (fun U => w U)) (productHaar G d N) :=
  (genW_integrable G d N w hw_pos hw_cont M hw_le).indicator hA

/-- The Gibbs specification of a continuous, positive, bounded weight, with all
measurability side conditions discharged. -/
def genSpec (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hw_cont : Continuous w) (M : ℝ) (hw_le : ∀ U, w U ≤ M) :
    GibbsSpec (LatticeLink d N) G :=
  genGibbsSpec G d N w hw_pos (genCondZ_pos G d N w hw_pos hw_cont M hw_le)
    hw_cont.measurable (genCondWeight_integrable G d N w hw_pos hw_cont M hw_le)
    (fun Λ A hA => measurable_genCondMeasure_toReal G d N w hw_pos hw_cont M hw_le Λ A hA)

theorem genSpec_isGibbs (w : GaugeConnection G d N → ℝ) (hw_pos : ∀ U, 0 < w U)
    (hw_cont : Continuous w) (M : ℝ) (hw_le : ∀ U, w U ≤ M) :
    @IsGibbsMeasure _ _ _ _ (genSpec G d N w hw_pos hw_cont M hw_le)
      (genMeasure G d N w)
      (genMeasure_isProbabilityMeasure G d N w hw_pos
        (genW_integrable G d N w hw_pos hw_cont M hw_le) hw_cont.measurable) :=
  genMeasure_isGibbs G d N w hw_pos (genW_integrable G d N w hw_pos hw_cont M hw_le)
    hw_cont.measurable (genCondZ_pos G d N w hw_pos hw_cont M hw_le)
    (genCondWeight_integrable G d N w hw_pos hw_cont M hw_le)
    (fun Λ A hA => measurable_genCondMeasure_toReal G d N w hw_pos hw_cont M hw_le Λ A hA)
    (measurable_genCondZ G d N w hw_pos hw_cont M hw_le)
    (fun Λ A hA => measurable_gen_inner G d N w hw_cont Λ A hA)
    (fun A hA => genIndicator_integrable G d N w hw_pos hw_cont M hw_le A hA)
    (fun Λ A hA => integrable_gen_inner_w_over_Z G d N w hw_pos hw_cont M hw_le Λ A hA)
    _

/-! ## Influence from a two-sided weight-ratio bound -/

private lemma gen_odds_key {a b a' b' e c K E : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (I1 : a' ≤ e * c * a) (I2 : E * c * b ≤ b') (hE : K * E = e) (hK : 0 ≤ K) :
    a' * b ≤ K * (a * b') :=
  calc a' * b ≤ e * c * a * b := mul_le_mul_of_nonneg_right I1 hb
    _ = K * (a * (E * c * b)) := by rw [← hE]; ring
    _ ≤ K * (a * b') := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left I2 ha) hK

private lemma gen_odds_div {a b a' b' Zσ Zτ K : ℝ} (hZσ : 0 < Zσ) (hZτ : 0 < Zτ)
    (key : a' * b ≤ K * (a * b')) :
    a' / Zτ * (b / Zσ) ≤ K * (a / Zσ * (b' / Zτ)) := by
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm Zσ Zτ, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right key (by positivity)

/-- **Cylinder odds bound.** If `w(glue_x u τ) / w(glue_x u σ)` lies in
`[e^{-K} c, e^{K} c]` for all `u` (some `c > 0`), the single-link conditional
measures satisfy `P_τ(A) P_σ(Aᶜ) ≤ e^{2K} P_σ(A) P_τ(Aᶜ)` on cylinders. -/
theorem genCondMeasure_cylinder_odds (w : GaugeConnection G d N → ℝ)
    (hw_pos : ∀ U, 0 < w U) (hw_cont : Continuous w) (M : ℝ) (hw_le : ∀ U, w U ≤ M)
    (x : LatticeLink d N) (K : ℝ) (σ τ : GaugeConnection G d N)
    (hpt : ∃ c : ℝ, 0 < c ∧ ∀ u : LatticeLink d N → G,
      Real.exp (-K) * c * w (gluedConfig G d N ({x} : Finset _) u σ) ≤
          w (gluedConfig G d N ({x} : Finset _) u τ) ∧
        w (gluedConfig G d N ({x} : Finset _) u τ) ≤
          Real.exp K * c * w (gluedConfig G d N ({x} : Finset _) u σ))
    (B : Set G) (hB : MeasurableSet B) :
    (genCondMeasure G d N w ({x} : Finset _) τ
        ((fun U : GaugeConnection G d N => U x) ⁻¹' B)).toReal *
      (genCondMeasure G d N w ({x} : Finset _) σ
        ((fun U : GaugeConnection G d N => U x) ⁻¹' Bᶜ)).toReal ≤
    Real.exp (2 * K) *
      ((genCondMeasure G d N w ({x} : Finset _) σ
          ((fun U : GaugeConnection G d N => U x) ⁻¹' B)).toReal *
        (genCondMeasure G d N w ({x} : Finset _) τ
          ((fun U : GaugeConnection G d N => U x) ⁻¹' Bᶜ)).toReal) := by
  have hx_mem : x ∈ ({x} : Finset (LatticeLink d N)) := Finset.mem_singleton_self x
  have hpre : ∀ B' : Set G, MeasurableSet B' →
      MeasurableSet ((fun U : GaugeConnection G d N => U x) ⁻¹' B') :=
    fun B' hB' => (measurable_pi_apply x) hB'
  have hZ := genCondZ_pos G d N w hw_pos hw_cont M hw_le
  have hI := genCondWeight_integrable G d N w hw_pos hw_cont M hw_le
  have hw_meas : Measurable (fun U => w U) := hw_cont.measurable
  rw [genCondMeasure_apply_toReal G d N w hw_pos hw_meas ({x} : Finset _)
        σ (hZ {x} σ) (hI {x} σ) _ (hpre B hB),
      genCondMeasure_apply_toReal G d N w hw_pos hw_meas ({x} : Finset _)
        τ (hZ {x} τ) (hI {x} τ) _ (hpre B hB),
      genCondMeasure_apply_toReal G d N w hw_pos hw_meas ({x} : Finset _)
        σ (hZ {x} σ) (hI {x} σ) _ (hpre Bᶜ hB.compl),
      genCondMeasure_apply_toReal G d N w hw_pos hw_meas ({x} : Finset _)
        τ (hZ {x} τ) (hI {x} τ) _ (hpre Bᶜ hB.compl)]
  obtain ⟨c, hc, hpt⟩ := hpt
  have hM0 : 0 ≤ M := (hw_pos (fun _ => 1)).le.trans (hw_le _)
  have hint : ∀ (ρ : GaugeConnection G d N) (S : Set (GaugeConnection G d N)),
      MeasurableSet S →
      Integrable (fun u => S.indicator (fun U => w U)
        (gluedConfig G d N ({x} : Finset _) u ρ)) (productHaar G d N) :=
    fun ρ S hS => (integrable_const (μ := productHaar G d N) M).mono
      ((hw_meas.indicator hS).comp
        (measurable_gluedConfig G d N ({x} : Finset _) ρ)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u => by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg
          (fun _ _ => (hw_pos _).le) _), Real.norm_of_nonneg hM0]
        exact Set.indicator_apply_le' (fun _ => hw_le _) (fun _ => hM0)))
  have hnn : ∀ (ρ : GaugeConnection G d N) (S : Set (GaugeConnection G d N)),
      0 ≤ ∫ u, S.indicator (fun U => w U)
        (gluedConfig G d N ({x} : Finset _) u ρ) ∂productHaar G d N :=
    fun ρ S => MeasureTheory.integral_nonneg (fun u => Set.indicator_nonneg
      (fun _ _ => (hw_pos _).le) _)
  have hmem : ∀ (B' : Set G) (u : LatticeLink d N → G),
      gluedConfig G d N ({x} : Finset _) u σ ∈
          (fun U : GaugeConnection G d N => U x) ⁻¹' B' ↔
        gluedConfig G d N ({x} : Finset _) u τ ∈
          (fun U : GaugeConnection G d N => U x) ⁻¹' B' := by
    intro B' u
    simp only [Set.mem_preimage, gluedConfig_eq_inside G d N _ u σ x hx_mem,
      gluedConfig_eq_inside G d N _ u τ x hx_mem]
  have hup : ∀ (B' : Set G) (u : LatticeLink d N → G),
      ((fun U : GaugeConnection G d N => U x) ⁻¹' B').indicator
          (fun U => w U) (gluedConfig G d N ({x} : Finset _) u τ) ≤
        Real.exp K * c * ((fun U : GaugeConnection G d N => U x) ⁻¹' B').indicator
          (fun U => w U) (gluedConfig G d N ({x} : Finset _) u σ) := by
    intro B' u
    by_cases h : gluedConfig G d N ({x} : Finset _) u σ ∈
        (fun U : GaugeConnection G d N => U x) ⁻¹' B'
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem B' u).mp h)]
      exact (hpt u).2
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (fun h' => h ((hmem B' u).mpr h'))]
      simp
  have hlo : ∀ (B' : Set G) (u : LatticeLink d N → G),
      Real.exp (-K) * c * ((fun U : GaugeConnection G d N => U x) ⁻¹' B').indicator
          (fun U => w U) (gluedConfig G d N ({x} : Finset _) u σ) ≤
        ((fun U : GaugeConnection G d N => U x) ⁻¹' B').indicator
          (fun U => w U) (gluedConfig G d N ({x} : Finset _) u τ) := by
    intro B' u
    by_cases h : gluedConfig G d N ({x} : Finset _) u σ ∈
        (fun U : GaugeConnection G d N => U x) ⁻¹' B'
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem B' u).mp h)]
      exact (hpt u).1
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (fun h' => h ((hmem B' u).mpr h'))]
      simp
  have I1 := (MeasureTheory.integral_mono (hint τ _ (hpre B hB))
    ((hint σ _ (hpre B hB)).const_mul (Real.exp K * c)) (hup B)).trans_eq
    (integral_const_mul _ _)
  have I2 := (integral_const_mul _ _).symm.trans_le
    (MeasureTheory.integral_mono ((hint σ _ (hpre Bᶜ hB.compl)).const_mul
      (Real.exp (-K) * c)) (hint τ _ (hpre Bᶜ hB.compl)) (hlo Bᶜ))
  have hE : Real.exp (2 * K) * Real.exp (-K) = Real.exp K := by
    rw [← Real.exp_add]; congr 1; ring
  exact gen_odds_div (hZ {x} σ) (hZ {x} τ)
    (gen_odds_key (hnn σ _) (hnn σ _) I1 I2 hE (Real.exp_pos _).le)

/-- **Influence from a two-sided weight-ratio bound**: `C(x,y) ≤ tanh(K/2)`. -/
theorem genInfluence_le_of_two_sided (w : GaugeConnection G d N → ℝ)
    (hw_pos : ∀ U, 0 < w U) (hw_cont : Continuous w) (M : ℝ) (hw_le : ∀ U, w U ≤ M)
    (x y : LatticeLink d N) (K : ℝ) (hK : 0 ≤ K)
    (hpt : ∀ σ τ : GaugeConnection G d N, (∀ z, z ≠ y → σ z = τ z) →
      ∃ c : ℝ, 0 < c ∧ ∀ u : LatticeLink d N → G,
        Real.exp (-K) * c * w (gluedConfig G d N ({x} : Finset _) u σ) ≤
            w (gluedConfig G d N ({x} : Finset _) u τ) ∧
          w (gluedConfig G d N ({x} : Finset _) u τ) ≤
            Real.exp K * c * w (gluedConfig G d N ({x} : Finset _) u σ)) :
    influenceCoeff (genSpec G d N w hw_pos hw_cont M hw_le) x y ≤
      (Real.exp K - 1) / (Real.exp K + 1) :=
  influenceCoeff_le_of_cylinder_odds_bound _ x y K hK
    (fun σ τ hdiff B hB =>
      genCondMeasure_cylinder_odds G d N w hw_pos hw_cont M hw_le x K σ τ
        (hpt σ τ hdiff) B hB)

/-- Self-influence vanishes (consistency of the specification). -/
theorem genInfluence_self (w : GaugeConnection G d N → ℝ)
    (hw_pos : ∀ U, 0 < w U) (hw_cont : Continuous w) (M : ℝ) (hw_le : ∀ U, w U ≤ M)
    (x : LatticeLink d N) :
    influenceCoeff (genSpec G d N w hw_pos hw_cont M hw_le) x x = 0 := by
  set γ := genSpec G d N w hw_pos hw_cont M hw_le
  have hle : influenceCoeff γ x x ≤ 1 - Real.exp (-(0 : ℝ)) :=
    influenceCoeff_le_of_cylinder_ratio_bound_nocount γ x x 0 le_rfl
      (fun σ τ hdiff B hB => by
        rw [Real.exp_zero, one_mul]
        have heq := γ.consistent {x} σ τ
          (fun z hz => hdiff z (by rwa [Finset.mem_singleton] at hz))
        rw [heq])
  simp [Real.exp_zero] at hle
  exact le_antisymm hle (influenceCoeff_nonneg γ x x)

/-! ## Local potentials -/

section LocalPotential

variable {ι : Type*} [Fintype ι]

/-- The weight `exp(-∑ₖ Φₖ)` of a finite family of potential terms. -/
def potWeight (Φ : ι → GaugeConnection G d N → ℝ) (U : GaugeConnection G d N) : ℝ :=
  Real.exp (-(∑ k, Φ k U))

/-- `K(x,y) = ∑_{k : x, y ∈ supp k} osc k`. -/
def potK (supp : ι → Finset (LatticeLink d N)) (osc : ι → ℝ) (x y : LatticeLink d N) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => x ∈ supp k ∧ y ∈ supp k), osc k

/-- The influence bound `tanh(K(x,y)/2) = (e^K - 1)/(e^K + 1)` for `x ≠ y`, and `0` on
the diagonal. -/
def potInfl (supp : ι → Finset (LatticeLink d N)) (osc : ι → ℝ) (x y : LatticeLink d N) :
    ℝ :=
  if x = y then 0 else
    (Real.exp (potK d N supp osc x y) - 1) / (Real.exp (potK d N supp osc x y) + 1)

/-- A uniform upper bound for `potWeight`. -/
def potBound (Φ : ι → GaugeConnection G d N → ℝ) (osc : ι → ℝ) : ℝ :=
  Real.exp (∑ k, (osc k - Φ k (fun _ => 1)))

theorem pot_pos (Φ : ι → GaugeConnection G d N → ℝ) :
    ∀ U, 0 < potWeight G d N Φ U := fun _ => Real.exp_pos _

theorem pot_cont (Φ : ι → GaugeConnection G d N → ℝ) (hcont : ∀ k, Continuous (Φ k)) :
    Continuous (potWeight G d N Φ) := by
  unfold potWeight
  exact Real.continuous_exp.comp (continuous_finsetSum _ fun k _ => hcont k).neg

theorem pot_le (Φ : ι → GaugeConnection G d N → ℝ) (osc : ι → ℝ)
    (hosc : ∀ k U V, |Φ k U - Φ k V| ≤ osc k) :
    ∀ U, potWeight G d N Φ U ≤ potBound G d N Φ osc := by
  intro U
  unfold potWeight potBound
  apply Real.exp_le_exp.mpr
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro k _
  linarith [(abs_le.mp (hosc k (fun _ => 1) U)).2]

theorem potK_nonneg (Φ : ι → GaugeConnection G d N → ℝ)
    (supp : ι → Finset (LatticeLink d N)) (osc : ι → ℝ)
    (hosc : ∀ k U V, |Φ k U - Φ k V| ≤ osc k) (x y : LatticeLink d N) :
    0 ≤ potK d N supp osc x y :=
  Finset.sum_nonneg fun k _ => (abs_nonneg _).trans (hosc k (fun _ => 1) (fun _ => 1))

/-- The specification of a local potential. -/
def potSpec (Φ : ι → GaugeConnection G d N → ℝ) (osc : ι → ℝ)
    (hcont : ∀ k, Continuous (Φ k)) (hosc : ∀ k U V, |Φ k U - Φ k V| ≤ osc k) :
    GibbsSpec (LatticeLink d N) G :=
  genSpec G d N (potWeight G d N Φ) (pot_pos G d N Φ) (pot_cont G d N Φ hcont)
    (potBound G d N Φ osc) (pot_le G d N Φ osc hosc)

/-- Two-sided ratio bound for a local potential: terms not containing `x` give the
constant `c`; terms containing `x` but not `y` cancel; terms containing both move by
at most `osc k` each. -/
theorem pot_two_sided (supp : ι → Finset (LatticeLink d N))
    (Φ : ι → GaugeConnection G d N → ℝ) (osc : ι → ℝ)
    (hloc : ∀ k U V, (∀ e ∈ supp k, U e = V e) → Φ k U = Φ k V)
    (hosc : ∀ k U V, |Φ k U - Φ k V| ≤ osc k)
    (x y : LatticeLink d N) (σ τ : GaugeConnection G d N)
    (hdiff : ∀ z, z ≠ y → σ z = τ z) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : LatticeLink d N → G,
      Real.exp (-(potK d N supp osc x y)) * c *
          potWeight G d N Φ (gluedConfig G d N ({x} : Finset _) u σ) ≤
        potWeight G d N Φ (gluedConfig G d N ({x} : Finset _) u τ) ∧
      potWeight G d N Φ (gluedConfig G d N ({x} : Finset _) u τ) ≤
        Real.exp (potK d N supp osc x y) * c *
          potWeight G d N Φ (gluedConfig G d N ({x} : Finset _) u σ) := by
  have hkey : ∀ u : LatticeLink d N → G,
      (∑ k, Φ k (gluedConfig G d N ({x} : Finset _) u σ)) -
          ∑ k, Φ k (gluedConfig G d N ({x} : Finset _) u τ) =
        (∑ k ∈ Finset.univ.filter (fun k => x ∈ supp k ∧ y ∈ supp k),
            (Φ k (gluedConfig G d N ({x} : Finset _) u σ) -
              Φ k (gluedConfig G d N ({x} : Finset _) u τ))) +
          ∑ k ∈ Finset.univ.filter (fun k => ¬(x ∈ supp k ∧ y ∈ supp k)),
            (Φ k σ - Φ k τ) := by
    intro u
    rw [← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k => x ∈ supp k ∧ y ∈ supp k)]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_filter] at hk
    by_cases hx : x ∈ supp k
    · have hy : y ∉ supp k := fun hy => hk.2 ⟨hx, hy⟩
      have hne : ∀ e ∈ supp k, e ≠ y := fun e he h' => hy (by rw [← h']; exact he)
      have e1 : Φ k (gluedConfig G d N ({x} : Finset _) u σ) =
          Φ k (gluedConfig G d N ({x} : Finset _) u τ) :=
        hloc k _ _ (fun e he => by
          simp only [gluedConfig]
          split_ifs
          · rfl
          · exact hdiff e (hne e he))
      have e2 : Φ k σ = Φ k τ := hloc k _ _ (fun e he => hdiff e (hne e he))
      rw [e1, e2, sub_self, sub_self]
    · have hout : ∀ e ∈ supp k, e ∉ ({x} : Finset (LatticeLink d N)) := by
        intro e he hex
        rw [Finset.mem_singleton] at hex
        exact hx (hex ▸ he)
      have e1 : Φ k (gluedConfig G d N ({x} : Finset _) u σ) = Φ k σ :=
        hloc k _ _ (fun e he => gluedConfig_eq_outside G d N _ u σ e (hout e he))
      have e2 : Φ k (gluedConfig G d N ({x} : Finset _) u τ) = Φ k τ :=
        hloc k _ _ (fun e he => gluedConfig_eq_outside G d N _ u τ e (hout e he))
      rw [e1, e2]
  have hD : ∀ u : LatticeLink d N → G,
      |∑ k ∈ Finset.univ.filter (fun k => x ∈ supp k ∧ y ∈ supp k),
          (Φ k (gluedConfig G d N ({x} : Finset _) u σ) -
            Φ k (gluedConfig G d N ({x} : Finset _) u τ))| ≤ potK d N supp osc x y :=
    fun u => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => hosc k _ _)
  refine ⟨Real.exp (∑ k ∈ Finset.univ.filter (fun k => ¬(x ∈ supp k ∧ y ∈ supp k)),
      (Φ k σ - Φ k τ)), Real.exp_pos _, fun u => ?_⟩
  have h1 := hkey u
  have h2 := abs_le.mp (hD u)
  unfold potWeight
  constructor
  · rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [h2.1, h2.2]
  · rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [h2.1, h2.2]

/-- **Local-potential influence bound**: `C(x,y) ≤ potInfl x y`. -/
theorem pot_influence_le (supp : ι → Finset (LatticeLink d N))
    (Φ : ι → GaugeConnection G d N → ℝ) (osc : ι → ℝ)
    (hcont : ∀ k, Continuous (Φ k))
    (hloc : ∀ k U V, (∀ e ∈ supp k, U e = V e) → Φ k U = Φ k V)
    (hosc : ∀ k U V, |Φ k U - Φ k V| ≤ osc k)
    (x y : LatticeLink d N) :
    influenceCoeff (potSpec G d N Φ osc hcont hosc) x y ≤ potInfl d N supp osc x y := by
  unfold potInfl
  split_ifs with hxy
  · subst hxy
    exact (genInfluence_self G d N _ (pot_pos G d N Φ) (pot_cont G d N Φ hcont) _
      (pot_le G d N Φ osc hosc) x).le
  · exact genInfluence_le_of_two_sided G d N _ (pot_pos G d N Φ) (pot_cont G d N Φ hcont) _
      (pot_le G d N Φ osc hosc) x y _ (potK_nonneg G d N Φ supp osc hosc x y)
      (fun σ τ hdiff => pot_two_sided G d N supp Φ osc hloc hosc x y σ τ hdiff)

/-- **Dobrushin condition for a local potential** from row and column sums of
`potInfl`. -/
def potDobrushin (supp : ι → Finset (LatticeLink d N))
    (Φ : ι → GaugeConnection G d N → ℝ) (osc : ι → ℝ)
    (hcont : ∀ k, Continuous (Φ k))
    (hloc : ∀ k U V, (∀ e ∈ supp k, U e = V e) → Φ k U = Φ k V)
    (hosc : ∀ k U V, |Φ k U - Φ k V| ≤ osc k)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hrow : ∀ x, ∑ y, potInfl d N supp osc x y ≤ α)
    (hcol : ∀ y, ∑ x, potInfl d N supp osc x y ≤ α) :
    DobrushinCondition (potSpec G d N Φ osc hcont hosc) where
  α := α
  hα_pos := hα0
  hα_lt := hα1
  col_summable := fun y => (hasSum_fintype _).summable
  column_bound := fun y => by
    rw [tsum_fintype]
    exact (Finset.sum_le_sum fun x _ =>
      pot_influence_le G d N supp Φ osc hcont hloc hosc x y).trans (hcol y)
  row_summable := fun x => (hasSum_fintype _).summable
  row_bound := fun x => by
    rw [tsum_fintype]
    exact (Finset.sum_le_sum fun y _ =>
      pot_influence_le G d N supp Φ osc hcont hloc hosc x y).trans (hrow x)

/-- Links that share no potential term have zero influence. -/
theorem pot_influence_zero_of_disjoint (supp : ι → Finset (LatticeLink d N))
    (Φ : ι → GaugeConnection G d N → ℝ) (osc : ι → ℝ)
    (hcont : ∀ k, Continuous (Φ k))
    (hloc : ∀ k U V, (∀ e ∈ supp k, U e = V e) → Φ k U = Φ k V)
    (hosc : ∀ k U V, |Φ k U - Φ k V| ≤ osc k)
    (u v : LatticeLink d N) (huv : ∀ k, ¬(u ∈ supp k ∧ v ∈ supp k)) :
    influenceCoeff (potSpec G d N Φ osc hcont hosc) u v = 0 := by
  have hK : potK d N supp osc u v = 0 := by
    unfold potK
    rw [Finset.filter_false_of_mem (fun k _ => huv k)]
    simp
  have h2 : potInfl d N supp osc u v = 0 := by
    unfold potInfl
    split_ifs <;> simp [hK]
  exact le_antisymm ((pot_influence_le G d N supp Φ osc hcont hloc hosc u v).trans h2.le)
    (influenceCoeff_nonneg _ u v)

/-- **Exponential decay of connected correlations for a general local action.**

For a local potential satisfying the Dobrushin condition with constant `α < 1`
(row and column sums of `tanh(K(x,y)/2)`), and any distance `dLink` such that links
at distance `> 1` share no potential term, the connected two-point function of
bounded local observables `f` (supported on `N_f`) and `g` (on `N_g`) satisfies
`|⟨fg⟩ - ⟨f⟩⟨g⟩| ≤ 2 Bf Bg ∑_{x ∈ N_f, y ∈ N_g} α^{dLink y x} / (1 - α)`. -/
theorem gen_covariance_decay_local [Inhabited G]
    (supp : ι → Finset (LatticeLink d N))
    (Φ : ι → GaugeConnection G d N → ℝ) (osc : ι → ℝ)
    (hcont : ∀ k, Continuous (Φ k))
    (hloc : ∀ k U V, (∀ e ∈ supp k, U e = V e) → Φ k U = Φ k V)
    (hosc : ∀ k U V, |Φ k U - Φ k V| ≤ osc k)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hrow : ∀ x, ∑ y, potInfl d N supp osc x y ≤ α)
    (hcol : ∀ y, ∑ x, potInfl d N supp osc x y ≤ α)
    (dLink : LatticeLink d N → LatticeLink d N → ℕ)
    (h_refl : ∀ x, dLink x x = 0)
    (h_triangle : ∀ x y z, dLink x y ≤ dLink x z + dLink z y)
    (h_far : ∀ u v, dLink u v > 1 → ∀ k, ¬(u ∈ supp k ∧ v ∈ supp k))
    (f g : GaugeConnection G d N → ℝ) (hf_meas : Measurable f) (hg_meas : Measurable g)
    (Bf Bg : ℝ) (hBf_nn : 0 ≤ Bf) (hBg_nn : 0 ≤ Bg)
    (hBf : ∀ σ, |f σ| ≤ Bf) (hBg : ∀ σ, |g σ| ≤ Bg)
    (N_f N_g : Finset (LatticeLink d N))
    (hf_local : ∀ σ τ : GaugeConnection G d N, (∀ e ∈ N_f, σ e = τ e) → f σ = f τ)
    (hg_local : ∀ σ τ : GaugeConnection G d N, (∀ e ∈ N_g, σ e = τ e) → g σ = g τ) :
    |∫ U, f U * g U ∂(genMeasure G d N (potWeight G d N Φ)) -
        (∫ U, f U ∂(genMeasure G d N (potWeight G d N Φ))) *
          (∫ U, g U ∂(genMeasure G d N (potWeight G d N Φ)))| ≤
      2 * Bf * Bg * ∑ x ∈ N_f, ∑ y ∈ N_g, α ^ dLink y x / (1 - α) := by
  set γ := potSpec G d N Φ osc hcont hosc with hγ
  -- `GaugeConnection` is a plain `def`, so state the instance on the unfolded type
  -- that the Dobrushin library sees.
  haveI hμ_prob : @IsProbabilityMeasure (LatticeLink d N → G) _
      (genMeasure G d N (potWeight G d N Φ)) :=
    genMeasure_isProbabilityMeasure G d N _ (pot_pos G d N Φ)
      (genW_integrable G d N _ (pot_pos G d N Φ) (pot_cont G d N Φ hcont) _
        (pot_le G d N Φ osc hosc)) (pot_cont G d N Φ hcont).measurable
  haveI hμ_prob' : IsProbabilityMeasure (genMeasure G d N (potWeight G d N Φ)) := hμ_prob
  have hμ : IsGibbsMeasure γ (genMeasure G d N (potWeight G d N Φ)) :=
    genSpec_isGibbs G d N _ (pot_pos G d N Φ) (pot_cont G d N Φ hcont) _
      (pot_le G d N Φ osc hosc)
  let hD : DobrushinCondition γ :=
    potDobrushin G d N supp Φ osc hcont hloc hosc α hα0 hα1 hrow hcol
  have hfin : ∀ z, (Function.support (influenceCoeff γ z ·)).Finite :=
    fun z => Set.toFinite _
  have h_dep : ∀ (z : LatticeLink d N) (B : Set G), MeasurableSet B →
      ∀ (σ τ : GaugeConnection G d N), (∀ e ∈ (hfin z).toFinset, σ e = τ e) →
        (γ.condDist {z} σ ((· z) ⁻¹' B)).toReal =
        (γ.condDist {z} τ ((· z) ⁻¹' B)).toReal :=
    fun z B hB σ τ hagree =>
      condDist_cylinder_eq_of_agree_on_support γ z B hB (hfin z) σ τ hagree
  have h_supp : ∀ u v, dLink u v > 1 → influenceCoeff γ u v = 0 :=
    fun u v huv => pot_influence_zero_of_disjoint G d N supp Φ osc hcont hloc hosc u v
      (h_far u v huv)
  have hf_int : Integrable f (genMeasure G d N (potWeight G d N Φ)) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable Bf
      (Filter.Eventually.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hBf σ)
  have hg_int : Integrable g (genMeasure G d N (potWeight G d N Φ)) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable Bg
      (Filter.Eventually.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hBg σ)
  have hfg_int : Integrable (fun σ => f σ * g σ) (genMeasure G d N (potWeight G d N Φ)) :=
    Integrable.of_bound (hf_meas.mul hg_meas).aestronglyMeasurable (Bf * Bg)
      (Filter.Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hBf σ) (hBg σ) (abs_nonneg _) hBf_nn)
  have hcond := CondKernelDLR.condKernel_ae_bound γ hD (genMeasure G d N (potWeight G d N Φ)) hμ g hg_meas Bg hBg_nn hBg
    N_f N_g hg_local hg_int hfin h_dep
  exact CovarianceBoundMultisite.covariance_bound_gibbs_multisite_general_nn_dist_nocount
    (I := LatticeLink d N) (S := G) γ hD (genMeasure G d N (potWeight G d N Φ)) hμ f g hf_meas hg_meas Bf Bg hBf_nn hBg_nn
    hBf hBg N_f N_g hf_local hg_local hf_int hg_int hfg_int dLink h_refl h_triangle
    h_supp hfin h_dep hcond

end LocalPotential

end
