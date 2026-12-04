import YM.EveryPhase.Projection
import HierarchyBridge
import Construction
import YM.Work.A16
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-!
# A conditional mass gap for the Wilson Yang–Mills hierarchy

Proved against the public OpenAI-YM interface
(`PublicTheory`, `PublicWilson`, `ChallengeSpec`, `HierarchyBridge`), plus the
spectral transfer through OpenAI-YM's internal Euclidean chamber.

* `ClusterHypothesis C m` — the open lattice input: connected moments of two
  time-separated clusters decay like `e^{-mR}` in physical units, uniformly in
  the mesh and the volume.
* `SinglePhase F Q`: almost every phase has the selected phase's public
  correlations. Proved (`singlePhase_of_average`): averaged clustering + a unique
  vacuum in every phase force zero variance over phases; continuity and full
  support of the phase measure give equality everywhere.
* `EnergyGap`, `MassGap` — the spectral conclusions, on the energy–momentum
  projection-valued measure of the reconstructed Wightman theory.
* Part 2 `continuum_cluster`: hypothesis ⇒ the same bound for any Wilson limit.
* `Mollify`: bumps, product tests and Fubini; `point_bound` passes smeared bounds
  to point values.
* Part 3 `semigroup_gap`: abstract log-convexity lemma for a self-adjoint
  contraction semigroup.
* `GapTransfer`: chamber decay on ground^⊥ ⇒ no Wightman energy in `0 < E < m`.
* `PairDecay`, `uniform_of_pairDecay`: word-pair decay ⇒ chamber decay (density).
* `average_of_cluster`: pointwise clustering of `correlation none`;
  `singlePhase_of_average`, then `selected_of_average`.
* `conditional_energy_gap`, `conditional_mass_gap`: the headline, for the
  constructed theory `hierarchy F Q`; `constructed_conditional_gap` supplies the
  Wilson limit from OpenAI-YM's `constructed`, leaving only `H`.
  No `sorry`.
-/
set_option autoImplicit false
noncomputable section
namespace YM.EveryPhase
open Function Set Filter MeasureTheory Measure Boundary Probe Spec Next.BOUNDARY
open scoped Topology NNReal InnerProductSpace ComplexOrder ComplexConjugate
open Spectral OS

namespace GapTransfer

variable {H : Hilbert}

/-- The energy band that a mass gap `m` must leave empty. -/
def gapBand (m : ℝ) : Set E4 := {p | 0 < p timeAxis ∧ p timeAxis < m}

/-- Thin slices `0 < E ≤ m - 1/(n+1)` exhausting the band. -/
def slice (m : ℝ) (n : ℕ) : Set E4 := {p | 0 < p timeAxis ∧ p timeAxis ≤ m - 1 / ((n:ℝ) + 1)}

lemma gapBand_m (m : ℝ) : MeasurableSet (gapBand m) :=
  (measurableSet_lt measurable_const Mink.clock_cont.measurable).inter
    (measurableSet_lt Mink.clock_cont.measurable measurable_const)

lemma slice_m (m : ℝ) (n : ℕ) : MeasurableSet (slice m n) :=
  (measurableSet_lt measurable_const Mink.clock_cont.measurable).inter
    (measurableSet_le Mink.clock_cont.measurable measurable_const)

lemma gapBand_eq (m : ℝ) : gapBand m = ⋃ n, slice m n := by
  ext p; simp only [gapBand, slice, mem_setOf_eq, mem_iUnion]
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h1)
    exact ⟨n, h0, by linarith⟩
  · rintro ⟨n, h0, h1⟩
    refine ⟨h0, lt_of_le_of_lt h1 ?_⟩
    have : 0 < 1 / ((n:ℝ) + 1) := by positivity
    linarith

lemma split_norm (T : OS.Semigroup H timeAxis) (y : H) (t : ℝ≥0) :
    ‖T.E t y‖ ^ 2 = ‖T.orth y‖ ^ 2 + ‖T.E t (y - T.orth y)‖ ^ 2 := by
  have hg : T.orth y ∈ T.ground := T.ground.starProjection_apply_mem y
  have hw : y - T.orth y ∈ T.groundᗮ := T.ground.sub_starProjection_mem_orthogonal y
  have hE : T.E t y = T.orth y + T.E t (y - T.orth y) := by
    rw [map_sub, (T.fixed _).1 hg t]; abel
  have h0 : inner ℂ (T.orth y) (T.E t (y - T.orth y)) = 0 := by
    rw [← T.swing, (T.fixed _).1 hg t]
    exact Submodule.inner_right_of_mem_orthogonal hg hw
  rw [hE, @norm_add_sq ℂ, h0]; simp

lemma boltz_norm (T : OS.Semigroup H timeAxis) (y : H) (t : ℝ≥0) :
    (∫ p, boltz (t + t) p ∂T.ℚmeasure.diagonal y) = ‖T.E t y‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← boltzmann, T.time, ContinuousLinearMap.comp_apply, ← T.swing, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

lemma orth_mass (T : OS.Semigroup H timeAxis) (y : H) :
    (T.ℚmeasure.diagonal y).real zeroE = ‖T.orth y‖ ^ 2 := by
  rw [PVM.same _ zeroE_m, ← reflection_projection]

/-- Euclidean decay on `ground^⊥` empties the band `0 < E < m` of the chamber measure. -/
theorem no_band (T : OS.Semigroup H timeAxis) {m : ℝ}
    (hgap : ∀ (y : H) (t : ℝ≥0), ‖T.E t (y - T.orth y)‖ ≤ Real.exp (-m * t) * ‖y - T.orth y‖)
    (y : H) : T.ℚmeasure.diagonal y (gapBand m) = 0 := by
  set μ := T.ℚmeasure.diagonal y with hμ
  set W := ‖y - T.orth y‖ ^ 2
  have hb : ∀ᵐ p ∂μ, 0 ≤ p timeAxis := T.bright y
  have hpos (s : ℝ≥0) (p : E4) : 0 ≤ boltz s p := (Real.exp_pos _).le
  -- the part of ⟨y, E_{2t} y⟩ above zero energy is at most e^{-2mt}‖w‖²
  have tail (t : ℝ≥0) : ∫ p in aboveE, boltz (t + t) p ∂μ ≤ Real.exp (-m * t) ^ 2 * W := by
    have h1 : ‖T.orth y‖ ^ 2 + ‖T.E t (y - T.orth y)‖ ^ 2 =
        ‖T.orth y‖ ^ 2 + ∫ p in aboveE, boltz (t + t) p ∂μ := by
      rw [← split_norm, ← boltz_norm, residual μ hb, orth_mass]
    have h2 : ‖T.E t (y - T.orth y)‖ ^ 2 ≤ (Real.exp (-m * t) * ‖y - T.orth y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hgap y t) 2
    rw [mul_pow] at h2
    linarith
  have hslice (n : ℕ) : μ (slice m n) = 0 := by
    set δ : ℝ := 1 / ((n:ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hle (t : ℝ≥0) : μ.real (slice m n) ≤ Real.exp (-(2 * δ) * t) * W := by
      have hc : ∀ p ∈ slice m n, Real.exp (-((t + t : ℝ≥0) : ℝ) * (m - δ)) ≤ boltz (t + t) p := by
        intro p hp
        unfold boltz
        apply Real.exp_le_exp.mpr
        have := hp.2
        have ht : (0:ℝ) ≤ ((t + t : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
        nlinarith
      have hint : IntegrableOn (boltz (t + t)) aboveE μ := (boltz_int μ hb _).integrableOn
      have h3 : Real.exp (-((t + t : ℝ≥0) : ℝ) * (m - δ)) * μ.real (slice m n) ≤
          ∫ p in slice m n, boltz (t + t) p ∂μ :=
        setIntegral_ge_of_const_le_real (slice_m m n) (measure_ne_top _ _) hc
          (boltz_int μ hb _).integrableOn
      have h4 : ∫ p in slice m n, boltz (t + t) p ∂μ ≤ ∫ p in aboveE, boltz (t + t) p ∂μ :=
        setIntegral_mono_set hint (Eventually.of_forall (hpos _))
          (Eventually.of_forall fun p hp => (show 0 < p timeAxis from hp.1))
      have h5 := (h3.trans h4).trans (tail t)
      have hsplit : Real.exp (-m * t) ^ 2 =
          Real.exp (-((t + t : ℝ≥0) : ℝ) * (m - δ)) * Real.exp (-(2 * δ) * t) := by
        rw [← Real.exp_add, sq, ← Real.exp_add]; congr 1; push_cast; ring
      rw [hsplit, mul_assoc] at h5
      exact le_of_mul_le_mul_left h5 (Real.exp_pos _)
    have hlim : Tendsto (fun t : ℝ≥0 => Real.exp (-(2 * δ) * t) * W) atTop (𝓝 (0 * W)) := by
      apply Tendsto.mul_const
      apply Real.tendsto_exp_atBot.comp
      apply Tendsto.const_mul_atTop_of_neg (by linarith)
      exact NNReal.tendsto_coe_atTop.mpr tendsto_id
    have h0 : μ.real (slice m n) ≤ 0 := by
      rw [← zero_mul W]; exact ge_of_tendsto' hlim hle
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm h0 measureReal_nonneg)
  rw [gapBand_eq]; exact measure_iUnion_null hslice

variable {G : Gauge} {C : Family G} {S : Table C.book}
    {X : Wightman S} {U : S.Rotation} {W : Surface S} {S₁ : Table C.book}
    {V : Chamber S₁ timeAxis} {J : X.operators.H →L[ℂ] V.H} {h : S.RealSpin}

/-- Through an attachment, the chamber gap empties the Wightman energy band. -/
theorem wightman_no_band (I : Attachment X V J) (Hc : FieldCore W U h X) {m : ℝ}
    (hgap : ∀ (y : V.H) (t : ℝ≥0),
      ‖V.flow.E t (y - V.flow.orth y)‖ ≤ Real.exp (-m * t) * ‖y - V.flow.orth y‖)
    (x : X.operators.H) : X.momentum.region (gapBand m) x = 0 := by
  rw [← X.momentum.null_pair (gapBand_m m), I.measures Hc]
  exact no_band _ hgap _

end GapTransfer
end YM.EveryPhase

namespace YangMills.ConditionalGap
open MeasureTheory Filter Set
open scoped NNReal InnerProductSpace

/-! ## Spectral conclusions -/

/-! ## Mollifiers on configuration space -/

namespace Mollify
open Metric
open scoped Topology

/-- A positive lower bound for finitely many positive numbers. -/
lemma exists_pos_le_all {ι : Type*} [Fintype ι] (f : ι → ℝ) (h : ∀ i, 0 < f i) :
    ∃ c > 0, ∀ i, c ≤ f i := by
  classical
  by_cases hne : Nonempty ι
  · obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image f (Finset.univ_nonempty_iff.mpr hne)
    exact ⟨f i, h i, fun j => hi j (Finset.mem_univ _)⟩
  · exact ⟨1, one_pos, fun i => (hne ⟨i⟩).elim⟩

/-- Points of a configuration are quantitatively separated. -/
lemma sep_exists {n : ℕ} (x : YM.Points n) (hx : x ∈ YM.conf n) :
    ∃ d > 0, ∀ i j, i ≠ j → d ≤ ‖x i - x j‖ := by
  obtain ⟨d, hd, h⟩ := exists_pos_le_all (ι := {p : Fin n × Fin n // p.1 ≠ p.2})
    (fun p => ‖x p.1.1 - x p.1.2‖)
    (fun p => norm_pos_iff.mpr (sub_ne_zero.mpr fun e => p.2 (hx e)))
  exact ⟨d, hd, fun i j hij => h ⟨(i, j), hij⟩⟩

/-- Approximate identity: nonnegative weights of mass one concentrating at `x₀`. -/
lemma tendsto_weights {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) {x₀ : X} (hf : ContinuousAt f x₀) (w : ℕ → X → ℝ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (hw0 : ∀ i z, 0 ≤ w i z) (hw1 : ∀ i, ∫ z, w i z ∂μ = 1)
    (hws : ∀ i z, w i z ≠ 0 → dist z x₀ < r i) (hwi : ∀ i, Integrable (w i) μ)
    (hfi : ∀ i, Integrable (fun z => (w i z : ℂ) * f z) μ) :
    Tendsto (fun i => ∫ z, (w i z : ℂ) * f z ∂μ) atTop (𝓝 (f x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp hf (ε / 2) (by linarith)
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with i hi
  have hwc : Integrable (fun z => (w i z : ℂ) * f x₀) μ :=
    ((hwi i).ofReal (𝕜 := ℂ)).mul_const _
  have hm : ∫ z, (w i z : ℂ) * f x₀ ∂μ = f x₀ := by
    rw [integral_mul_const, integral_complex_ofReal, hw1 i, Complex.ofReal_one, one_mul]
  rw [dist_eq_norm, ← hm, ← integral_sub (hfi i) hwc]
  calc ‖∫ z, ((w i z : ℂ) * f z - (w i z : ℂ) * f x₀) ∂μ‖
      ≤ ∫ z, ‖(w i z : ℂ) * f z - (w i z : ℂ) * f x₀‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, w i z * (ε / 2) ∂μ := by
        refine integral_mono ((hfi i).sub hwc).norm ((hwi i).mul_const _) fun z => ?_
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 i z)]
        by_cases hz : w i z = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left
            (by rw [← dist_eq_norm]; exact (hc ((hws i z hz).trans hi)).le) (hw0 i z)
    _ < ε := by rw [integral_mul_const, hw1 i, one_mul]; linarith

variable {n₁ n₂ : ℕ}

/-- Concatenate two configurations. -/
def join (a : YM.Points n₁) (b : YM.Points n₂) : YM.Points (n₁ + n₂) :=
  WithLp.toLp 2 (Fin.append a.ofLp b.ofLp)

@[simp] lemma join_left (a : YM.Points n₁) (b : YM.Points n₂) (i : Fin n₁) :
    join a b (Fin.castAdd n₂ i) = a i := by simp [join]

@[simp] lemma join_right (a : YM.Points n₁) (b : YM.Points n₂) (i : Fin n₂) :
    join a b (Fin.natAdd n₁ i) = b i := by simp [join]

/-- The split isometry `Points (n₁+n₂) ≃ Points n₁ ×₂ Points n₂`. -/
def splitEquiv (n₁ n₂ : ℕ) :
    YM.Points (n₁ + n₂) ≃ₗᵢ[ℝ] WithLp 2 (YM.Points n₁ × YM.Points n₂) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ YM.E4 finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => YM.E4))

lemma splitEquiv_symm (q : YM.Points n₁ × YM.Points n₂) :
    (splitEquiv n₁ n₂).symm (WithLp.toLp 2 q) = join q.1 q.2 := by
  refine PiLp.ext fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [splitEquiv, join, LinearIsometryEquiv.piLpCongrLeft_symm]

lemma continuous_join : Continuous fun q : YM.Points n₁ × YM.Points n₂ => join q.1 q.2 := by
  have : (fun q : YM.Points n₁ × YM.Points n₂ => join q.1 q.2) =
      (splitEquiv n₁ n₂).symm ∘ WithLp.toLp 2 := funext fun q => (splitEquiv_symm q).symm
  rw [this]
  exact (splitEquiv n₁ n₂).symm.continuous.comp (WithLp.prod_continuous_toLp 2 _ _)

/-- Fubini across the split. -/
lemma integral_split (f : YM.Points (n₁ + n₂) → ℂ) :
    ∫ z, f z = ∫ q : YM.Points n₁ × YM.Points n₂, f (join q.1 q.2) := by
  have h1 : MeasurePreserving (splitEquiv n₁ n₂).symm := (splitEquiv n₁ n₂).symm.measurePreserving
  have h2 : MeasurePreserving (WithLp.toLp 2 : YM.Points n₁ × YM.Points n₂ → _) :=
    WithLp.volume_preserving_toLp _ _
  have h3 := h1.comp h2
  have hm : MeasurableEmbedding ((splitEquiv n₁ n₂).symm ∘ WithLp.toLp 2 :
      YM.Points n₁ × YM.Points n₂ → _) :=
    (splitEquiv n₁ n₂).symm.toHomeomorph.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (YM.Points n₁ × YM.Points n₂)).measurableEmbedding
  rw [← h3.integral_comp hm f]
  exact integral_congr_ae (Eventually.of_forall fun q => by
    simp only [Function.comp_apply, splitEquiv_symm])

/-- Weights continuous with support in shrinking balls inside an open set where `f` is continuous:
the integrability side conditions of `tendsto_weights` hold automatically. -/
lemma integrable_weight {X : Type*} [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {U : Set X} (hU : IsOpen U) (f : X → ℂ) (hf : ContinuousOn f U) (w : X → ℝ)
    (hw : Continuous w) {x₀ : X} {r : ℝ} (hws : ∀ z, w z ≠ 0 → dist z x₀ < r)
    (hb : closedBall x₀ r ⊆ U) :
    Integrable w μ ∧ Integrable (fun z => (w z : ℂ) * f z) μ := by
  have hsub : tsupport w ⊆ closedBall x₀ r :=
    closure_minimal (fun z hz => (hws z hz).le) isClosed_closedBall
  have hc : HasCompactSupport w := (isCompact_closedBall x₀ r).of_isClosed_subset
    (isClosed_tsupport w) hsub
  refine ⟨hw.integrable_of_hasCompactSupport hc, ?_⟩
  have hc' : HasCompactSupport (fun z => (w z : ℂ) * f z) :=
    (hc.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).mul_right
  refine Continuous.integrable_of_hasCompactSupport ?_ hc'
  refine continuous_of_tsupport fun z hz => ?_
  have hs : tsupport (fun z => (w z : ℂ) * f z) ⊆ tsupport w :=
    tsupport_mul_subset_left.trans (closure_mono fun y hy => by simpa using hy)
  have hz' : z ∈ U := hb (hsub (hs hz))
  exact (Complex.continuous_ofReal.comp hw).continuousAt.mul (hf.continuousAt (hU.mem_nhds hz'))

/-- The normalized bump of outer radius `r` at `c`. -/
def bump {n : ℕ} (c : YM.Points n) {r : ℝ} (hr : 0 < r) : ContDiffBump c :=
  ⟨r / 2, r, by positivity, by linarith⟩

lemma bump_ne {n : ℕ} (c : YM.Points n) {r : ℝ} (hr : 0 < r) (z : YM.Points n)
    (h : (bump c hr).normed volume z ≠ 0) : dist z c < r := by
  have : z ∈ Function.support ((bump c hr).normed volume) := h
  rw [ContDiffBump.support_normed_eq] at this
  exact this

/-- The bump as a test function on configurations. -/
def bumpTest {n : ℕ} (c : YM.Points n) {r : ℝ} (hr : 0 < r)
    (hb : closedBall c r ⊆ YM.conf n) : YangMills.WilsonFamily.SeparatedTest n :=
  ⟨fun z => ((bump c hr).normed volume z : ℂ),
    Complex.ofRealCLM.contDiff.comp (bump c hr).contDiff_normed,
    by
      have h := (bump c hr).hasCompactSupport_normed (μ := volume)
      exact h.comp_left Complex.ofReal_zero,
    by
      have : tsupport (fun z => ((bump c hr).normed volume z : ℂ)) =
          tsupport ((bump c hr).normed volume) := by
        unfold tsupport; congr 1; ext z; simp
      rw [this, ContDiffBump.tsupport_normed_eq]
      exact hb⟩

lemma bumpTest_apply {n : ℕ} (c : YM.Points n) {r : ℝ} (hr : 0 < r)
    (hb : closedBall c r ⊆ YM.conf n) (z : YM.Points n) :
    bumpTest c hr hb z = ((bump c hr).normed volume z : ℂ) := rfl

lemma bumpTest_mass {n : ℕ} (c : YM.Points n) {r : ℝ} (hr : 0 < r)
    (hb : closedBall c r ⊆ YM.conf n) : ∫ z, ‖bumpTest c hr hb z‖ = 1 := by
  simp_rw [bumpTest_apply, Complex.norm_real, Real.norm_of_nonneg
    ((bump c hr).nonneg_normed _)]
  exact (bump c hr).integral_normed

lemma bumpTest_tsupport {n : ℕ} (c : YM.Points n) {r : ℝ} (hr : 0 < r)
    (hb : closedBall c r ⊆ YM.conf n) : tsupport (bumpTest c hr hb) ⊆ closedBall c r := by
  have : tsupport (bumpTest c hr hb) = tsupport ((bump c hr).normed volume) := by
    unfold tsupport; congr 1; ext z; simp [bumpTest_apply]
  rw [this, ContDiffBump.tsupport_normed_eq]
  exact subset_rfl

/-- A bump sequence tends to the value at its centre. -/
lemma tendsto_bump {n : ℕ} (c : YM.Points n) (f : YM.Points n → ℂ)
    (hf : ContinuousOn f (YM.conf n)) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
    (hr0 : Tendsto r atTop (𝓝 0)) (hb : ∀ k, closedBall c (r k) ⊆ YM.conf n) :
    Tendsto (fun k => ∫ z, bumpTest c (hr k) (hb k) z * f z) atTop (𝓝 (f c)) := by
  have hc : c ∈ YM.conf n := hb 0 (mem_closedBall_self (hr 0).le)
  have hI := fun k => integrable_weight volume (YM.conf_open n) f hf _
    (bump c (hr k)).continuous_normed (bump_ne c (hr k)) (hb k)
  exact tendsto_weights volume f (hf.continuousAt ((YM.conf_open n).mem_nhds hc))
    (fun k => (bump c (hr k)).normed volume) r hr0 (fun k z => (bump c (hr k)).nonneg_normed z)
    (fun k => (bump c (hr k)).integral_normed) (fun k => bump_ne c (hr k))
    (fun k => (hI k).1) (fun k => (hI k).2)

lemma join_split (z : YM.Points (n₁ + n₂)) :
    join (WithLp.toLp 2 fun i => z.ofLp (Fin.castAdd n₂ i) : YM.Points n₁)
      (WithLp.toLp 2 fun i => z.ofLp (Fin.natAdd n₁ i) : YM.Points n₂) = z := by
  refine PiLp.ext fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [join]

lemma join_mem {a : YM.Points n₁} {b : YM.Points n₂} (ha : a ∈ YM.conf n₁)
    (hb : b ∈ YM.conf n₂) (hab : ∀ i j, a i ≠ b j) : join a b ∈ YM.conf (n₁ + n₂) := by
  change Function.Injective (Fin.append a.ofLp b.ofLp)
  exact Fin.append_injective_iff.mpr ⟨ha, hb, hab⟩

/-- The product of two tests with disjoint point clouds is a test on the joined configuration. -/
def prodTest (t₁ : YangMills.WilsonFamily.SeparatedTest n₁)
    (t₂ : YangMills.WilsonFamily.SeparatedTest n₂)
    (hx : ∀ a ∈ tsupport t₁, ∀ b ∈ tsupport t₂, ∀ i j, a i ≠ b j) :
    YangMills.WilsonFamily.SeparatedTest (n₁ + n₂) :=
  ⟨fun z => t₁ (WithLp.toLp 2 fun i => z.ofLp (Fin.castAdd n₂ i)) *
      t₂ (WithLp.toLp 2 fun i => z.ofLp (Fin.natAdd n₁ i)),
    by
      refine (t₁.contDiff.comp ?_).mul (t₂.contDiff.comp ?_) <;>
        exact contDiff_piLp' 2 fun i => contDiff_piLp_apply 2,
    by
      have hK : IsCompact ((fun q : YM.Points n₁ × YM.Points n₂ => join q.1 q.2) ''
          (tsupport t₁ ×ˢ tsupport t₂)) :=
        (t₁.hasCompactSupport.prod t₂.hasCompactSupport).image continuous_join
      refine HasCompactSupport.intro hK fun z hz => ?_
      by_contra hne
      apply hz
      refine ⟨(_, _), ⟨subset_closure (left_ne_zero_of_mul hne),
        subset_closure (right_ne_zero_of_mul hne)⟩, join_split z⟩,
    by
      have hK : IsCompact ((fun q : YM.Points n₁ × YM.Points n₂ => join q.1 q.2) ''
          (tsupport t₁ ×ˢ tsupport t₂)) :=
        (t₁.hasCompactSupport.prod t₂.hasCompactSupport).image continuous_join
      refine (closure_minimal ?_ hK.isClosed).trans ?_
      · intro z hne
        exact ⟨(_, _), ⟨subset_closure (left_ne_zero_of_mul hne),
          subset_closure (right_ne_zero_of_mul hne)⟩, join_split z⟩
      · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact join_mem (t₁.tsupport_subset ha) (t₂.tsupport_subset hb) (hx a ha b hb)⟩

lemma prodTest_join (t₁ : YangMills.WilsonFamily.SeparatedTest n₁)
    (t₂ : YangMills.WilsonFamily.SeparatedTest n₂) (hx) (a : YM.Points n₁) (b : YM.Points n₂) :
    prodTest t₁ t₂ hx (join a b) = t₁ a * t₂ b := by
  change t₁ (WithLp.toLp 2 fun i => (join a b).ofLp (Fin.castAdd n₂ i)) *
    t₂ (WithLp.toLp 2 fun i => (join a b).ofLp (Fin.natAdd n₁ i)) = _
  congr 2 <;> simp [join]

/-- **Smeared to pointwise.** A bound on smeared connected correlations, for all tests supported
in fixed balls around `x` and `y`, passes to the point values. -/
theorem point_bound (G₁ : YM.Points n₁ → ℂ) (G₂ : YM.Points n₂ → ℂ) (G : YM.Points (n₁ + n₂) → ℂ)
    (h₁ : ContinuousOn G₁ (YM.conf n₁)) (h₂ : ContinuousOn G₂ (YM.conf n₂))
    (h : ContinuousOn G (YM.conf (n₁ + n₂))) (x : YM.Points n₁) (y : YM.Points n₂)
    {ρ : ℝ} (hρ : 0 < ρ) (hx : closedBall x ρ ⊆ YM.conf n₁) (hy : closedBall y ρ ⊆ YM.conf n₂)
    (hxy : ∀ a ∈ closedBall x ρ, ∀ b ∈ closedBall y ρ, ∀ i j, a i ≠ b j) (B : ℝ)
    (hS : ∀ (t₁ : YangMills.WilsonFamily.SeparatedTest n₁)
      (t₂ : YangMills.WilsonFamily.SeparatedTest n₂)
      (u : YangMills.WilsonFamily.SeparatedTest (n₁ + n₂)),
      tsupport t₁ ⊆ closedBall x ρ → tsupport t₂ ⊆ closedBall y ρ →
      (∀ z, u z = t₁ (WithLp.toLp 2 fun i => z.ofLp (Fin.castAdd n₂ i)) *
        t₂ (WithLp.toLp 2 fun i => z.ofLp (Fin.natAdd n₁ i))) →
      ‖(∫ z, u z * G z) - (∫ z, t₁ z * G₁ z) * (∫ z, t₂ z * G₂ z)‖ ≤
        B * (∫ z, ‖t₁ z‖) * (∫ z, ‖t₂ z‖)) :
    ‖G (join x y) - G₁ x * G₂ y‖ ≤ B := by
  set r : ℕ → ℝ := fun k => ρ * (1 / ((k:ℝ) + 1)) with hr_def
  have hr : ∀ k, 0 < r k := fun k => by positivity
  have hle : ∀ k, r k ≤ ρ := fun k => by
    have : 1 / ((k:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    simpa [hr_def] using mul_le_of_le_one_right hρ.le this
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ρ
    rwa [mul_zero] at this
  have hbx : ∀ k, closedBall x (r k) ⊆ YM.conf n₁ :=
    fun k => (closedBall_subset_closedBall (hle k)).trans hx
  have hby : ∀ k, closedBall y (r k) ⊆ YM.conf n₂ :=
    fun k => (closedBall_subset_closedBall (hle k)).trans hy
  let φ := fun k => bumpTest x (hr k) (hbx k)
  let ψ := fun k => bumpTest y (hr k) (hby k)
  have hφ : ∀ k, tsupport (φ k) ⊆ closedBall x ρ :=
    fun k => (bumpTest_tsupport _ _ _).trans (closedBall_subset_closedBall (hle k))
  have hψ : ∀ k, tsupport (ψ k) ⊆ closedBall y ρ :=
    fun k => (bumpTest_tsupport _ _ _).trans (closedBall_subset_closedBall (hle k))
  have hc : ∀ k, ∀ a ∈ tsupport (φ k), ∀ b ∈ tsupport (ψ k), ∀ i j, a i ≠ b j :=
    fun k a ha b hb => hxy a (hφ k ha) b (hψ k hb)
  let U := fun k => prodTest (φ k) (ψ k) (hc k)
  have hbound : ∀ k, ‖(∫ z, U k z * G z) - (∫ z, φ k z * G₁ z) * (∫ z, ψ k z * G₂ z)‖ ≤ B := by
    intro k
    have := hS (φ k) (ψ k) (U k) (hφ k) (hψ k) (fun z => rfl)
    rwa [bumpTest_mass, bumpTest_mass, mul_one, mul_one] at this
  have l1 := tendsto_bump x G₁ h₁ r hr hr0 hbx
  have l2 := tendsto_bump y G₂ h₂ r hr hr0 hby
  -- the joined bump
  let w : ℕ → YM.Points n₁ × YM.Points n₂ → ℝ := fun k q =>
    (bump x (hr k)).normed volume q.1 * (bump y (hr k)).normed volume q.2
  have hU : ∀ k, (∫ z, U k z * G z) =
      ∫ q : YM.Points n₁ × YM.Points n₂, (w k q : ℂ) * G (join q.1 q.2) := by
    intro k
    rw [integral_split]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [U, prodTest_join, φ, ψ, bumpTest_apply, w, Complex.ofReal_mul]
  have hopen : IsOpen ((fun q : YM.Points n₁ × YM.Points n₂ => join q.1 q.2) ⁻¹' YM.conf (n₁ + n₂)) :=
    (YM.conf_open _).preimage continuous_join
  have hfG : ContinuousOn (fun q : YM.Points n₁ × YM.Points n₂ => G (join q.1 q.2))
      ((fun q : YM.Points n₁ × YM.Points n₂ => join q.1 q.2) ⁻¹' YM.conf (n₁ + n₂)) :=
    h.comp continuous_join.continuousOn (fun q hq => hq)
  have hball : ∀ k, closedBall (x, y) (r k) ⊆
      (fun q : YM.Points n₁ × YM.Points n₂ => join q.1 q.2) ⁻¹' YM.conf (n₁ + n₂) := by
    intro k q hq
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hq
    have ha : q.1 ∈ closedBall x ρ := (closedBall_subset_closedBall (hle k)) hq.1
    have hb : q.2 ∈ closedBall y ρ := (closedBall_subset_closedBall (hle k)) hq.2
    exact join_mem (hx ha) (hy hb) (hxy _ ha _ hb)
  have hws : ∀ k q, w k q ≠ 0 → dist q (x, y) < r k := by
    intro k q hq
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨bump_ne x (hr k) _ (left_ne_zero_of_mul hq),
      bump_ne y (hr k) _ (right_ne_zero_of_mul hq)⟩
  have hwc : ∀ k, Continuous (w k) := fun k =>
    ((bump x (hr k)).continuous_normed.comp continuous_fst).mul
      ((bump y (hr k)).continuous_normed.comp continuous_snd)
  have hI := fun k => integrable_weight volume hopen _ hfG (w k) (hwc k) (hws k) (hball k)
  have hxy0 : (x, y) ∈ (fun q : YM.Points n₁ × YM.Points n₂ => join q.1 q.2) ⁻¹' YM.conf (n₁ + n₂) :=
    hball 0 (mem_closedBall_self (hr 0).le)
  have lU : Tendsto (fun k => ∫ z, U k z * G z) atTop (𝓝 (G (join x y))) := by
    simp_rw [hU]
    refine tendsto_weights volume _ (hfG.continuousAt (hopen.mem_nhds hxy0)) w r hr0
      (fun k q => mul_nonneg ((bump x (hr k)).nonneg_normed _) ((bump y (hr k)).nonneg_normed _))
      (fun k => ?_) hws (fun k => (hI k).1) (fun k => (hI k).2)
    rw [Measure.volume_eq_prod, integral_prod_mul (fun a => (bump x (hr k)).normed volume a)
      (fun b => (bump y (hr k)).normed volume b), ContDiffBump.integral_normed,
      ContDiffBump.integral_normed, one_mul]
  exact le_of_tendsto (lU.sub (l1.mul l2)).norm (Eventually.of_forall hbound)

end Mollify

section Spectral
variable {H : HilbertSpace} {Labels : FieldLabels}

/-- No energy strictly between `0` and `m`. -/
def EnergyGap (T : WightmanTheory H Labels) (m : ℝ) : Prop :=
  T.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0

/-- No spectrum on the nonzero part of the forward cone below mass `m`
(Clay's form). -/
def MassGap (T : WightmanTheory H Labels) (m : ℝ) : Prop :=
  T.energyMomentum.projection
    {p | p ∈ forwardCone ∧ p ≠ 0 ∧ minkowskiSquare p < m ^ 2} = 0

/-! ### Lorentz covariance of the energy–momentum measure -/

section Boost
open YM.Mink (Lorentz Ray)
variable (T : WightmanTheory H Labels)

/-- The public symmetry with linear part `k` and no translation. -/
def lorentzSym (k : Lorentz) : T.poincare.Symmetry :=
  T.poincare.coordinates.symm (⟨k.val, k.property⟩, 0)

lemma coord_lorentzSym (k : Lorentz) :
    T.poincare.coordinates (lorentzSym T k) = (⟨k.val, k.property⟩, 0) :=
  T.poincare.coordinates.apply_symm_apply _

lemma sym_translate (k : Lorentz) (x : Spacetime) :
    lorentzSym T k * T.poincare.pureTranslation x =
      T.poincare.pureTranslation (k.act x) * lorentzSym T k := by
  apply T.poincare.coordinates.injective
  obtain ⟨h1, h2⟩ := T.poincare.productCoordinates (lorentzSym T k) (T.poincare.pureTranslation x)
  obtain ⟨h3, h4⟩ :=
    T.poincare.productCoordinates (T.poincare.pureTranslation (k.act x)) (lorentzSym T k)
  obtain ⟨t1, t2⟩ := T.poincare.translationCoordinates x
  obtain ⟨t3, t4⟩ := T.poincare.translationCoordinates (k.act x)
  simp only [coord_lorentzSym, t1, t2, t3, t4] at h1 h2 h3 h4
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [h1, h3, mul_one, one_mul]
  · rw [h2, h4]; simp; rfl

lemma states_translate (k : Lorentz) (x : Spacetime) :
    (T.poincare.onStates (lorentzSym T k)).comp (T.translations.operator x) =
      (T.translations.operator (k.act x)).comp (T.poincare.onStates (lorentzSym T k)) := by
  rw [← T.translationCompatibility, ← T.translationCompatibility, ← T.poincare.composition,
    ← T.poincare.composition, sym_translate]

lemma states_inner (g : T.poincare.Symmetry) (a b : H.carrier) :
    ⟪T.poincare.onStates g a, T.poincare.onStates g b⟫_ℂ = ⟪a, b⟫_ℂ :=
  (⟨(T.poincare.onStates g).toLinearMap, T.poincare.unitary g⟩ :
    H.carrier →ₗᵢ[ℂ] H.carrier).inner_map_map a b

/-- **Covariance.** Rotating the state by `k` pushes its spectral measure forward by the
Euclidean inverse transpose `k.dual`. -/
lemma diagonal_sym (hT : T.Axioms) (k : Lorentz) (ψ : H.carrier) :
    T.energyMomentum.diagonal (T.poincare.onStates (lorentzSym T k) ψ) =
      (T.energyMomentum.diagonal ψ).map k.dual.act := by
  have hc : Continuous k.dual.act := k.dual.act.continuous
  apply Measure.ext_of_charFun
  funext y
  have hy : T.translations.operator y (T.poincare.onStates (lorentzSym T k) ψ) =
      T.poincare.onStates (lorentzSym T k) (T.translations.operator (Lorentz.act k⁻¹ y) ψ) := by
    have := congrArg (fun A => A ψ) (states_translate T k (Lorentz.act k⁻¹ y))
    simp only [ContinuousLinearMap.comp_apply, Lorentz.undoes] at this
    exact this.symm
  rw [hT.w0.spectralRepresentation, hy, states_inner, ← hT.w0.spectralRepresentation,
    charFun_apply, charFun_apply, integral_map hc.aemeasurable (by fun_prop)]
  congr 1; funext p; congr 3
  have := Lorentz.dual_sent k p (Lorentz.act k⁻¹ y)
  rw [Lorentz.undoes] at this
  rw [real_inner_comm, ← this, real_inner_comm]

lemma band_m (m : ℝ) : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < m} :=
  YM.EveryPhase.GapTransfer.gapBand_m m

lemma band_null {m : ℝ} (h : EnergyGap T m) (φ : H.carrier) :
    T.energyMomentum.diagonal φ {p | 0 < time p ∧ time p < m} = 0 := by
  have hd := T.energyMomentum.diagonalIdentity (band_m m) φ
  rw [show T.energyMomentum.projection _ = 0 from h] at hd
  simp only [zero_apply, inner_zero_right, Complex.ofReal_eq_zero] at hd
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hd

/-- Every nonzero forward point of mass below `m` is boosted into the band `0 < E < m`. -/
lemma reach {m : ℝ} (hm : 0 < m) (p : Spacetime)
    (hp : p ∈ forwardCone ∧ p ≠ 0 ∧ minkowskiSquare p < m ^ 2) :
    ∃ k : Lorentz, 0 < time (k.act p) ∧ time (k.act p) < m := by
  obtain ⟨hc, hz, hs⟩ := hp
  change ‖YM.spatial p‖ ≤ YM.time p at hc
  change YM.time p ^ 2 - ‖YM.spatial p‖ ^ 2 < m ^ 2 at hs
  rcases hc.lt_or_eq with hlt | heq
  · -- timelike: boost to rest; the energy is then the mass
    have hin : p ∈ YM.Mink.inside := hlt
    obtain ⟨k, -, hk⟩ := YM.Work.A16.exists_rest_finset p hin Finset.univ
    have h0 : YM.spatial (k.act p) = 0 := PiLp.ext fun i => hk i (Finset.mem_univ _)
    have hpos := ((YM.Mink.strict_self _).1 ((k.stays p).mpr hin)).1
    have hmk := k.keeps p
    simp only [YM.Mink.m, h0, norm_zero] at hmk
    refine ⟨k, hpos, ?_⟩
    change YM.time (k.act p) < m
    nlinarith
  · -- lightlike: boost backwards along the spatial direction until the energy is small
    set T0 := YM.time p
    have hT : 0 < T0 := by
      rcases (norm_nonneg (YM.spatial p)).lt_or_eq with h | h
      · rw [← heq]; exact h
      · exfalso; apply hz
        have hs0 : YM.spatial p = 0 := norm_eq_zero.mp h.symm
        exact YM.Mink.ext_by (by rw [hs0]; ext i; simp [YM.spatial])
          (by change T0 = _; rw [← heq, ← h]; simp [YM.time])
    let u : Ray := ⟨T0⁻¹ • YM.spatial p, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT), heq, inv_mul_cancel₀ hT.ne']⟩
    have hb : u.along p = T0 := by
      simp only [u, Ray.along, real_inner_smul_right, real_inner_self_eq_norm_sq, heq]
      field_simp
    set r := T0 / m
    refine ⟨u.boost (-r), ?_, ?_⟩ <;>
      rw [show time (Lorentz.act (u.boost (-r)) p) = YM.time (u.shift (-r) p) from rfl,
        Ray.newClock, hb, Real.cosh_neg, Real.sinh_neg,
        show Real.cosh r * T0 + -Real.sinh r * T0 = (Real.cosh r - Real.sinh r) * T0 by ring,
        Real.cosh_sub_sinh]
    · positivity
    · have he := Real.add_one_le_exp r
      have hr : m * r = T0 := by simp only [r]; field_simp
      rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos r)]
      nlinarith

lemma massSet_m (m : ℝ) :
    MeasurableSet {p : Spacetime | p ∈ forwardCone ∧ p ≠ 0 ∧ minkowskiSquare p < m ^ 2} := by
  refine YM.Mink.closed_cone.measurableSet.inter
    ((measurableSet_singleton (0 : Spacetime)).compl.inter ?_)
  exact measurableSet_lt
    ((YM.Mink.clock_cont.pow 2).sub (YM.Mink.rest_cont.norm.pow 2)).measurable measurable_const

end Boost

/-- With Poincaré covariance, an energy gap is a mass gap (boost a point of
mass `μ < m` to rest; lightlike points have arbitrarily small energy). -/
theorem massGap_of_energyGap (T : WightmanTheory H Labels) (hT : T.Axioms)
    {m : ℝ} (hm : 0 < m) (h : EnergyGap T m) : MassGap T m := by
  set A := {p : Spacetime | p ∈ forwardCone ∧ p ≠ 0 ∧ minkowskiSquare p < m ^ 2} with hAdef
  let s : YM.Mink.Lorentz → Set Spacetime := fun k => k.act ⁻¹' {p | 0 < time p ∧ time p < m}
  have hs : ∀ k, IsOpen (s k) := fun k =>
    ((isOpen_lt continuous_const YM.Mink.clock_cont).inter
      (isOpen_lt YM.Mink.clock_cont continuous_const)).preimage k.act.continuous
  obtain ⟨I, hI, hU⟩ := TopologicalSpace.isOpen_iUnion_countable s hs
  have hA : A ⊆ ⋃ k ∈ I, s k := by
    rw [hU]; intro p hp
    obtain ⟨k, hk⟩ := reach hm p hp
    exact mem_iUnion.mpr ⟨k, hk⟩
  have hnull (ψ : H.carrier) : T.energyMomentum.diagonal ψ A = 0 := by
    refine measure_mono_null hA ((measure_biUnion_null_iff hI).mpr fun k _ => ?_)
    have h1 := band_null T h (T.poincare.onStates (lorentzSym T k.dual) ψ)
    rwa [diagonal_sym T hT, YM.Mink.Lorentz.dual_involution,
      Measure.map_apply k.act.continuous.measurable (band_m m)] at h1
  have hAm : MeasurableSet A := massSet_m m
  set P := T.energyMomentum.projection A
  ext1 ψ
  have hd := T.energyMomentum.diagonalIdentity hAm ψ
  rw [measureReal_def, hnull, ENNReal.toReal_zero, Complex.ofReal_zero] at hd
  have hPP : P.comp P = P := by rw [T.energyMomentum.intersection hAm hAm, inter_self]
  have hself : ⟪P ψ, P ψ⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, T.energyMomentum.selfAdjoint hAm,
      ← ContinuousLinearMap.comp_apply, hPP, ← hd]
  exact inner_self_eq_zero.mp hself

end Spectral

/-! ## The lattice hypothesis -/

namespace Split
variable {n₁ n₂ : ℕ}

/-- The first cluster of a configuration of `n₁ + n₂` points. -/
def left (x : Points (n₁ + n₂)) : Points n₁ :=
  WithLp.toLp 2 fun i => x.ofLp (Fin.castAdd n₂ i)

/-- The second cluster. -/
def right (x : Points (n₁ + n₂)) : Points n₂ :=
  WithLp.toLp 2 fun i => x.ofLp (Fin.natAdd n₁ i)

end Split

/-- Tests whose points stay at least `δ` apart and whose times all lie in `I`. -/
def Placed {n : ℕ} (δ : ℝ) (I : Set ℝ) (t : WilsonFamily.SeparatedTest n) : Prop :=
  ∀ x ∈ tsupport t, (∀ i, time (x.ofLp i) ∈ I) ∧
    ∀ i j, i ≠ j → δ ≤ ‖x.ofLp i - x.ofLp j‖

variable {g : GaugeGroup}

/-- **Hypothesis H.** For every pair of insertion clusters and minimum
in-cluster separation `δ` there is `K` such that, at all sufficiently fine
meshes and every suitable volume, the smeared connected moment of two
clusters separated in time by `R` (physical units) is at most
`K e^{-mR} ‖t₁‖₁ ‖t₂‖₁`. The `L¹` form lets mollifiers pass it to pointwise
correlations. Known at fixed spacing for strong coupling (lgt fork); the
uniformity as the mesh goes to zero is the open problem. -/
def ClusterHypothesis (C : WilsonFamily g) (m : ℝ) : Prop :=
  ∀ (n₁ n₂ : ℕ) (v₁ : Fin n₁ → C.Token) (v₂ : Fin n₂ → C.Token) (δ : ℝ), 0 < δ →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N in atTop, ∀ (p : ℕ) (s R : ℝ), 0 ≤ R →
      ∀ (t₁ : WilsonFamily.SeparatedTest n₁) (t₂ : WilsonFamily.SeparatedTest n₂)
        (u : WilsonFamily.SeparatedTest (n₁ + n₂)),
        Placed δ (Iic s) t₁ → Placed δ (Ici (s + R)) t₂ →
        (∀ x, u x = t₁ (Split.left x) * t₂ (Split.right x)) →
        C.suitable p t₁ → C.suitable p t₂ → C.suitable p u →
        ‖C.smear N p (Fin.append v₁ v₂) u - C.smear N p v₁ t₁ * C.smear N p v₂ t₂‖ ≤
          K * Real.exp (-m * R) * (∫ x, ‖t₁ x‖) * (∫ x, ‖t₂ x‖)

/-! ## Part 2: passage to the continuum -/

/-- The bound survives the ordered mesh and volume limits, for any continuum
correlations `G` that the Wilson family converges to (in the theory: `correlation none`). -/
theorem continuum_cluster {C : WilsonFamily g} {m : ℝ} (hH : ClusterHypothesis C m)
    {order : ℕ → ℕ} (G : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ)
    (hW : C.Converges order G)
    (n₁ n₂ : ℕ) (v₁ : Fin n₁ → C.Token) (v₂ : Fin n₂ → C.Token) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s R : ℝ), 0 ≤ R →
      ∀ (t₁ : WilsonFamily.SeparatedTest n₁) (t₂ : WilsonFamily.SeparatedTest n₂)
        (u : WilsonFamily.SeparatedTest (n₁ + n₂)),
        Placed δ (Iic s) t₁ → Placed δ (Ici (s + R)) t₂ →
        (∀ x, u x = t₁ (Split.left x) * t₂ (Split.right x)) →
        ‖(∫ x, u x * G (Fin.append v₁ v₂) x) -
          (∫ x, t₁ x * G v₁ x) * (∫ x, t₂ x * G v₂ x)‖ ≤
          K * Real.exp (-m * R) * (∫ x, ‖t₁ x‖) * (∫ x, ‖t₂ x‖) := by
  obtain ⟨K, hK0, hK⟩ := hH n₁ n₂ v₁ v₂ δ hδ
  refine ⟨K, hK0, fun s R hR t₁ t₂ u h₁ h₂ hu => ?_⟩
  obtain ⟨su, ru, hru, hlu⟩ := hW _ (Fin.append v₁ v₂) u
  obtain ⟨s1, r1, hr1, hl1⟩ := hW _ v₁ t₁
  obtain ⟨s2, r2, hr2, hl2⟩ := hW _ v₂ t₂
  have hrow : ∀ p, C.suitable p t₁ → C.suitable p t₂ → C.suitable p u →
      ‖ru p - r1 p * r2 p‖ ≤ K * Real.exp (-m * R) * (∫ x, ‖t₁ x‖) * (∫ x, ‖t₂ x‖) := by
    intro p a b c
    refine le_of_tendsto ((hru p c).sub ((hr1 p a).mul (hr2 p b))).norm ?_
    filter_upwards [hK] with N hN
    exact hN p s R hR t₁ t₂ u h₁ h₂ hu a b c
  refine le_of_tendsto (hlu.sub (hl1.mul hl2)).norm ?_
  filter_upwards [su, s1, s2] with k c a b
  exact hrow _ a b c

/-- Coordinates of a point in a ball stay close to the centre's. -/
lemma coord_close {n : ℕ} {c z : Points n} {ρ : ℝ} (hz : z ∈ Metric.closedBall c ρ) (i : Fin n) :
    ‖z i - c i‖ ≤ ρ ∧ |z i timeAxis - c i timeAxis| ≤ ρ := by
  have h1 : ‖z i - c i‖ ≤ ρ := by
    have h' : ‖z i - c i‖ ≤ ‖z - c‖ := by simpa using PiLp.norm_apply_le (z - c) i
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact h'.trans hz
  refine ⟨h1, ?_⟩
  have h' : |z i timeAxis - c i timeAxis| ≤ ‖z i - c i‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z i - c i) timeAxis
  exact h'.trans h1

lemma sep_close {n : ℕ} {c z : Points n} {ρ d : ℝ} (hz : z ∈ Metric.closedBall c ρ)
    (hd : ∀ i j, i ≠ j → d ≤ ‖c i - c j‖) {i j : Fin n} (hij : i ≠ j) :
    d - 2 * ρ ≤ ‖z i - z j‖ := by
  have hi := (coord_close hz i).1
  have hj := (coord_close hz j).1
  have he : c i - c j = (c i - z i) + (z i - z j) + (z j - c j) := by abel
  have h3 : ‖c i - c j‖ ≤ ‖c i - z i‖ + ‖z i - z j‖ + ‖z j - c j‖ := by
    rw [he]; exact norm_add₃_le
  rw [norm_sub_rev (c i) (z i)] at h3
  linarith [hd i j hij]

lemma placed_of_ball {n : ℕ} (c : Points n) {ρ d δ : ℝ} (t : WilsonFamily.SeparatedTest n)
    (ht : tsupport t ⊆ Metric.closedBall c ρ) (hd : ∀ i j, i ≠ j → d ≤ ‖c i - c j‖)
    (hδ : δ + 2 * ρ ≤ d) (I : Set ℝ) (hI : ∀ i (τ : ℝ), |τ - c i timeAxis| ≤ ρ → τ ∈ I) :
    Placed δ I t := fun z hz =>
  ⟨fun i => hI i _ (coord_close (ht hz) i).2,
    fun i j hij => by linarith [sep_close (ht hz) hd hij]⟩

/-! ## Part 3: decay gives a gap (abstract) -/

/-- A self-adjoint contraction semigroup on a Hilbert space. -/
structure ContractionSemigroup (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] where
  op : ℝ≥0 → E →L[ℂ] E
  zero : op 0 = ContinuousLinearMap.id ℂ E
  add (s t : ℝ≥0) : op (s + t) = (op s).comp (op t)
  symm (t : ℝ≥0) (x y : E) : ⟪op t x, y⟫_ℂ = ⟪x, op t y⟫_ℂ
  contract (t : ℝ≥0) (x : E) : ‖op t x‖ ≤ ‖x‖

namespace ContractionSemigroup
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (S : ContractionSemigroup E)

lemma op_add_apply (s t : ℝ≥0) (y : E) : S.op (s + t) y = S.op s (S.op t y) := by
  rw [S.add]; rfl

lemma op_zero_apply (y : E) : S.op 0 y = y := by
  rw [S.zero]; rfl

/-- Cauchy–Schwarz along the semigroup: `‖E_{τ+u} x‖² ≤ ‖E_u x‖ ‖E_{2τ+u} x‖`. -/
lemma sq_le (x : E) (τ u : ℝ≥0) :
    ‖S.op (τ + u) x‖ ^ 2 ≤ ‖S.op u x‖ * ‖S.op (τ + (τ + u)) x‖ := by
  have h1 : ⟪S.op u x, S.op (τ + (τ + u)) x⟫_ℂ = ⟪S.op (τ + u) x, S.op (τ + u) x⟫_ℂ := by
    rw [S.op_add_apply τ (τ + u), ← S.symm, ← S.op_add_apply]
  have h2 : ‖S.op (τ + u) x‖ ^ 2 = ‖⟪S.op u x, S.op (τ + (τ + u)) x⟫_ℂ‖ := by
    rw [h1, inner_self_eq_norm_sq_to_K]; simp
  rw [h2]; exact norm_inner_le_norm _ _

end ContractionSemigroup

/-- `t ↦ log ‖E t x‖` is convex, so an eventual bound `C e^{-mt}` (any `C`)
becomes `‖E t x‖ ≤ e^{-mt} ‖x‖` for every `t`. -/
theorem semigroup_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (S : ContractionSemigroup E) {m C : ℝ} (x : E)
    (h : ∀ᶠ t : ℝ≥0 in atTop, ‖S.op t x‖ ≤ C * Real.exp (-m * t)) (t : ℝ≥0) :
    ‖S.op t x‖ ≤ Real.exp (-m * t) * ‖x‖ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [S.op_zero_apply]
  have hτ : 0 < t := pos_iff_ne_zero.mpr ht
  set a : ℕ → ℝ := fun k => ‖S.op ((k : ℝ≥0) * t) x‖ with ha
  have a0 : a 0 = ‖x‖ := by simp [a, S.op_zero_apply]
  have a1 : a 1 = ‖S.op t x‖ := by simp [a]
  have nn : ∀ k, 0 ≤ a k := fun k => norm_nonneg _
  have succ : ∀ k, S.op (((k + 1 : ℕ) : ℝ≥0) * t) x = S.op t (S.op ((k : ℝ≥0) * t) x) := by
    intro k
    rw [← S.op_add_apply]; congr 1; push_cast; ring_nf
  have anti : ∀ k, a (k + 1) ≤ a k := by
    intro k; simp only [a]; rw [succ]; exact S.contract _ _
  have sq : ∀ k, a (k + 1) ^ 2 ≤ a k * a (k + 2) := by
    intro k
    have e1 : ((k + 1 : ℕ) : ℝ≥0) * t = t + (k : ℝ≥0) * t := by push_cast; ring_nf
    have e2 : ((k + 2 : ℕ) : ℝ≥0) * t = t + (t + (k : ℝ≥0) * t) := by push_cast; ring_nf
    simp only [a]; rw [e1, e2]; exact S.sq_le x t _
  -- ratios increase
  have P : ∀ k, a 1 * a k ≤ a 0 * a (k + 1) := by
    intro k
    induction k with
    | zero => rw [mul_comm]
    | succ k ih =>
      rcases (nn k).eq_or_lt with hk | hk
      · have : a (k + 1) = 0 := le_antisymm (hk ▸ anti k) (nn _)
        rw [this, mul_zero]; exact mul_nonneg (nn 0) (nn _)
      · have key : a k * (a 1 * a (k + 1)) ≤ a k * (a 0 * a (k + 1 + 1)) := by
          have := sq k
          nlinarith [nn 0, nn 1, nn (k + 1), nn (k + 2), ih]
        exact le_of_mul_le_mul_left key hk
  have Q : ∀ k : ℕ, a 1 ^ k * a 0 ≤ a 0 ^ k * a k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a 1 ^ (k + 1) * a 0 = a 1 * (a 1 ^ k * a 0) := by ring
        _ ≤ a 1 * (a 0 ^ k * a k) := mul_le_mul_of_nonneg_left ih (nn 1)
        _ = a 0 ^ k * (a 1 * a k) := by ring
        _ ≤ a 0 ^ k * (a 0 * a (k + 1)) :=
            mul_le_mul_of_nonneg_left (P k) (pow_nonneg (nn 0) _)
        _ = a 0 ^ (k + 1) * a (k + 1) := by ring
  rw [← a0, ← a1]
  by_contra hlt
  push Not at hlt
  set q := Real.exp (-m * t) with hq
  have qpos : 0 < q := Real.exp_pos _
  have a0pos : 0 < a 0 := by
    rcases (nn 0).eq_or_lt with h0 | h0
    · have : a 1 ≤ 0 := h0 ▸ (anti 0)
      rw [← h0, mul_zero] at hlt; linarith
    · exact h0
  set ρ := a 1 / a 0 with hρ
  have hρq : 1 < ρ / q := by
    rw [one_lt_div qpos, hρ, lt_div_iff₀ a0pos]; linarith
  have low : ∀ k, a 0 * ρ ^ k ≤ a k := by
    intro k
    have := Q k
    rw [hρ, div_pow, mul_div_assoc', div_le_iff₀ (pow_pos a0pos k)]
    linarith [this]
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp h
  have hgrow : Tendsto (fun k : ℕ => (k : ℝ≥0) * t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hτ
  have ev1 := hgrow.eventually_ge_atTop T
  have ev2 := (tendsto_pow_atTop_atTop_of_one_lt hρq).eventually_gt_atTop (C / a 0)
  obtain ⟨k, hk1, hk2⟩ := (ev1.and ev2).exists
  have up : a k ≤ C * q ^ k := by
    have := hT _ hk1
    have e : Real.exp (-m * (((k : ℝ≥0) * t : ℝ≥0) : ℝ)) = q ^ k := by
      rw [hq, ← Real.exp_nat_mul]; congr 1; push_cast; ring_nf
    rw [e] at this; exact this
  have : (ρ / q) ^ k ≤ C / a 0 := by
    rw [div_pow, div_le_div_iff₀ (pow_pos qpos k) a0pos]
    linarith [low k, up]
  linarith

/-! ## Part 4: the constructed theory -/

section Constructed
open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Nonperturbative YM.Boundary YM.EveryPhase
  YM.EveryPhase.GapTransfer

/-- OpenAI-YM's Euclidean time semigroup as a `ContractionSemigroup`. -/
def chamberSemigroup {H : YM.Hilbert} {a : YM.Axis} (T : YM.OS.Semigroup H a) :
    ContractionSemigroup H where
  op := T.E
  zero := T.eZero
  add s t := T.time s t
  symm t x y := T.swing t x y
  contract t x := ((T.E t).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (T.shrinks t))

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **Spectral transfer for the constructed theory.** If the selected-phase Euclidean
chamber `F.α.leaps` decays at rate `m` on the complement of its ground space, the public
Wightman theory of `hierarchy F Q` has no energy in `0 < E < m`. -/
theorem energyGap_of_chamber_gap {m : ℝ}
    (hgap : ∀ (y : F.α.leaps.H) (t : ℝ≥0),
      ‖F.α.leaps.flow.E t (y - F.α.leaps.flow.orth y)‖ ≤
        Real.exp (-m * t) * ‖y - F.α.leaps.flow.orth y‖) :
    (hierarchy F Q).theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 := by
  obtain ⟨L⟩ := almanac F
  have hL : ∀ x, (L.actors F.α.atPoint).momentum.region (gapBand m) x = 0 :=
    wightman_no_band (L.links F.α.atPoint) (L.cores F.α.atPoint) (L.baseC ▸ hgap)
  rw [L.baseR] at hL
  ext1 x; exact hL x

/-! ### From word pairs to the whole chamber -/

section Pairs
variable {a : YM.Axis} {H : YM.Hilbert}

/-- Connected Euclidean two-point function `⟨x, E_t y⟩ − ⟨x, P y⟩`, `P` the ground projection. -/
def connected (T : YM.OS.Semigroup H a) (x y : H) (t : ℝ≥0) : ℂ :=
  ⟪x, T.E t y⟫_ℂ - ⟪x, T.orth y⟫_ℂ

/-- Eventual exponential decay of the connected function, with its own constant. -/
def Decays (T : YM.OS.Semigroup H a) (m : ℝ) (x y : H) : Prop :=
  ∃ K : ℝ, ∀ᶠ t : ℝ≥0 in atTop, ‖connected T x y t‖ ≤ K * Real.exp (-m * t)

variable {T : YM.OS.Semigroup H a} {m : ℝ}

lemma decays_zero_right (x : H) : Decays T m x 0 :=
  ⟨0, Eventually.of_forall fun t => by simp [connected]⟩

lemma decays_zero_left (y : H) : Decays T m 0 y :=
  ⟨0, Eventually.of_forall fun t => by simp [connected]⟩

lemma Decays.add_right {x y z : H} (h1 : Decays T m x y) (h2 : Decays T m x z) :
    Decays T m x (y + z) := by
  obtain ⟨K1, h1⟩ := h1; obtain ⟨K2, h2⟩ := h2
  refine ⟨K1 + K2, (h1.and h2).mono fun t ht => ?_⟩
  have e : connected T x (y + z) t = connected T x y t + connected T x z t := by
    simp only [connected, map_add, inner_add_right]; ring
  rw [e, add_mul]; exact (norm_add_le _ _).trans (add_le_add ht.1 ht.2)

lemma Decays.add_left {x x' y : H} (h1 : Decays T m x y) (h2 : Decays T m x' y) :
    Decays T m (x + x') y := by
  obtain ⟨K1, h1⟩ := h1; obtain ⟨K2, h2⟩ := h2
  refine ⟨K1 + K2, (h1.and h2).mono fun t ht => ?_⟩
  have e : connected T (x + x') y t = connected T x y t + connected T x' y t := by
    simp only [connected, inner_add_left]; ring
  rw [e, add_mul]; exact (norm_add_le _ _).trans (add_le_add ht.1 ht.2)

lemma Decays.smul_right {x y : H} (h : Decays T m x y) (c : ℂ) : Decays T m x (c • y) := by
  obtain ⟨K, h⟩ := h
  refine ⟨‖c‖ * K, h.mono fun t ht => ?_⟩
  have e : connected T x (c • y) t = c * connected T x y t := by
    simp only [connected, map_smul, inner_smul_right]; ring
  rw [e, norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left ht (norm_nonneg c)

lemma Decays.smul_left {x y : H} (h : Decays T m x y) (c : ℂ) : Decays T m (c • x) y := by
  obtain ⟨K, h⟩ := h
  refine ⟨‖c‖ * K, h.mono fun t ht => ?_⟩
  have e : connected T (c • x) y t = (starRingEnd ℂ) c * connected T x y t := by
    simp only [connected, inner_smul_left]; ring
  rw [e, norm_mul, Complex.norm_conj, mul_assoc]; exact mul_le_mul_of_nonneg_left ht (norm_nonneg c)

/-- Decay on a generating set passes to its span (sesquilinearity). -/
lemma decays_span {s : Set H} (h : ∀ x ∈ s, ∀ y ∈ s, Decays T m x y) {x y : H}
    (hx : x ∈ Submodule.span ℂ s) (hy : y ∈ Submodule.span ℂ s) : Decays T m x y := by
  have hr : ∀ x ∈ s, ∀ y ∈ Submodule.span ℂ s, Decays T m x y := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => exact decays_zero_right x
    | add y z _ _ hy hz => exact hy.add_right hz
    | smul c y _ hy => exact hy.smul_right c
  induction hx using Submodule.span_induction with
  | mem x hx => exact hr x hx y hy
  | zero => exact decays_zero_left y
  | add x x' _ _ hx hx' => exact hx.add_left hx'
  | smul c x _ hx => exact hx.smul_left c

/-- `⟨z, E_s z⟩` for `z = y − P y` is the connected function of `y` with itself. -/
lemma inner_orth_eq (y : H) (s : ℝ≥0) :
    ⟪y - T.orth y, T.E s (y - T.orth y)⟫_ℂ = connected T y y s := by
  have hg : T.orth y ∈ T.ground := T.ground.starProjection_apply_mem y
  have hw : y - T.orth y ∈ T.groundᗮ := T.ground.sub_starProjection_mem_orthogonal y
  have e1 : ⟪y - T.orth y, T.orth y⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal hg hw
  have e2 : ⟪T.orth y, y - T.orth y⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hg hw
  have hE : T.E s (y - T.orth y) = T.E s y - T.orth y := by
    rw [map_sub, (T.fixed _).1 hg s]
  have e3 : ⟪T.orth y, T.E s y⟫_ℂ = ⟪T.orth y, y⟫_ℂ := by
    rw [← T.swing, (T.fixed _).1 hg s]
  unfold connected
  rw [hE]
  simp only [inner_sub_left, inner_sub_right] at e1 e2 ⊢
  rw [e3]
  linear_combination -e2

/-- Decay of `y` against itself gives decay of `E_t (y − P y)` at the same rate. -/
lemma chamber_of_decays {y : H} (h : Decays T m y y) :
    ∃ K : ℝ, ∀ᶠ t : ℝ≥0 in atTop, ‖T.E t (y - T.orth y)‖ ≤ K * Real.exp (-m * t) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨Real.sqrt (max K 0), ((tendsto_atTop_mono (fun t : ℝ≥0 => (le_add_self : t ≤ t + t)) tendsto_id).eventually hK).mono fun t ht => ?_⟩
  have hsq : ‖T.E t (y - T.orth y)‖ ^ 2 = ‖connected T y y (t + t)‖ := by
    rw [← inner_orth_eq, T.time, ContinuousLinearMap.comp_apply, ← T.swing,
      inner_self_eq_norm_sq_to_K]
    simp
  have hexp : Real.exp (-m * ((t + t : ℝ≥0) : ℝ)) = Real.exp (-m * t) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; push_cast; ring
  have ht' : ‖connected T y y (t + t)‖ ≤ max K 0 * Real.exp (-m * t) ^ 2 := by
    refine ht.trans ?_
    rw [hexp]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [mul_pow, Real.sq_sqrt (le_max_right _ _), hsq]; exact ht'

/-- Eventual decay on a dense submodule gives the constant-one bound everywhere. -/
theorem uniform_of_dense (D : Submodule ℂ H) (hD : Dense (D : Set H))
    (h : ∀ y ∈ D, ∃ K : ℝ, ∀ᶠ t : ℝ≥0 in atTop,
      ‖T.E t (y - T.orth y)‖ ≤ K * Real.exp (-m * t)) (y : H) (t : ℝ≥0) :
    ‖T.E t (y - T.orth y)‖ ≤ Real.exp (-m * t) * ‖y - T.orth y‖ := by
  have hc : IsClosed {y : H | ‖T.E t (y - T.orth y)‖ ≤ Real.exp (-m * t) * ‖y - T.orth y‖} :=
    isClosed_le ((T.E t).continuous.comp (continuous_id.sub (T.orth).continuous)).norm
      (continuous_const.mul (continuous_id.sub (T.orth).continuous).norm)
  have hs : closure (D : Set H) ⊆ _ := hc.closure_subset_iff.mpr fun y hy => by
    obtain ⟨K, hK⟩ := h y hy
    exact semigroup_gap (chamberSemigroup T) _ hK t
  exact hs (by rw [hD.closure_eq]; exact mem_univ y)

end Pairs

variable {G' : YM.Gauge} {L' : YM.Register G'} {S' : YM.Table L'} {a : YM.Axis}

/-- **The remaining analytic input**, on words: the connected two-point function of any
two positive-time words decays at rate `m` (each pair with its own constant). -/
def PairDecay (V : YM.OS.Chamber S' a) (m : ℝ) : Prop :=
  ∀ w₁ w₂ : YM.OS.Future L' a, Decays V.flow m (V.GNS.plant w₁) (V.GNS.plant w₂)

theorem uniform_of_pairDecay (V : YM.OS.Chamber S' a) {m : ℝ} (h : PairDecay V m)
    (y : V.GNS.H) (t : ℝ≥0) :
    ‖V.flow.E t (y - V.flow.orth y)‖ ≤ Real.exp (-m * t) * ‖y - V.flow.orth y‖ :=
  uniform_of_dense _ V.GNS.dense (fun y hy => chamber_of_decays
    (decays_span (by rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩; exact h w₁ w₂) hy hy)) y t

/-- **Word clustering** of a table in Euclidean time along `a`: the connected
two-point function of positive-time words, with the vacuum term written through the
empty word, decays at rate `m`. -/
def WordCluster (S₀ : YM.Table L') (a : YM.Axis) (m : ℝ) : Prop :=
  ∀ w₁ w₂ : YM.OS.Future L' a, ∃ K : ℝ, ∀ᶠ t : ℝ≥0 in atTop,
    ‖S₀.gram a w₁.val (YM.OS.travel w₂ t).val -
      S₀.gram a w₁.val (YM.OS.air a).val * S₀.gram a (YM.OS.air a).val w₂.val /
        S₀.gram a (YM.OS.air a).val (YM.OS.air a).val‖ ≤ K * Real.exp (-m * t)

/-- With a unique vacuum, the ground projection is `Ω⟨Ω, ·⟩/⟨Ω, Ω⟩`. -/
lemma inner_orth_unique (V : YM.OS.Chamber S' a) (hV : V.UniqueHeat) (x y : V.GNS.H) :
    ⟪x, V.flow.orth y⟫_ℂ = ⟪x, V.omega⟫_ℂ * ⟪V.omega, y⟫_ℂ / ⟪V.omega, V.omega⟫_ℂ := by
  obtain ⟨z, hz⟩ := hV ⟨V.flow.orth y, V.flow.ground.starProjection_apply_mem y⟩
  have hz' : V.flow.orth y = z • V.omega := (congr_arg Subtype.val hz).symm
  have hw : y - V.flow.orth y ∈ V.flow.groundᗮ := V.flow.ground.sub_starProjection_mem_orthogonal y
  have h0 : ⟪V.omega, y - V.flow.orth y⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal V.omega0.property hw
  rw [inner_sub_right, hz', inner_smul_right, sub_eq_zero] at h0
  rw [hz', inner_smul_right, h0]
  by_cases hn : ⟪V.omega, V.omega⟫_ℂ = 0
  · have : V.omega = 0 := inner_self_eq_zero.mp hn
    simp [this]
  · field_simp

/-- The connected function of two word vectors, in terms of the table. -/
lemma connected_words (V : YM.OS.Chamber S' a) (hV : V.UniqueHeat) (w₁ w₂ : YM.OS.Future L' a)
    (t : ℝ≥0) : connected V.flow (V.GNS.plant w₁) (V.GNS.plant w₂) t =
      S'.gram a w₁.val (YM.OS.travel w₂ t).val -
        S'.gram a w₁.val (YM.OS.air a).val * S'.gram a (YM.OS.air a).val w₂.val /
          S'.gram a (YM.OS.air a).val (YM.OS.air a).val := by
  unfold connected
  rw [inner_orth_unique V hV, ← V.atBirth, V.GNS.measure]
  simp only [YM.OS.Chamber.omega, V.GNS.measure]

theorem pairDecay_of_wordCluster (V : YM.OS.Chamber S' a) (hV : V.UniqueHeat) {m : ℝ}
    (h : WordCluster S' a m) : PairDecay V m := by
  intro w₁ w₂
  obtain ⟨K, hK⟩ := h w₁ w₂
  exact ⟨K, hK.mono fun t ht => by rwa [connected_words V hV]⟩

/-! ### From the selected table to the public correlations -/

/-- The public correlation of phase `s`, evaluated at the points and (class) tags of a word. -/
def pub (s : Option F.α.space.X) (u : C.book.Word) : ℂ :=
  (hierarchy F Q).correlation s (S.classTokens ∘ YM.Word.tokens u) (YM.Word.positions u)

/-- Every phase's word expectation is a public correlation. -/
lemma expect_eq_pub (i : F.α.space.X) {u : C.book.Word} (hu : YM.Word.distinct u) :
    (F.α.ensemble i).expect u = pub F Q (some i) u :=
  (S.at_project (F.α.ensemble i) (F.phase.phase.states i).laws.toSymmetric
    (spectate_respects F (some i)) hu (YM.Word.tokens u)).symm

/-- The base table's word expectation is the phase-averaged public correlation. -/
lemma expect_eq_pub_none {u : C.book.Word} (hu : YM.Word.distinct u) :
    S.expect u = pub F Q none u :=
  (S.at_project S F.room.kernel.laws.toSymmetric (fun _ => le_rfl) hu (YM.Word.tokens u)).symm

/-- **Phase decomposition, public form.** The phase average of the selected-phase
correlations is the phase-averaged correlation. -/
theorem average_pub {u : C.book.Word} (hu : YM.Word.distinct u) :
    (∫ i, pub F Q (some i) u ∂F.α.space.μ) = pub F Q none u := by
  obtain ⟨L, hL⟩ := all_characters F
  rw [← expect_eq_pub_none F Q hu, ← hL.at_words u hu]
  exact integral_congr_ae (Eventually.of_forall fun i => (expect_eq_pub F Q i hu).symm)

/-- **Selected-phase clustering, public form.** For a past word `u₁` and a future word `u₂`,
the selected-phase public correlation of `u₁` together with `u₂` pushed up by `t`
factorizes up to `O(e^{-mt})`. -/
def SelectedCluster (m : ℝ) : Prop :=
  ∀ u₁ u₂ : C.book.Word, YM.Word.distinct u₁ → (∀ q ∈ u₁, q.1 timeAxis < 0) →
    YM.Word.Positive u₂ timeAxis → ∃ K : ℝ, ∀ᶠ t : ℝ≥0 in atTop,
      ‖pub F Q (some F.α.atPoint) (u₁ ++ YM.Word.carry u₂ ((t:ℝ) • YM.basis timeAxis)) -
        pub F Q (some F.α.atPoint) u₁ * pub F Q (some F.α.atPoint) u₂‖ ≤ K * Real.exp (-m * t)

theorem wordCluster_of_selected {m : ℝ} (h : SelectedCluster F Q m) :
    WordCluster (F.α.ensemble F.α.atPoint) timeAxis m := by
  intro w₁ w₂
  have hr := YM.Word.reflects timeAxis w₁.property.1
  obtain ⟨K, hK⟩ := h _ w₂.val hr (fun q hq => YM.Word.strictly w₁.property hq) w₂.property
  refine ⟨K, hK.mono fun t ht => ?_⟩
  have hB := (F.phase.phase.states F.α.atPoint).laws
  have h1 : (F.α.ensemble F.α.atPoint).gram timeAxis w₁.val (YM.OS.travel w₂ t).val =
      pub F Q (some F.α.atPoint) (YM.Word.reflect w₁.val timeAxis ++
        YM.Word.carry w₂.val ((t:ℝ) • YM.basis timeAxis)) :=
    expect_eq_pub F Q _ (YM.Word.twoSides w₁.property (YM.OS.travel w₂ t).property)
  have h2 : (F.α.ensemble F.α.atPoint).gram timeAxis w₁.val (YM.OS.air timeAxis).val =
      pub F Q (some F.α.atPoint) (YM.Word.reflect w₁.val timeAxis) := by
    rw [← expect_eq_pub F Q _ hr]
    change YM.Table.expect _ (_ ++ []) = _
    rw [List.append_nil]
  have h3 : (F.α.ensemble F.α.atPoint).gram timeAxis (YM.OS.air timeAxis).val w₂.val =
      pub F Q (some F.α.atPoint) w₂.val := by
    rw [← expect_eq_pub F Q _ w₂.property.1]
    change YM.Table.expect _ (YM.Word.reflect [] timeAxis ++ _) = _
    simp [YM.Word.reflect, YM.Word.act, YM.Word.conjugate]
  have h4 : (F.α.ensemble F.α.atPoint).gram timeAxis (YM.OS.air timeAxis).val
      (YM.OS.air timeAxis).val = 1 := hB.trivial _ _
  rw [h1, h2, h3, h4, div_one]
  exact ht

/-- Clustering of the phase-averaged public correlations, `correlation none`, in the same form. -/
def AverageCluster (m : ℝ) : Prop :=
  ∀ u₁ u₂ : C.book.Word, YM.Word.distinct u₁ → (∀ q ∈ u₁, q.1 timeAxis < 0) →
    YM.Word.Positive u₂ timeAxis → ∃ K : ℝ, ∀ᶠ t : ℝ≥0 in atTop,
      ‖pub F Q none (u₁ ++ YM.Word.carry u₂ ((t:ℝ) • YM.basis timeAxis)) -
        pub F Q none u₁ * pub F Q none u₂‖ ≤ K * Real.exp (-m * t)

/-- **Single phase** (proved below as `singlePhase_of_average`). Almost every phase of the decomposition has the same
public correlations as the selected one: no phase coexistence. Expected at strong coupling
(Dobrushin uniqueness); to be proved later. -/
def SinglePhase : Prop :=
  ∀ u : C.book.Word, YM.Word.distinct u →
    ∀ᵐ i ∂F.α.space.μ, pub F Q (some i) u = pub F Q (some F.α.atPoint) u

/-- Under a single phase the selected correlations are the phase average. -/
lemma selected_eq_none (hP : SinglePhase F Q) {u : C.book.Word} (hu : YM.Word.distinct u) :
    pub F Q (some F.α.atPoint) u = pub F Q none u := by
  haveI := F.phase.phase.decomposition.normalized
  rw [← average_pub F Q hu, integral_congr_ae (hP u hu), integral_const, probReal_univ, one_smul]

lemma join_distinct {u₁ v : C.book.Word} (h₁ : YM.Word.distinct u₁)
    (hn : ∀ q ∈ u₁, q.1 timeAxis < 0) (hv : YM.Word.Positive v timeAxis) :
    YM.Word.distinct (u₁ ++ v) := by
  rw [YM.Word.locations, List.map_append, List.nodup_append]
  refine ⟨YM.Word.locations.mp h₁, YM.Word.locations.mp hv.1, ?_⟩
  intro x
  simp only [List.mem_map]
  rintro ⟨p, hp, rfl⟩ y ⟨q, hq, rfl⟩ he
  exact (hn p hp).not_ge (he.symm ▸ (hv.2 q hq).le)

theorem selected_of_average {m : ℝ} (hP : SinglePhase F Q) (h : AverageCluster F Q m) :
    SelectedCluster F Q m := by
  intro u₁ u₂ h₁ hn h₂
  obtain ⟨K, hK⟩ := h u₁ u₂ h₁ hn h₂
  refine ⟨K, hK.mono fun t ht => ?_⟩
  have hc : YM.Word.Positive (YM.Word.carry u₂ ((t:ℝ) • YM.basis timeAxis)) timeAxis :=
    (YM.OS.travel (⟨u₂, h₂⟩ : YM.OS.Future C.book timeAxis) t).property
  rw [selected_eq_none F Q hP (join_distinct h₁ hn hc), selected_eq_none F Q hP h₁,
    selected_eq_none F Q hP h₂.1]
  exact ht

/-! ### Single phase from averaged clustering

Every phase has a unique vacuum, so its Euclidean correlations cluster (no rate needed,
`Semigroup.emerges`). If the phase average clusters too, then for a future word `w` the
phase average of `|⟨w⟩ᵢ|²` is `|⟨w⟩|²`: the variance over phases vanishes. Phase
correlations are continuous in the phase and the phase measure has full support, so every
phase, the selected one included, has the same correlations. -/

/-- Each phase's word expectation is continuous in the phase. -/
lemma continuous_expect {u : C.book.Word} (hu : YM.Word.distinct u) :
    Continuous fun i => (F.α.ensemble i).expect u := by
  obtain ⟨s, d, hd⟩ := YM.OS.Spread.Resolution.place_exists hu
  exact (F.phase.phase.decomposition.weak _).congr fun i =>
    (F.phase.phase.chosen i u hu s d hd).symm

lemma gram_air_left (T : YM.Table C.book) (w : YM.OS.Future C.book timeAxis) :
    T.gram timeAxis (YM.OS.air timeAxis).val w.val = T.expect w.val := by
  change YM.Table.expect _ (YM.Word.reflect [] timeAxis ++ _) = _
  simp [YM.Word.reflect, YM.Word.act, YM.Word.conjugate]

lemma expect_reflect (T : YM.Table C.book) (w : YM.OS.Future C.book timeAxis) :
    T.expect (YM.Word.reflect w.val timeAxis) = T.gram timeAxis w.val (YM.OS.air timeAxis).val := by
  change _ = YM.Table.expect _ (_ ++ [])
  rw [List.append_nil]

/-- In each phase, `⟨w, E_t w⟩ → |⟨w⟩ᵢ|²`, with `|⟨w, E_t w⟩| ≤ |⟨w, w⟩|`, and the
reflected word has the conjugate expectation. -/
lemma phase_mixing (L : Almanac F) (i : F.α.space.X) (w : YM.OS.Future C.book timeAxis) :
    Tendsto (fun t : ℝ≥0 => (F.α.ensemble i).gram timeAxis w.val (YM.OS.travel w t).val) atTop
      (nhds ((starRingEnd ℂ) ((F.α.ensemble i).expect w.val) * (F.α.ensemble i).expect w.val)) ∧
    (∀ t : ℝ≥0, ‖(F.α.ensemble i).gram timeAxis w.val (YM.OS.travel w t).val‖ ≤
      ‖(F.α.ensemble i).gram timeAxis w.val w.val‖) ∧
    (F.α.ensemble i).expect (YM.Word.reflect w.val timeAxis) =
      (starRingEnd ℂ) ((F.α.ensemble i).expect w.val) := by
  set V := L.chambers i
  have hV := every L i
  set p := V.GNS.plant w
  have hg : ∀ t : ℝ≥0, (F.α.ensemble i).gram timeAxis w.val (YM.OS.travel w t).val =
      ⟪p, V.flow.E t p⟫_ℂ := fun t => by
    rw [← V.atBirth]; exact (V.GNS.measure _ _).symm
  have h1 : (F.α.ensemble i).gram timeAxis (YM.OS.air timeAxis).val
      (YM.OS.air timeAxis).val = 1 := (F.phase.phase.states i).laws.trivial _ _
  have hc : (F.α.ensemble i).gram timeAxis w.val (YM.OS.air timeAxis).val =
      (starRingEnd ℂ) ((F.α.ensemble i).expect w.val) := by
    rw [← gram_air_left]
    calc (F.α.ensemble i).gram timeAxis w.val (YM.OS.air timeAxis).val
        = ⟪p, V.GNS.plant (YM.OS.air timeAxis)⟫_ℂ := (V.GNS.measure _ _).symm
      _ = (starRingEnd ℂ) ⟪V.GNS.plant (YM.OS.air timeAxis), p⟫_ℂ := (inner_conj_symm _ _).symm
      _ = _ := by rw [V.GNS.measure]
  have hlim : ⟪p, V.flow.orth p⟫_ℂ =
      (starRingEnd ℂ) ((F.α.ensemble i).expect w.val) * (F.α.ensemble i).expect w.val := by
    rw [inner_orth_unique V hV]
    simp only [YM.OS.Chamber.omega, V.GNS.measure, p]
    rw [h1, div_one, hc, gram_air_left]
  refine ⟨?_, fun t => ?_, ?_⟩
  · rw [show (fun t : ℝ≥0 => (F.α.ensemble i).gram timeAxis w.val (YM.OS.travel w t).val) =
      fun t => ⟪p, V.flow.E t p⟫_ℂ from funext hg, ← hlim]
    exact tendsto_const_nhds.inner (V.flow.emerges p)
  · rw [hg, ← V.GNS.measure]
    calc ‖⟪p, V.flow.E t p⟫_ℂ‖ ≤ ‖p‖ * ‖V.flow.E t p‖ := norm_inner_le_norm _ _
      _ ≤ ‖p‖ * ‖p‖ := by
        gcongr
        exact ((V.flow.E t).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (V.flow.shrinks t))
      _ = ‖⟪p, p⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  · rw [expect_reflect, hc]

/-- Under averaged clustering at a positive rate, every phase has the selected phase's
expectation of every future word. -/
theorem future_const {m : ℝ} (hm : 0 < m) (h : AverageCluster F Q m)
    (w : YM.OS.Future C.book timeAxis) (i : F.α.space.X) :
    (F.α.ensemble i).expect w.val = (F.α.ensemble F.α.atPoint).expect w.val := by
  obtain ⟨L⟩ := almanac F
  haveI := F.phase.phase.decomposition.normalized
  haveI := F.phase.phase.decomposition.support
  have intg : ∀ {f : F.α.space.X → ℂ}, Continuous f → Integrable f F.α.space.μ := fun hf =>
    integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)
  have hav : ∀ u : C.book.Word, YM.Word.distinct u →
      ∫ i, (F.α.ensemble i).expect u ∂F.α.space.μ = S.expect u := fun u hu => by
    rw [expect_eq_pub_none F Q hu, ← average_pub F Q hu]
    exact integral_congr_ae (Eventually.of_forall fun i => expect_eq_pub F Q i hu)
  set b : F.α.space.X → ℂ := fun i => (F.α.ensemble i).expect w.val with hb_def
  have hw := w.property.1
  have hr := YM.Word.reflects timeAxis hw
  have hb : Continuous b := continuous_expect F hw
  have hcb : Continuous fun i => (starRingEnd ℂ) (b i) := Complex.continuous_conj.comp hb
  set c := ∫ i, b i ∂F.α.space.μ with hc_def
  have hSw : S.expect w.val = c := (hav _ hw).symm
  have hSr : S.expect (YM.Word.reflect w.val timeAxis) = (starRingEnd ℂ) c := by
    rw [← hav _ hr, hc_def, ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun i => (phase_mixing F L i w).2.2)
  -- averaged clustering, no rate
  obtain ⟨K, hK⟩ := h _ w.val hr (fun q hq => YM.Word.strictly w.property hq) w.property
  have hexp : Tendsto (fun t : ℝ≥0 => K * Real.exp (-m * t)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ≥0 => -m * (t:ℝ)) atTop atBot :=
      (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul K
  have hA : Tendsto (fun t : ℝ≥0 => S.expect (YM.Word.reflect w.val timeAxis ++
      (YM.OS.travel w t).val)) atTop (nhds (S.expect (YM.Word.reflect w.val timeAxis) * S.expect w.val)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) (hK.mono fun t ht => ?_) hexp)
    rwa [← expect_eq_pub_none F Q (u := YM.Word.reflect w.val timeAxis ++
        YM.Word.carry w.val ((t:ℝ) • YM.basis timeAxis)) (YM.Word.twoSides w.property
        (YM.OS.travel w t).property), ← expect_eq_pub_none F Q hr,
      ← expect_eq_pub_none F Q hw] at ht
  -- dominated convergence over phases
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_expect F (YM.Word.twoSides w.property w.property)).continuousOn
  have hD : Tendsto (fun t : ℝ≥0 => ∫ i, (F.α.ensemble i).expect (YM.Word.reflect w.val timeAxis ++
      (YM.OS.travel w t).val) ∂F.α.space.μ) atTop
      (nhds (∫ i, (starRingEnd ℂ) (b i) * b i ∂F.α.space.μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun t => (continuous_expect F (YM.Word.twoSides w.property
        (YM.OS.travel w t).property)).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun i =>
        ((phase_mixing F L i w).2.1 t).trans (hB i (mem_univ _)))
      (integrable_const B)
      (Eventually.of_forall fun i => (phase_mixing F L i w).1)
  have hEq : ∫ i, (starRingEnd ℂ) (b i) * b i ∂F.α.space.μ = (starRingEnd ℂ) c * c := by
    rw [← hSr, ← hSw]
    refine tendsto_nhds_unique hD ?_
    refine hA.congr fun t => (hav _ (YM.Word.twoSides w.property (YM.OS.travel w t).property)).symm
  -- the variance over phases vanishes
  set φ : F.α.space.X → ℝ := fun i => ‖b i - c‖ ^ 2 with hφ_def
  have hφ : Continuous φ := ((hb.sub continuous_const).norm).pow 2
  have key : ∫ i, ((φ i : ℝ) : ℂ) ∂F.α.space.μ = 0 := by
    have e1 : ∀ i, ((φ i : ℝ) : ℂ) = ((starRingEnd ℂ) (b i) * b i - (starRingEnd ℂ) c * b i) -
        (c * (starRingEnd ℂ) (b i) - (starRingEnd ℂ) c * c) := fun i => by
      simp only [hφ_def]
      push_cast
      rw [← Complex.conj_mul', map_sub]
      ring
    have i1 : Integrable (fun i => (starRingEnd ℂ) (b i) * b i) F.α.space.μ :=
      intg (hcb.mul hb)
    have i2 : Integrable (fun i => (starRingEnd ℂ) c * b i) F.α.space.μ :=
      intg (continuous_const.mul hb)
    have i3 : Integrable (fun i => c * (starRingEnd ℂ) (b i)) F.α.space.μ :=
      intg (continuous_const.mul hcb)
    have i4 : Integrable (fun _ : F.α.space.X => (starRingEnd ℂ) c * c) F.α.space.μ :=
      integrable_const _
    have i12 : Integrable (fun i => (starRingEnd ℂ) (b i) * b i - (starRingEnd ℂ) c * b i)
      F.α.space.μ := i1.sub i2
    have i34 : Integrable (fun i => c * (starRingEnd ℂ) (b i) - (starRingEnd ℂ) c * c)
      F.α.space.μ := i3.sub i4
    rw [integral_congr_ae (Eventually.of_forall e1), integral_sub i12 i34,
      integral_sub i1 i2, integral_sub i3 i4,
      hEq, integral_const_mul, integral_const_mul, integral_conj, ← hc_def, integral_const,
      probReal_univ, one_smul]
    ring
  have hφ0 : ∫ i, φ i ∂F.α.space.μ = 0 := by
    have := key
    rw [integral_complex_ofReal] at this
    exact_mod_cast this
  have hae : φ =ᵐ[F.α.space.μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun i => by positivity)
      (integrableOn_univ.mp (hφ.continuousOn.integrableOn_compact isCompact_univ))).mp hφ0
  have hall : φ = 0 := (hφ.ae_eq_iff_eq F.α.space.μ continuous_const).mp hae
  have hpt : ∀ j, b j = c := fun j => by
    have := congr_fun hall j
    simp only [hφ_def, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      pow_eq_zero_iff, norm_eq_zero] at this
    exact sub_eq_zero.mp this
  exact (hpt i).trans (hpt F.α.atPoint).symm

/-- **`SinglePhase` is a theorem.** Clustering of the phase-averaged correlations at a
positive rate forces every phase to have the selected phase's correlations. -/
theorem singlePhase_of_average {m : ℝ} (hm : 0 < m) (h : AverageCluster F Q m) :
    SinglePhase F Q := by
  intro u hu
  refine Eventually.of_forall fun i => ?_
  obtain ⟨s, d, hd⟩ := YM.OS.Spread.Resolution.place_exists hu
  let w : YM.OS.Future C.book timeAxis := ⟨YM.Word.carry u s, hd.2.1⟩
  rw [← expect_eq_pub F Q i hu, ← expect_eq_pub F Q _ hu,
    ← YM.OS.invariance (F.phase.phase.states i).translations hu s,
    ← YM.OS.invariance (F.phase.phase.states F.α.atPoint).translations hu s]
  exact future_const F Q hm h w i

/-- The Wilson limit of the constructed theory, read through the base table. -/
lemma converges_read {order : ℕ → ℕ}
    (hW : (wilsonFamily C).Converges order
      (fun v => (hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v))) :
    (wilsonFamily C).Converges order (fun v x => S.read x v) := by
  intro n v t
  obtain ⟨hv, row, hr, hl⟩ := hW n v t
  refine ⟨hv, row, hr, ?_⟩
  convert hl using 2
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change t x * S.read x v = t x * S.useAt S x (S.classTokens ∘ v)
  by_cases hx : x ∈ conf n
  · rw [S.at_project S F.room.kernel.laws.toSymmetric (fun _ => le_rfl) hx]
  · have hz : t x = 0 :=
      Function.notMem_support.mp (fun h => hx (t.tsupport_subset (subset_closure h)))
    simp [hz]

/-- **Step 1 (smeared to pointwise).** The lattice hypothesis, passed through the
Wilson limit of the constructed theory, gives clustering of the phase-averaged
public correlations. Mollify both clusters with normalized bumps of shrinking radius
(below a quarter of the in-cluster separations and of the distance to the time-`0`
slice), apply `continuum_cluster` with `s = 0`, `R = t`, and let the radius go to
zero; translation invariance moves the future word back. -/
theorem average_of_cluster {m : ℝ} (hH : ClusterHypothesis (wilsonFamily C) m)
    {order : ℕ → ℕ} (hW : (wilsonFamily C).Converges order
      (fun v => (hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v))) :
    AverageCluster F Q m := by
  intro u₁ u₂ h₁ hn h₂
  have hc : ∀ t : ℝ≥0,
      YM.Word.Positive (YM.Word.carry u₂ ((t:ℝ) • YM.basis timeAxis)) timeAxis :=
    fun t => (YM.OS.travel (⟨u₂, h₂⟩ : YM.OS.Future C.book timeAxis) t).property
  obtain ⟨n₁, v₁, x, rfl⟩ : ∃ (n : ℕ) (v : Fin n → C.book.Token) (x : YM.Points n),
      u₁ = YM.Word.realize v x := ⟨_, _, _, (YM.Word.rebuilt u₁).symm⟩
  obtain ⟨n₂, v₂, y, rfl⟩ : ∃ (n : ℕ) (v : Fin n → C.book.Token) (y : YM.Points n),
      u₂ = YM.Word.realize v y := ⟨_, _, _, (YM.Word.rebuilt u₂).symm⟩
  have hx : x ∈ conf n₁ := (YM.Word.realized v₁ x).mp h₁
  have hy : y ∈ conf n₂ := (YM.Word.realized v₂ y).mp h₂.1
  have hxt : ∀ i, x i timeAxis < 0 := fun i =>
    hn (x i, v₁ i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hyt : ∀ j, 0 < y j timeAxis := fun j =>
    h₂.2 (y j, v₂ j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  obtain ⟨d₁, hd₁, hsx⟩ := Mollify.sep_exists x hx
  obtain ⟨d₂, hd₂, hsy⟩ := Mollify.sep_exists y hy
  obtain ⟨a, ha, hax⟩ := Mollify.exists_pos_le_all (fun i => -(x i timeAxis))
    (fun i => by linarith [hxt i])
  obtain ⟨b, hb, hby⟩ := Mollify.exists_pos_le_all (fun j => y j timeAxis) hyt
  set δ := min d₁ d₂ / 2 with hδ_def
  set ρ := min (min d₁ d₂) (min a b) / 4 with hρ_def
  have hδ : 0 < δ := by positivity
  have hρ : 0 < ρ := by positivity
  have hρd₁ : δ + 2 * ρ ≤ d₁ := by
    have := min_le_left d₁ d₂; have := min_le_left (min d₁ d₂) (min a b); linarith
  have hρd₂ : δ + 2 * ρ ≤ d₂ := by
    have := min_le_right d₁ d₂; have := min_le_left (min d₁ d₂) (min a b); linarith
  have hρa : ρ < a := by
    have := min_le_left a b; have := min_le_right (min d₁ d₂) (min a b); linarith
  have hρb : ρ < b := by
    have := min_le_right a b; have := min_le_right (min d₁ d₂) (min a b); linarith
  obtain ⟨K, -, hK⟩ := continuum_cluster hH (fun v x => S.read x v)
    (converges_read F Q hW) n₁ n₂ v₁ v₂ δ hδ
  refine ⟨K, Eventually.of_forall fun t => ?_⟩
  set y' : YM.Points n₂ := YM.Points.across ((t:ℝ) • YM.basis timeAxis) y with hy'_def
  have hy'c : ∀ j, y' j timeAxis = y j timeAxis + t := fun j => by
    simp [hy'_def, YM.Points.across_coord]
  have hsy' : ∀ i j, i ≠ j → d₂ ≤ ‖y' i - y' j‖ := fun i j hij => by
    simpa [hy'_def, YM.Points.across_coord] using hsy i j hij
  -- the balls stay in configuration space, on the right side of the time slices
  have hball₁ : Metric.closedBall x ρ ⊆ conf n₁ := fun z hz i j he => by
    by_contra hij
    have := sep_close hz hsx hij
    rw [he, sub_self, norm_zero] at this
    linarith
  have hball₂ : Metric.closedBall y' ρ ⊆ conf n₂ := fun z hz i j he => by
    by_contra hij
    have := sep_close hz hsy' hij
    rw [he, sub_self, norm_zero] at this
    linarith
  have hneg : ∀ z ∈ Metric.closedBall x ρ, ∀ i, z i timeAxis < 0 := fun z hz i => by
    have h1 := (coord_close hz i).2
    have h2 := hax i
    rw [abs_le] at h1
    simp only at h2
    linarith
  have hpos : ∀ z ∈ Metric.closedBall y' ρ, ∀ j, (t:ℝ) < z j timeAxis := fun z hz j => by
    have h1 := (coord_close hz j).2
    have h2 := hby j
    rw [abs_le, hy'c] at h1
    simp only at h2
    linarith
  have hcross : ∀ z ∈ Metric.closedBall x ρ, ∀ w ∈ Metric.closedBall y' ρ, ∀ i j,
      z i ≠ w j := fun z hz w hw i j he => by
    have h1 := hneg z hz i
    have h2 := hpos w hw j
    rw [he] at h1
    linarith [t.2]
  have hpt := Mollify.point_bound (fun z => S.read z v₁) (fun z => S.read z v₂)
    (fun z => S.read z (Fin.append v₁ v₂))
    (S.smooth_read F.room.kernel.smooth v₁).continuousOn
    (S.smooth_read F.room.kernel.smooth v₂).continuousOn
    (S.smooth_read F.room.kernel.smooth _).continuousOn x y' hρ hball₁ hball₂ hcross
    (K * Real.exp (-m * t)) (fun t₁ t₂ u ht₁ ht₂ hu => by
      have p₁ : Placed δ (Iic 0) t₁ := placed_of_ball x t₁ ht₁ hsx hρd₁ _ fun i τ hτ => by
        rw [abs_le] at hτ; have := hax i; simp only at this
        exact mem_Iic.mpr (by linarith)
      have p₂ : Placed δ (Ici (0 + (t:ℝ))) t₂ := placed_of_ball y' t₂ ht₂ hsy' hρd₂ _
        fun j τ hτ => by
          rw [abs_le, hy'c] at hτ; have := hby j; simp only at this
          exact mem_Ici.mpr (by linarith)
      exact hK 0 t t.2 t₁ t₂ u p₁ p₂ hu)
  -- back to words
  have hw : YM.Word.realize v₁ x ++ YM.Word.carry (YM.Word.realize v₂ y)
      ((t:ℝ) • YM.basis timeAxis) = YM.Word.realize (Fin.append v₁ v₂) (Mollify.join x y') := by
    simp only [YM.Word.realize, YM.Word.carry, List.map_ofFn, ← List.ofFn_fin_append]
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Mollify.join]
    · simp [Mollify.join, hy'_def, YM.Points.across_coord]
  have hyr : S.read y' v₂ = S.read y v₂ := F.room.kernel.translations n₂ y hy _ v₂
  rw [← expect_eq_pub_none F Q (join_distinct h₁ hn (hc t)), ← expect_eq_pub_none F Q h₁,
    ← expect_eq_pub_none F Q h₂.1, hw, S.readAt, S.readAt, S.readAt, ← hyr]
  exact hpt

include Q in
theorem wordCluster_of_cluster {m : ℝ} (hm : 0 < m)
    (hH : ClusterHypothesis (wilsonFamily C) m) {order : ℕ → ℕ} (hW : (wilsonFamily C).Converges order
      (fun v => (hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v))) :
    WordCluster (F.α.ensemble F.α.atPoint) timeAxis m :=
  wordCluster_of_selected F Q (selected_of_average F Q
    (singlePhase_of_average F Q hm (average_of_cluster F Q hH hW)) (average_of_cluster F Q hH hW))

/-- The selected chamber has a unique vacuum (OpenAI-YM `EveryPhase.every`). -/
lemma leaps_unique : F.α.leaps.UniqueHeat := by
  obtain ⟨L⟩ := almanac F
  have h := every L F.α.atPoint
  rw [L.baseC] at h
  exact h

theorem pairDecay_of_cluster {m : ℝ} (hm : 0 < m)
    (hH : ClusterHypothesis (wilsonFamily C) m) {order : ℕ → ℕ} (hW : (wilsonFamily C).Converges order
      (fun v => (hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v))) : PairDecay F.α.leaps m :=
  pairDecay_of_wordCluster _ (leaps_unique F) (wordCluster_of_cluster F Q hm hH hW)

/-- **Headline (energy form).** -/
theorem conditional_energy_gap {m : ℝ} (hm : 0 < m)
    (hH : ClusterHypothesis (wilsonFamily C) m) {order : ℕ → ℕ} (hW : (wilsonFamily C).Converges order
      (fun v => (hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v))) :
    EnergyGap (hierarchy F Q).theory m :=
  energyGap_of_chamber_gap F Q (uniform_of_pairDecay _ (pairDecay_of_cluster F Q hm hH hW))

/-- **Headline (Clay form).** -/
theorem conditional_mass_gap {m : ℝ} (hm : 0 < m)
    (hH : ClusterHypothesis (wilsonFamily C) m) {order : ℕ → ℕ} (hW : (wilsonFamily C).Converges order
      (fun v => (hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v))) :
    MassGap (hierarchy F Q).theory m :=
  massGap_of_energyGap _ (view_axioms _ F.realization.qt) hm
    (conditional_energy_gap F Q hm hH hW)

/-- **Capstone.** For OpenAI-YM's constructed theory (every simple gauge group, every
volume order, on its refinement), the Wilson-limit input is supplied by `constructed`,
so the mass gap rests only on the lattice hypothesis `H` (`SinglePhase` is proved). -/
theorem constructed_conditional_gap (g : GaugeGroup) (hg : g.IsSimple) (b : ℝ) (hb : 0 < b) :
    ∃ C : YM.Family g.core, C.Makes ∧ ∀ p : Extraction.Order, ∃ (q : Extraction.Order)
      (S : Table C.book) (F : Final C (p.refine q) S)
      (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
      (hierarchy F Q).Properties (p.refine q).per ∧
      ∀ m : ℝ, 0 < m → ClusterHypothesis (wilsonFamily C) m →
        MassGap (hierarchy F Q).theory m := by
  obtain ⟨C, -, hC, -, h⟩ := constructed.{0, 0} g hg b hb
  refine ⟨C, hC, fun p => ?_⟩
  obtain ⟨q, S, F, -, Q, -, -, hP, -⟩ := h p
  exact ⟨q, S, F, Q, hP, fun m hm hH => conditional_mass_gap F Q hm hH hP.wilson⟩

end Constructed

end YangMills.ConditionalGap
