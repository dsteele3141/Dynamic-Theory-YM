import YM.Space.Configurations
import PublicWilson
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false
noncomputable section
namespace YangMills.ConditionalGap.Mollify
open MeasureTheory Filter Set Metric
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

end YangMills.ConditionalGap.Mollify
