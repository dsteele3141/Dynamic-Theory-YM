/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.

# Total-variation bound for an exponentially tilted probability measure

Let `μ` be a probability measure on a compact space and `F, Y` continuous.
Write `P(s)(B) = ∫_B e^{F + sY} dμ / ∫ e^{F + sY} dμ`. If `F` and `F + Y` both
exceed their `μ`-means by at most `K`, and `∫ Y² dμ ≤ V`, then

  `|P(1)(B) - P(0)(B)| ≤ √(e^K V) / 2`  for every measurable `B`.

The proof splits `[0,1]` into `N` steps. One step of size `h` moves the
probability by at most `½ h e^{2h‖Y‖∞} √(E_s Y²)` (Cauchy–Schwarz in the form
`|uv| ≤ t u²/2 + v²/(2t)`, with `Var 1_B ≤ 1/4`), and `E_s Y² ≤ e^K ∫ Y² dμ`
(Jensen: `∫ e^G ≥ e^{∫ G}`). Letting `N → ∞` removes the `e^{2‖Y‖∞/N}` factor.
-/

import Mathlib

open MeasureTheory Real Filter Topology

noncomputable section

namespace TiltBound

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
  [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma cint {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ x))

/-- The tilted probability of `B`. -/
def tiltP (F Y : Ω → ℝ) (B : Set Ω) (s : ℝ) : ℝ :=
  (∫ ω, B.indicator (fun ω => Real.exp (F ω + s * Y ω)) ω ∂μ) /
    ∫ ω, Real.exp (F ω + s * Y ω) ∂μ

lemma exp_sub_one_abs_le (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_or_gt 0 u with hu | hu
  · have h1 : 0 ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
    rw [abs_of_nonneg hu, abs_of_nonneg h1]
    have h := Real.add_one_le_exp (-u)
    have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos u).le
    have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  · have h1 : Real.exp u - 1 ≤ 0 := by linarith [Real.exp_le_one_iff.mpr hu.le]
    rw [abs_of_neg hu, abs_of_nonpos h1]
    have h := Real.add_one_le_exp u
    have h2 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
    nlinarith

lemma amgm {t : ℝ} (ht : 0 < t) (u E : ℝ) : |u * E| ≤ t * u ^ 2 / 2 + E ^ 2 / (2 * t) := by
  rw [abs_mul]
  have key : 2 * t * (|u| * |E|) ≤ t ^ 2 * u ^ 2 + E ^ 2 := by
    nlinarith [sq_nonneg (t * |u| - |E|), sq_abs u, sq_abs E]
  have : t * u ^ 2 / 2 + E ^ 2 / (2 * t) = (t ^ 2 * u ^ 2 + E ^ 2) / (2 * t) := by
    field_simp
  rw [this, le_div_iff₀ (by positivity)]; linarith

/-- Jensen for `exp`: `e^{∫ f} ≤ ∫ e^f`. -/
lemma exp_integral_le {f : Ω → ℝ} (hf : Continuous f) :
    Real.exp (∫ ω, f ω ∂μ) ≤ ∫ ω, Real.exp (f ω) ∂μ := by
  set m := ∫ ω, f ω ∂μ with hm
  have hpt : ∀ ω, Real.exp m * (1 + (f ω - m)) ≤ Real.exp (f ω) := by
    intro ω
    have h := Real.add_one_le_exp (f ω - m)
    calc Real.exp m * (1 + (f ω - m)) ≤ Real.exp m * Real.exp (f ω - m) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos m).le
      _ = Real.exp (f ω) := by rw [← Real.exp_add]; ring_nf
  have hc : Continuous fun ω => Real.exp m * (1 + (f ω - m)) := by fun_prop
  have hI := integral_mono (cint μ hc) (cint μ (Real.continuous_exp.comp hf)) hpt
  have heq : ∫ ω, Real.exp m * (1 + (f ω - m)) ∂μ = Real.exp m := by
    rw [integral_const_mul, integral_add (integrable_const _)
      (cint μ (hf.sub continuous_const)), integral_sub (cint μ hf) (integrable_const _)]
    simp [← hm]
  rw [heq] at hI; exact hI

lemma integral_exp_pos {f : Ω → ℝ} (hf : Continuous f) : 0 < ∫ ω, Real.exp (f ω) ∂μ :=
  (Real.exp_pos _).trans_le (exp_integral_le μ hf)

/-- Second moment under the tilted measure. -/
lemma sq_tilt_le {G Y : Ω → ℝ} (hG : Continuous G) (hY : Continuous Y) {K : ℝ}
    (hK : ∀ ω, G ω ≤ ∫ ω, G ω ∂μ + K) :
    ∫ ω, Y ω ^ 2 * Real.exp (G ω) ∂μ ≤
      Real.exp K * (∫ ω, Y ω ^ 2 ∂μ) * ∫ ω, Real.exp (G ω) ∂μ := by
  set m := ∫ ω, G ω ∂μ
  have h1 : ∫ ω, Y ω ^ 2 * Real.exp (G ω) ∂μ ≤ ∫ ω, Y ω ^ 2 * Real.exp (m + K) ∂μ :=
    integral_mono (cint μ (by fun_prop)) (cint μ (by fun_prop))
      (fun ω => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hK ω)) (sq_nonneg _))
  rw [integral_mul_const] at h1
  have h2 := exp_integral_le μ hG
  have hY2 : 0 ≤ ∫ ω, Y ω ^ 2 ∂μ := integral_nonneg (fun ω => sq_nonneg _)
  calc ∫ ω, Y ω ^ 2 * Real.exp (G ω) ∂μ ≤ (∫ ω, Y ω ^ 2 ∂μ) * Real.exp (m + K) := h1
    _ = Real.exp K * (∫ ω, Y ω ^ 2 ∂μ) * Real.exp m := by rw [Real.exp_add]; ring
    _ ≤ Real.exp K * (∫ ω, Y ω ^ 2 ∂μ) * ∫ ω, Real.exp (G ω) ∂μ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **One tilting step.** -/
lemma step (G Y : Ω → ℝ) (hG : Continuous G) (hY : Continuous Y)
    (cY : ℝ) (hYb : ∀ ω, |Y ω| ≤ cY) (W : ℝ) (hW : 0 < W)
    (hW2 : ∫ ω, Y ω ^ 2 * Real.exp (G ω) ∂μ ≤ W * ∫ ω, Real.exp (G ω) ∂μ)
    (h : ℝ) (hh : 0 < h) (B : Set Ω) (hB : MeasurableSet B) :
    |tiltP μ G Y B h - tiltP μ G Y B 0| ≤ h * Real.exp (2 * (h * cY)) * Real.sqrt W / 2 := by
  set ρ : Ω → ℝ := fun ω => Real.exp (G ω) with hρ_def
  set e : Ω → ℝ := fun ω => Real.exp (h * Y ω) with he_def
  have hρ : ∀ ω, 0 < ρ ω := fun ω => Real.exp_pos _
  have hρc : Continuous ρ := by fun_prop
  have hec : Continuous e := by fun_prop
  have h0 : tiltP μ G Y B 0 = (∫ ω, B.indicator ρ ω ∂μ) / ∫ ω, ρ ω ∂μ := by
    simp [tiltP, ρ]
  have h1 : tiltP μ G Y B h =
      (∫ ω, B.indicator (fun ω => ρ ω * e ω) ω ∂μ) / ∫ ω, ρ ω * e ω ∂μ := by
    simp [tiltP, ρ, e, Real.exp_add]
  set Z0 := ∫ ω, ρ ω ∂μ with hZ0
  set Z1 := ∫ ω, ρ ω * e ω ∂μ with hZ1
  set a := ∫ ω, B.indicator ρ ω ∂μ with ha
  set a' := ∫ ω, B.indicator (fun ω => ρ ω * e ω) ω ∂μ with ha'
  have hZ0pos : 0 < Z0 := integral_exp_pos μ hG
  have hρe : Continuous fun ω => ρ ω * e ω := hρc.mul hec
  have iρ := cint μ hρc
  have iρe := cint μ hρe
  have iρe1 : Integrable (fun ω => ρ ω * (e ω - 1)) μ := cint μ (by fun_prop)
  -- lower bound on Z1
  have hne : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω0⟩ := hne
  have hc0 : 0 ≤ h * cY := mul_nonneg hh.le ((abs_nonneg _).trans (hYb ω0))
  have hZ1lo : Real.exp (-(h * cY)) * Z0 ≤ Z1 := by
    rw [hZ0, ← integral_const_mul]
    refine integral_mono (iρ.const_mul _) iρe (fun ω => ?_)
    have : -(h * cY) ≤ h * Y ω := by
      have := neg_abs_le (Y ω); have := hYb ω; nlinarith
    calc Real.exp (-(h * cY)) * ρ ω ≤ Real.exp (h * Y ω) * ρ ω :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr this) (hρ ω).le
      _ = ρ ω * e ω := by simp [e]; ring
  have hZ1pos : 0 < Z1 := lt_of_lt_of_le (by positivity) hZ1lo
  set p := a / Z0 with hp
  have hpa : p * Z0 = a := by rw [hp]; field_simp
  -- the numerator J
  set J := a' - a - p * (Z1 - Z0) with hJ
  have hdiff : tiltP μ G Y B h - tiltP μ G Y B 0 = J / Z1 := by
    rw [h0, h1, hJ, ← hpa, eq_div_iff hZ1pos.ne', sub_mul, div_mul_cancel₀ _ hZ1pos.ne']
    ring
  set φ : Ω → ℝ := fun ω =>
    B.indicator (fun ω => ρ ω * (e ω - 1)) ω - p * (ρ ω * (e ω - 1)) with hφ
  have hJφ : J = ∫ ω, φ ω ∂μ := by
    have hind : ∀ ω, B.indicator (fun ω => ρ ω * (e ω - 1)) ω =
        B.indicator (fun ω => ρ ω * e ω) ω - B.indicator ρ ω := by
      intro ω; by_cases hω : ω ∈ B <;> simp [hω]; ring
    have hφ' : ∀ ω, φ ω = (B.indicator (fun ω => ρ ω * e ω) ω - B.indicator ρ ω) -
        (p * (ρ ω * e ω) - p * ρ ω) := by
      intro ω; simp only [hφ, hind]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hφ'),
      integral_sub (f := fun ω => B.indicator (fun ω => ρ ω * e ω) ω - B.indicator ρ ω)
        (g := fun ω => p * (ρ ω * e ω) - p * ρ ω)
        ((iρe.indicator hB).sub (iρ.indicator hB)) ((iρe.const_mul p).sub (iρ.const_mul p)),
      integral_sub (f := fun ω => B.indicator (fun ω => ρ ω * e ω) ω)
        (g := fun ω => B.indicator ρ ω) (iρe.indicator hB) (iρ.indicator hB),
      integral_sub (f := fun ω => p * (ρ ω * e ω)) (g := fun ω => p * ρ ω)
        (iρe.const_mul p) (iρ.const_mul p),
      integral_const_mul, integral_const_mul, hJ, ha, ha', hZ0, hZ1]
    ring
  -- pointwise AM-GM bound
  set A := h * Real.exp (h * cY) * Real.sqrt W with hA
  have hApos : 0 < A := by positivity
  set t := 2 * A with ht
  have htpos : 0 < t := by positivity
  set ψ : Ω → ℝ := fun ω =>
    t / 2 * (1 - 2 * p) * B.indicator ρ ω + t / 2 * p ^ 2 * ρ ω +
      1 / (2 * t) * (ρ ω * (e ω - 1) ^ 2) with hψ
  have hφψ : ∀ ω, |φ ω| ≤ ψ ω := by
    intro ω
    by_cases hω : ω ∈ B
    · simp only [hφ, hψ, Set.indicator_of_mem hω]
      have k := amgm htpos (1 - p) (e ω - 1)
      rw [show ρ ω * (e ω - 1) - p * (ρ ω * (e ω - 1)) = ρ ω * ((1 - p) * (e ω - 1)) by ring,
        abs_mul, abs_of_pos (hρ ω)]
      calc ρ ω * |(1 - p) * (e ω - 1)| ≤
            ρ ω * (t * (1 - p) ^ 2 / 2 + (e ω - 1) ^ 2 / (2 * t)) :=
            mul_le_mul_of_nonneg_left k (hρ ω).le
        _ = _ := by field_simp; ring
    · simp only [hφ, hψ, Set.indicator_of_notMem hω]
      have k := amgm htpos (-p) (e ω - 1)
      rw [show (0 : ℝ) - p * (ρ ω * (e ω - 1)) = ρ ω * ((-p) * (e ω - 1)) by ring,
        abs_mul, abs_of_pos (hρ ω)]
      calc ρ ω * |(-p) * (e ω - 1)| ≤
            ρ ω * (t * (-p) ^ 2 / 2 + (e ω - 1) ^ 2 / (2 * t)) :=
            mul_le_mul_of_nonneg_left k (hρ ω).le
        _ = _ := by field_simp; ring
  have iQ : Integrable (fun ω => ρ ω * (e ω - 1) ^ 2) μ := cint μ (by fun_prop)
  have iψ : Integrable ψ μ :=
    (((iρ.indicator hB).const_mul _).add (iρ.const_mul _)).add (iQ.const_mul _)
  have iφ : Integrable φ μ := (iρe1.indicator hB).sub (iρe1.const_mul p)
  have hJle : |J| ≤ ∫ ω, ψ ω ∂μ := by
    rw [hJφ]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono iφ.abs iψ hφψ)
  have hψint : ∫ ω, ψ ω ∂μ = t / 2 * (1 - 2 * p) * a + t / 2 * p ^ 2 * Z0 +
      1 / (2 * t) * ∫ ω, ρ ω * (e ω - 1) ^ 2 ∂μ := by
    simp only [hψ]
    rw [integral_add
        (f := fun ω => t / 2 * (1 - 2 * p) * B.indicator ρ ω + t / 2 * p ^ 2 * ρ ω)
        (g := fun ω => 1 / (2 * t) * (ρ ω * (e ω - 1) ^ 2))
        (((iρ.indicator hB).const_mul _).add (iρ.const_mul _)) (iQ.const_mul _),
      integral_add (f := fun ω => t / 2 * (1 - 2 * p) * B.indicator ρ ω)
        (g := fun ω => t / 2 * p ^ 2 * ρ ω) ((iρ.indicator hB).const_mul _) (iρ.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  -- second-moment bound on (e - 1)
  have hQ : ∫ ω, ρ ω * (e ω - 1) ^ 2 ∂μ ≤ h ^ 2 * Real.exp (2 * (h * cY)) * W * Z0 := by
    have hpt : ∀ ω, ρ ω * (e ω - 1) ^ 2 ≤
        h ^ 2 * Real.exp (2 * (h * cY)) * (Y ω ^ 2 * Real.exp (G ω)) := by
      intro ω
      have k := exp_sub_one_abs_le (h * Y ω)
      have hb : |h * Y ω| ≤ h * cY := by
        rw [abs_mul, abs_of_pos hh]; exact mul_le_mul_of_nonneg_left (hYb ω) hh.le
      have k2 : |e ω - 1| ≤ |h * Y ω| * Real.exp (h * cY) :=
        k.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (abs_nonneg _))
      have k3 : (e ω - 1) ^ 2 ≤ (|h * Y ω| * Real.exp (h * cY)) ^ 2 := by
        rw [← sq_abs (e ω - 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) k2 2
      have k4 : (|h * Y ω| * Real.exp (h * cY)) ^ 2 =
          h ^ 2 * Real.exp (2 * (h * cY)) * Y ω ^ 2 := by
        rw [mul_pow, sq_abs, sq (Real.exp _), ← Real.exp_add]; ring_nf
      calc ρ ω * (e ω - 1) ^ 2 ≤ ρ ω * (h ^ 2 * Real.exp (2 * (h * cY)) * Y ω ^ 2) :=
            mul_le_mul_of_nonneg_left (k3.trans_eq k4) (hρ ω).le
        _ = _ := by simp only [ρ]; ring
    calc ∫ ω, ρ ω * (e ω - 1) ^ 2 ∂μ
        ≤ ∫ ω, h ^ 2 * Real.exp (2 * (h * cY)) * (Y ω ^ 2 * Real.exp (G ω)) ∂μ :=
          integral_mono iQ ((cint μ (by fun_prop)).const_mul _) hpt
      _ = h ^ 2 * Real.exp (2 * (h * cY)) * ∫ ω, Y ω ^ 2 * Real.exp (G ω) ∂μ :=
          integral_const_mul _ _
      _ ≤ h ^ 2 * Real.exp (2 * (h * cY)) * (W * Z0) :=
          mul_le_mul_of_nonneg_left hW2 (by positivity)
      _ = _ := by ring
  have hpp : (1 - 2 * p) * a + p ^ 2 * Z0 ≤ Z0 / 4 := by
    rw [← hpa]; nlinarith [sq_nonneg (p - 1 / 2)]
  have hA2 : A ^ 2 = h ^ 2 * Real.exp (2 * (h * cY)) * W := by
    rw [hA, mul_pow, mul_pow, Real.sq_sqrt hW.le, sq (Real.exp _), ← Real.exp_add]; ring_nf
  have hJ2 : |J| ≤ A * Z0 / 2 := by
    refine hJle.trans ?_
    rw [hψint]
    have e1 : t / 2 * (1 - 2 * p) * a + t / 2 * p ^ 2 * Z0 =
        t / 2 * ((1 - 2 * p) * a + p ^ 2 * Z0) := by ring
    rw [e1]
    have b1 := mul_le_mul_of_nonneg_left hpp (show 0 ≤ t / 2 by positivity)
    have b2 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 1 / (2 * t) by positivity)
    have e2 : 1 / (2 * t) * (h ^ 2 * Real.exp (2 * (h * cY)) * W * Z0) = A * Z0 / 4 := by
      rw [← hA2, ht]; field_simp; ring
    have e3 : t / 2 * (Z0 / 4) = A * Z0 / 4 := by rw [ht]; ring
    linarith
  rw [hdiff, abs_div, abs_of_pos hZ1pos, div_le_iff₀ hZ1pos]
  have hE : Real.exp (2 * (h * cY)) = Real.exp (h * cY) * Real.exp (h * cY) := by
    rw [← Real.exp_add]; ring_nf
  have hE' : Real.exp (h * cY) * Real.exp (-(h * cY)) = 1 := by
    rw [← Real.exp_add]; simp
  calc |J| ≤ A * Z0 / 2 := hJ2
    _ = A * Real.exp (h * cY) / 2 * (Real.exp (-(h * cY)) * Z0) := by
        rw [← mul_assoc, show A * Real.exp (h * cY) / 2 * Real.exp (-(h * cY)) =
          A / 2 * (Real.exp (h * cY) * Real.exp (-(h * cY))) by ring, hE']; ring
    _ ≤ A * Real.exp (h * cY) / 2 * Z1 :=
        mul_le_mul_of_nonneg_left hZ1lo (by positivity)
    _ = h * Real.exp (2 * (h * cY)) * Real.sqrt W / 2 * Z1 := by rw [hA, hE]; ring

/-- **Tilted total-variation bound.** -/
theorem tilt_bound (F Y : Ω → ℝ) (hF : Continuous F) (hY : Continuous Y)
    (cY : ℝ) (hYb : ∀ ω, |Y ω| ≤ cY) (K V : ℝ) (hV : 0 < V)
    (hFK : ∀ ω, F ω ≤ ∫ ω, F ω ∂μ + K)
    (hFYK : ∀ ω, F ω + Y ω ≤ ∫ ω, (F ω + Y ω) ∂μ + K)
    (hY2 : ∫ ω, Y ω ^ 2 ∂μ ≤ V) (B : Set Ω) (hB : MeasurableSet B) :
    |tiltP μ F Y B 1 - tiltP μ F Y B 0| ≤ Real.sqrt (Real.exp K * V) / 2 := by
  set S := Real.sqrt (Real.exp K * V) with hS
  have iF := cint μ hF
  have iY := cint μ hY
  have hstep : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ h : ℝ, 0 < h →
      |tiltP μ F Y B (s + h) - tiltP μ F Y B s| ≤ h * Real.exp (2 * (h * cY)) * S / 2 := by
    intro s hs0 hs1 h hh
    set G : Ω → ℝ := fun ω => F ω + s * Y ω with hG
    have hGc : Continuous G := by fun_prop
    have e1 : ∀ ω, F ω + (s + h) * Y ω = G ω + h * Y ω := fun ω => by simp only [G]; ring
    have e0 : ∀ ω, F ω + s * Y ω = G ω + 0 * Y ω := fun ω => by simp only [G]; ring
    have eq1 : tiltP μ F Y B (s + h) = tiltP μ G Y B h := by simp only [tiltP, e1]
    have eq0 : tiltP μ F Y B s = tiltP μ G Y B 0 := by
      unfold tiltP; simp only [G, zero_mul, add_zero]
    have hint : ∫ ω, G ω ∂μ = (∫ ω, F ω ∂μ) + s * ∫ ω, Y ω ∂μ := by
      simp only [G]; rw [integral_add iF (iY.const_mul s), integral_const_mul]
    have hintFY : ∫ ω, (F ω + Y ω) ∂μ = (∫ ω, F ω ∂μ) + ∫ ω, Y ω ∂μ := integral_add iF iY
    have hGK : ∀ ω, G ω ≤ ∫ ω, G ω ∂μ + K := by
      intro ω
      rw [hint]
      have k1 := mul_le_mul_of_nonneg_left (hFK ω) (show 0 ≤ 1 - s by linarith)
      have k2 := mul_le_mul_of_nonneg_left (hFYK ω) hs0
      rw [hintFY] at k2
      simp only [G]; nlinarith
    have hW2 : ∫ ω, Y ω ^ 2 * Real.exp (G ω) ∂μ ≤
        (Real.exp K * V) * ∫ ω, Real.exp (G ω) ∂μ := by
      refine (sq_tilt_le μ hGc hY hGK).trans ?_
      have := integral_exp_pos μ hGc
      have := mul_le_mul_of_nonneg_left hY2 (Real.exp_pos K).le
      nlinarith
    rw [eq1, eq0]
    exact step μ G Y hGc hY cY hYb _ (by positivity) hW2 h hh B hB
  have hN : ∀ N : ℕ, 0 < N →
      |tiltP μ F Y B 1 - tiltP μ F Y B 0| ≤ Real.exp (2 * (cY / N)) * S / 2 := by
    intro N hN
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    set f : ℕ → ℝ := fun k => tiltP μ F Y B ((k : ℝ) / N) with hf
    have tele : tiltP μ F Y B 1 - tiltP μ F Y B 0 =
        ∑ k ∈ Finset.range N, (f (k + 1) - f k) := by
      rw [Finset.sum_range_sub]
      simp only [hf, Nat.cast_zero, zero_div, div_self hNr.ne']
    rw [tele]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have each : ∀ k ∈ Finset.range N,
        |f (k + 1) - f k| ≤ (1 / N) * Real.exp (2 * ((1 / N) * cY)) * S / 2 := by
      intro k hk
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hk).le
      have := hstep ((k : ℝ) / N) (by positivity) ((div_le_one hNr).mpr hkN) (1 / N)
        (by positivity)
      have hk1 : f (k + 1) = tiltP μ F Y B ((k : ℝ) / N + 1 / N) := by
        simp only [hf]; congr 1; push_cast; ring
      rw [hk1]; exact this
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply le_of_eq; field_simp
  have hlim : Tendsto (fun N : ℕ => Real.exp (2 * (cY / N)) * S / 2) atTop (𝓝 (S / 2)) := by
    have h0 : Tendsto (fun N : ℕ => cY / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat cY
    have h2 : Tendsto (fun N : ℕ => Real.exp (2 * (cY / N))) atTop (𝓝 (Real.exp (2 * 0))) :=
      (Real.continuous_exp.tendsto _).comp (h0.const_mul 2)
    simpa using (h2.mul_const S).div_const 2
  exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, fun N hN1 => hN N (by omega)⟩)

end TiltBound
