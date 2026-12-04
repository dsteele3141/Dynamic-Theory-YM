/-
Copyright (c) 2026 dsteele3141. All rights reserved.
Released under Apache 2.0 license.

# SU(3) mass gap with the averaged single-site bound

The Dobrushin influence of a link `y` on a link `x ≠ y` is bounded by an
averaged (Haar second-moment) estimate instead of the worst-case
oscillation bound:

* the single-link conditional law at `x` is a Gibbs tilt of SU(3) Haar
  measure by `F(g) = -S(update σ x g)` (`condP_eq`);
* each plaquette through `x` contributes `Re Tr(g M)` with `M ∈ SU(3)`
  (`phi_form`), which has Haar mean `0` and second moment `‖D‖²/6`;
* changing the boundary at `y` changes `F` by `Y + C`, where `Y` comes
  from at most one shared plaquette and `∫ Y² ≤ (3/2) β²`;
* `TiltBound.tilt_bound` gives
  `|P_τ(B) - P_σ(B)| ≤ √(e^{K} · (3/2) β²) / 2` with `K = 3β · 2(d-1)`.

In d = 4 this gives `α = 19 · β e^{9β} √(3/2)/2 < 1` for `β < 1/19`
(the oscillation bound gave `β < 2 log(10/9)/9 ≈ 1/43`).
-/

import LGT.MassGap.SpecialUnitary
import LGT.GaugeField.SU3Haar
import LGT.MassGap.TiltBound

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Real Matrix

noncomputable section

namespace SU3Averaged

/-! ### Lattice facts (local copies of private lemmas) -/

section Lattice

variable {d N : ℕ}

lemma siteShift_ne_self' (hN : 1 < N) (x : Fin d → ZMod N) (μ : Fin d) :
    siteShift d N x μ ≠ x := by
  intro h
  have h1 := congr_fun h μ
  simp only [siteShift, Function.update_self] at h1
  have h2 : (1 : ZMod N) = 0 := by linear_combination h1
  have h3 : ((1 : ℕ) : ZMod N) = (1 : ZMod N) := by norm_cast
  rw [← h3, ZMod.natCast_eq_zero_iff] at h2
  exact Nat.not_dvd_of_pos_of_lt (by omega) hN h2

lemma bl_ne (hN : 1 < N) (p : LatticePlaquette d N) (i j : Fin 4) (hij : i ≠ j) :
    p.boundaryLinks i ≠ p.boundaryLinks j := by
  have h12 : p.dir1 ≠ p.dir2 := p.h_lt.ne
  have s1 := siteShift_ne_self' hN p.site p.dir1
  have s2 := siteShift_ne_self' hN p.site p.dir2
  fin_cases i <;> fin_cases j <;>
    simp_all [LatticePlaquette.boundaryLinks, Ne.symm h12, Ne.symm s1, Ne.symm s2]

lemma hol_congr {U V : GaugeConnection (SU 3) d N} (p : LatticePlaquette d N)
    (h : ∀ i, U (p.boundaryLinks i) = V (p.boundaryLinks i)) :
    plaquetteHolonomy U p = plaquetteHolonomy V p := by
  simp only [plaquetteHolonomy, h 0, h 1, h 2, h 3]

end Lattice

/-! ### SU(3) trace identities -/

lemma reTr_eq (g : SU 3) : gaugeReTr (SU 3) 3 g = (g.val).trace.re := rfl

lemma reTr_mul_comm (a b : SU 3) :
    gaugeReTr (SU 3) 3 (a * b) = gaugeReTr (SU 3) 3 (b * a) := by
  rw [reTr_eq, reTr_eq]
  show ((a.val * b.val).trace).re = ((b.val * a.val).trace).re
  rw [Matrix.trace_mul_comm]

lemma reTr_inv (h : SU 3) : gaugeReTr (SU 3) 3 h⁻¹ = gaugeReTr (SU 3) 3 h := by
  rw [reTr_eq, reTr_eq]
  have : (h⁻¹).val = star h.val := rfl
  rw [this, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp

lemma reTr_mul_val (g M : SU 3) :
    gaugeReTr (SU 3) 3 (g * M) = (g.val * M.val).trace.re := rfl

/-! ### Single-link plaquette functions -/

variable {d N : ℕ}

/-- `Re Tr` of the holonomy of `p` with link `x` set to `g`. -/
def phi [DecidableEq (LatticeLink d N)] (σ : GaugeConnection (SU 3) d N)
    (x : LatticeLink d N) (p : LatticePlaquette d N) (g : SU 3) : ℝ :=
  gaugeReTr (SU 3) 3
    (plaquetteHolonomy (Function.update σ x g : GaugeConnection (SU 3) d N) p)

lemma reTr_cyc0 (g b c e : SU 3) :
    gaugeReTr (SU 3) 3 (g * b * c⁻¹ * e⁻¹) = gaugeReTr (SU 3) 3 (g * (b * c⁻¹ * e⁻¹)) := by
  congr 1; group

lemma reTr_cyc1 (a g c e : SU 3) :
    gaugeReTr (SU 3) 3 (a * g * c⁻¹ * e⁻¹) = gaugeReTr (SU 3) 3 (g * (c⁻¹ * e⁻¹ * a)) := by
  rw [show a * g * c⁻¹ * e⁻¹ = a * (g * c⁻¹ * e⁻¹) by group, reTr_mul_comm]; congr 1; group

lemma reTr_cyc2 (a b g e : SU 3) :
    gaugeReTr (SU 3) 3 (a * b * g⁻¹ * e⁻¹) = gaugeReTr (SU 3) 3 (g * (b⁻¹ * a⁻¹ * e)) := by
  rw [← reTr_inv, show (a * b * g⁻¹ * e⁻¹)⁻¹ = e * (g * (b⁻¹ * a⁻¹)) by group, reTr_mul_comm]
  congr 1; group

lemma reTr_cyc3 (a b c g : SU 3) :
    gaugeReTr (SU 3) 3 (a * b * c⁻¹ * g⁻¹) = gaugeReTr (SU 3) 3 (g * (c * b⁻¹ * a⁻¹)) := by
  rw [← reTr_inv]; congr 1; group

/-- Plaquettes through `x` give `Re Tr(g M)`. -/
lemma phi_form_mem [DecidableEq (LatticeLink d N)] (hN : 1 < N)
    (σ : GaugeConnection (SU 3) d N) (x : LatticeLink d N) (p : LatticePlaquette d N)
    (hx : x ∈ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks) :
    ∃ M : SU 3, ∀ g, phi σ x p g = (g.val * M.val).trace.re := by
  have ne := bl_ne hN p
  have h0 : ∃ M : SU 3, ∀ g, phi σ (p.boundaryLinks 0) p g = (g.val * M.val).trace.re := by
    refine ⟨σ (p.boundaryLinks 1) * (σ (p.boundaryLinks 2))⁻¹ * (σ (p.boundaryLinks 3))⁻¹, fun g => ?_⟩
    simp only [phi, plaquetteHolonomy, Function.update_self,
      Function.update_of_ne (ne 1 0 (by decide)), Function.update_of_ne (ne 2 0 (by decide)),
      Function.update_of_ne (ne 3 0 (by decide))]
    rw [reTr_cyc0, reTr_mul_val]
  have h1 : ∃ M : SU 3, ∀ g, phi σ (p.boundaryLinks 1) p g = (g.val * M.val).trace.re := by
    refine ⟨(σ (p.boundaryLinks 2))⁻¹ * (σ (p.boundaryLinks 3))⁻¹ * σ (p.boundaryLinks 0), fun g => ?_⟩
    simp only [phi, plaquetteHolonomy, Function.update_self,
      Function.update_of_ne (ne 0 1 (by decide)), Function.update_of_ne (ne 2 1 (by decide)),
      Function.update_of_ne (ne 3 1 (by decide))]
    rw [reTr_cyc1, reTr_mul_val]
  have h2 : ∃ M : SU 3, ∀ g, phi σ (p.boundaryLinks 2) p g = (g.val * M.val).trace.re := by
    refine ⟨(σ (p.boundaryLinks 1))⁻¹ * (σ (p.boundaryLinks 0))⁻¹ * σ (p.boundaryLinks 3), fun g => ?_⟩
    simp only [phi, plaquetteHolonomy, Function.update_self,
      Function.update_of_ne (ne 0 2 (by decide)), Function.update_of_ne (ne 1 2 (by decide)),
      Function.update_of_ne (ne 3 2 (by decide))]
    rw [reTr_cyc2, reTr_mul_val]
  have h3 : ∃ M : SU 3, ∀ g, phi σ (p.boundaryLinks 3) p g = (g.val * M.val).trace.re := by
    refine ⟨σ (p.boundaryLinks 2) * (σ (p.boundaryLinks 1))⁻¹ * (σ (p.boundaryLinks 0))⁻¹, fun g => ?_⟩
    simp only [phi, plaquetteHolonomy, Function.update_self,
      Function.update_of_ne (ne 0 3 (by decide)), Function.update_of_ne (ne 1 3 (by decide)),
      Function.update_of_ne (ne 2 3 (by decide))]
    rw [reTr_cyc3, reTr_mul_val]
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  fin_cases i
  exacts [h0, h1, h2, h3]

/-- Plaquettes not through `x` do not depend on `g`. -/
lemma phi_form_not_mem [DecidableEq (LatticeLink d N)]
    (σ : GaugeConnection (SU 3) d N) (x : LatticeLink d N) (p : LatticePlaquette d N)
    (hx : x ∉ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks) (g : SU 3) :
    phi σ x p g = gaugeReTr (SU 3) 3 (plaquetteHolonomy σ p) := by
  unfold phi; congr 1
  refine hol_congr p fun i => ?_
  have : p.boundaryLinks i ≠ x := fun h => hx (Finset.mem_image.mpr ⟨i, by simp, h⟩)
  exact Function.update_of_ne this _ _

lemma phi_cont [DecidableEq (LatticeLink d N)] (hN : 1 < N)
    (σ : GaugeConnection (SU 3) d N) (x : LatticeLink d N) (p : LatticePlaquette d N) :
    Continuous (phi σ x p) := by
  by_cases hx : x ∈ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks
  · obtain ⟨M, hM⟩ := phi_form_mem hN σ x p hx
    rw [show phi σ x p = fun g => (g.val * M.val).trace.re from funext hM]
    exact Complex.continuous_re.comp (SU3Haar.continuous_trace_mul M.val)
  · rw [show phi σ x p = fun _ => gaugeReTr (SU 3) 3 (plaquetteHolonomy σ p) from
      funext (phi_form_not_mem σ x p hx)]
    exact continuous_const

lemma haarG_eq : haarG (SU 3) = suHaar 3 := rfl

lemma phi_integral_mem [DecidableEq (LatticeLink d N)] (hN : 1 < N)
    (σ : GaugeConnection (SU 3) d N) (x : LatticeLink d N) (p : LatticePlaquette d N)
    (hx : x ∈ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks) :
    ∫ g, phi σ x p g ∂haarG (SU 3) = 0 := by
  obtain ⟨M, hM⟩ := phi_form_mem hN σ x p hx
  simp_rw [hM]; rw [haarG_eq]; exact SU3Haar.su3_haar_reTr_mean M.val

lemma phi_sub_integral_le [DecidableEq (LatticeLink d N)] (hN : 1 < N)
    (σ : GaugeConnection (SU 3) d N) (x : LatticeLink d N) (p : LatticePlaquette d N)
    (g : SU 3) :
    phi σ x p g - ∫ g, phi σ x p g ∂haarG (SU 3) ≤
      if x ∈ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks then 3 else 0 := by
  split_ifs with hx
  · rw [phi_integral_mem hN σ x p hx, sub_zero]
    have := specialUnitaryGroup_gaugeReTr_le 3
      (plaquetteHolonomy (Function.update σ x g : GaugeConnection (SU 3) d N) p)
    unfold phi; exact_mod_cast this
  · simp_rw [phi_form_not_mem σ x p hx]
    rw [integral_const]; simp

/-! ### The single-link log-density -/

variable [Fintype (LatticeLink d N)] [DecidableEq (LatticeLink d N)]

/-- Log-density of the single-link conditional law at `x`. -/
def Fs (β : ℝ) (plaq : Finset (LatticePlaquette d N)) (σ : GaugeConnection (SU 3) d N)
    (x : LatticeLink d N) (g : SU 3) : ℝ :=
  -wilsonAction (SU 3) 3 d N β (Function.update σ x g : GaugeConnection (SU 3) d N) plaq

lemma Fs_eq (β : ℝ) (plaq : Finset (LatticePlaquette d N)) (σ : GaugeConnection (SU 3) d N)
    (x : LatticeLink d N) (g : SU 3) :
    Fs β plaq σ x g = β * ∑ p ∈ plaq, phi σ x p g - 3 * β * plaq.card := by
  unfold Fs wilsonAction wilsonPlaquetteCost phi
  rw [Finset.mul_sum]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  push_cast; ring

lemma Fs_cont (hN : 1 < N) (β : ℝ) (plaq : Finset (LatticePlaquette d N))
    (σ : GaugeConnection (SU 3) d N) (x : LatticeLink d N) :
    Continuous (Fs β plaq σ x) := by
  rw [show Fs β plaq σ x = fun g => β * ∑ p ∈ plaq, phi σ x p g - 3 * β * plaq.card from
    funext (Fs_eq β plaq σ x)]
  exact (continuous_const.mul (continuous_finsetSum _ fun p _ => phi_cont hN σ x p)).sub
    continuous_const

lemma Fs_integral (hN : 1 < N) (β : ℝ) (plaq : Finset (LatticePlaquette d N))
    (σ : GaugeConnection (SU 3) d N) (x : LatticeLink d N) :
    ∫ g, Fs β plaq σ x g ∂haarG (SU 3) =
      β * ∑ p ∈ plaq, ∫ g, phi σ x p g ∂haarG (SU 3) - 3 * β * plaq.card := by
  simp_rw [Fs_eq]
  have hi : ∀ p ∈ plaq, Integrable (phi σ x p) (haarG (SU 3)) :=
    fun p _ => TiltBound.cint _ (phi_cont hN σ x p)
  rw [integral_sub ((integrable_finsetSum _ hi).const_mul β) (integrable_const _),
    integral_const_mul, integral_finsetSum _ hi, integral_const]
  simp

/-- Oscillation of `Fs` above its mean. -/
lemma Fs_le (hN : 1 < N) (β : ℝ) (hβ : 0 ≤ β) (plaq : Finset (LatticePlaquette d N))
    (σ : GaugeConnection (SU 3) d N) (x : LatticeLink d N) (g : SU 3) :
    Fs β plaq σ x g ≤ ∫ g, Fs β plaq σ x g ∂haarG (SU 3) +
      3 * β * (maxPlaquettesPerLink' d : ℝ) := by
  rw [Fs_integral hN, Fs_eq]
  have hsum : ∑ p ∈ plaq, phi σ x p g - ∑ p ∈ plaq, ∫ g, phi σ x p g ∂haarG (SU 3) ≤
      3 * (maxPlaquettesPerLink' d : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun p _ => phi_sub_integral_le hN σ x p g).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc : (plaq.filter (fun p =>
        x ∈ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks)).card ≤
        maxPlaquettesPerLink' d := by convert plaquettes_per_link_le' x plaq
    have hc' : ((plaq.filter (fun p =>
        x ∈ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks)).card : ℝ) ≤
        (maxPlaquettesPerLink' d : ℝ) := by exact_mod_cast hc
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hsum hβ]

/-! ### Single-site reduction of the conditional law -/

lemma glue_single (σ : GaugeConnection (SU 3) d N) (x : LatticeLink d N)
    (u : LatticeLink d N → SU 3) :
    gluedConfig (SU 3) d N ({x} : Finset _) u σ =
      (Function.update σ x (u x) : GaugeConnection (SU 3) d N) := by
  funext e
  by_cases he : e = x
  · subst he; simp [gluedConfig]
  · simp [gluedConfig, he, Function.update_of_ne he]

lemma condP_eq (β : ℝ) (plaq : Finset (LatticePlaquette d N))
    (hN : 1 < N)
    (hw_meas : Measurable fun U => boltzmannWeight (SU 3) 3 d N β U plaq)
    (σ : GaugeConnection (SU 3) d N) (x : LatticeLink d N)
    (hZ : 0 < gibbsConditionalZ (SU 3) 3 d N plaq β ({x} : Finset _) σ)
    (hint : Integrable (fun uΛ : LatticeLink d N → SU 3 =>
        gibbsConditionalWeight (SU 3) 3 d N plaq β ({x} : Finset _) σ uΛ)
      (Measure.pi (fun _ : LatticeLink d N => haarG (SU 3))))
    (B : Set (SU 3)) (hB : MeasurableSet B) :
    (gibbsCondMeasure (SU 3) 3 d N plaq β ({x} : Finset _) σ
        ((fun U : GaugeConnection (SU 3) d N => U x) ⁻¹' B)).toReal =
      (∫ g, B.indicator (fun g => Real.exp (Fs β plaq σ x g)) g ∂haarG (SU 3)) /
        ∫ g, Real.exp (Fs β plaq σ x g) ∂haarG (SU 3) := by
  rw [gibbsCondMeasure_apply_toReal (SU 3) 3 d N plaq β hw_meas ({x} : Finset _) σ hZ hint
    ((fun U : GaugeConnection (SU 3) d N => U x) ⁻¹' B) ((measurable_pi_apply x) hB)]
  have hFm : Measurable (Fs β plaq σ x) := (Fs_cont hN β plaq σ x).measurable
  congr 1
  · have hpt : ∀ u : LatticeLink d N → SU 3,
        ((fun U : GaugeConnection (SU 3) d N => U x) ⁻¹' B).indicator
          (fun U => boltzmannWeight (SU 3) 3 d N β U plaq) (gluedConfig (SU 3) d N {x} u σ) =
        B.indicator (fun g => Real.exp (Fs β plaq σ x g)) (u x) := by
      intro u
      rw [glue_single]
      by_cases hu : u x ∈ B
      · rw [Set.indicator_of_mem (by simpa using hu), Set.indicator_of_mem hu]
        rfl
      · rw [Set.indicator_of_notMem (by simpa using hu), Set.indicator_of_notMem hu]
    simp_rw [hpt]
    unfold productHaar
    exact integral_comp_eval (μ := fun _ : LatticeLink d N => haarG (SU 3)) (i := x)
      ((hFm.exp.indicator hB).aestronglyMeasurable)
  · unfold gibbsConditionalZ gibbsConditionalWeight
    have hpt : ∀ u : LatticeLink d N → SU 3,
        boltzmannWeight (SU 3) 3 d N β (gluedConfig (SU 3) d N {x} u σ) plaq =
          Real.exp (Fs β plaq σ x (u x)) := by
      intro u; rw [glue_single]; rfl
    simp_rw [hpt]
    exact integral_comp_eval (μ := fun _ : LatticeLink d N => haarG (SU 3)) (i := x)
      (f := fun g => Real.exp (Fs β plaq σ x g)) (hFm.exp.aestronglyMeasurable)

/-! ### The boundary change at `y` -/

/-- The shared plaquettes of `x` and `y`. -/
def shared (plaq : Finset (LatticePlaquette d N)) (x y : LatticeLink d N) :
    Finset (LatticePlaquette d N) :=
  plaq.filter (fun p =>
    x ∈ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks ∧
    y ∈ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks)

/-- The part of `Fτ - Fσ` that depends on `g`. -/
def Yd (β : ℝ) (plaq : Finset (LatticePlaquette d N)) (σ τ : GaugeConnection (SU 3) d N)
    (x y : LatticeLink d N) (g : SU 3) : ℝ :=
  β * ∑ p ∈ shared plaq x y, (phi τ x p g - phi σ x p g)

lemma Yd_cont (hN : 1 < N) (β : ℝ) (plaq : Finset (LatticePlaquette d N))
    (σ τ : GaugeConnection (SU 3) d N) (x y : LatticeLink d N) :
    Continuous (Yd β plaq σ τ x y) :=
  continuous_const.mul (continuous_finsetSum _ fun p _ =>
    (phi_cont hN τ x p).sub (phi_cont hN σ x p))

lemma phi_agree (σ τ : GaugeConnection (SU 3) d N) (x y : LatticeLink d N) (hxy : x ≠ y)
    (h_diff : ∀ z, z ≠ y → σ z = τ z) (p : LatticePlaquette d N)
    (hy : y ∉ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks) (g : SU 3) :
    phi τ x p g = phi σ x p g := by
  unfold phi; congr 1
  refine hol_congr p fun i => ?_
  have hi : p.boundaryLinks i ≠ y := fun h => hy (Finset.mem_image.mpr ⟨i, by simp, h⟩)
  by_cases hix : p.boundaryLinks i = x
  · rw [hix]; simp
  · rw [Function.update_of_ne hix, Function.update_of_ne hix, h_diff _ hi]

lemma Fs_shift (hN : 1 < N) (β : ℝ) (plaq : Finset (LatticePlaquette d N))
    (σ τ : GaugeConnection (SU 3) d N) (x y : LatticeLink d N) (hxy : x ≠ y)
    (h_diff : ∀ z, z ≠ y → σ z = τ z) (g g' : SU 3) :
    Fs β plaq τ x g - Fs β plaq σ x g - Yd β plaq σ τ x y g =
      Fs β plaq τ x g' - Fs β plaq σ x g' - Yd β plaq σ τ x y g' := by
  have key : ∀ h : SU 3, Fs β plaq τ x h - Fs β plaq σ x h - Yd β plaq σ τ x y h =
      β * ∑ p ∈ plaq.filter (fun p => ¬ (x ∈ (Finset.univ : Finset (Fin 4)).image
          p.boundaryLinks ∧ y ∈ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks)),
        (phi τ x p h - phi σ x p h) := by
    intro h
    rw [Fs_eq, Fs_eq, Yd, shared]
    have := Finset.sum_filter_add_sum_filter_not plaq (fun p =>
      x ∈ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks ∧
      y ∈ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks)
      (fun p => phi τ x p h - phi σ x p h)
    have h2 : ∑ p ∈ plaq, phi τ x p h - ∑ p ∈ plaq, phi σ x p h =
        ∑ p ∈ plaq, (phi τ x p h - phi σ x p h) := by rw [Finset.sum_sub_distrib]
    linear_combination β * h2 - β * this
  rw [key g, key g']
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => ?_)
  have hp' := (Finset.mem_filter.mp hp).2
  by_cases hx : x ∈ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks
  · have hy : y ∉ (Finset.univ : Finset (Fin 4)).image p.boundaryLinks := fun hy => hp' ⟨hx, hy⟩
    rw [phi_agree σ τ x y hxy h_diff p hy g, phi_agree σ τ x y hxy h_diff p hy g']
    simp
  · rw [phi_form_not_mem τ x p hx g, phi_form_not_mem σ x p hx g,
      phi_form_not_mem τ x p hx g', phi_form_not_mem σ x p hx g']

lemma Yd_sq (hN : 2 < N) (β : ℝ) (plaq : Finset (LatticePlaquette d N))
    (σ τ : GaugeConnection (SU 3) d N) (x y : LatticeLink d N) (hxy : x ≠ y) :
    ∫ g, Yd β plaq σ τ x y g ^ 2 ∂haarG (SU 3) ≤ 3 / 2 * β ^ 2 := by
  have hN1 : 1 < N := by omega
  have hcard : (shared plaq x y).card ≤ 1 := by
    unfold shared; convert shared_plaquettes_le_one hN x y hxy plaq
  rcases Finset.eq_empty_or_nonempty (shared plaq x y) with hS | ⟨p, hp⟩
  · simp only [Yd, hS, Finset.sum_empty, mul_zero]
    simp; positivity
  · have hS : shared plaq x y = {p} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hp, fun q hq => Finset.card_le_one.1 hcard q hq p hp⟩
    have hx := ((Finset.mem_filter.mp hp).2).1
    obtain ⟨Mτ, hMτ⟩ := phi_form_mem hN1 τ x p hx
    obtain ⟨Mσ, hMσ⟩ := phi_form_mem hN1 σ x p hx
    have hY : ∀ g, Yd β plaq σ τ x y g ^ 2 =
        β ^ 2 * ((g.val * (Mτ.val - Mσ.val)).trace.re) ^ 2 := by
      intro g
      rw [Yd, hS, Finset.sum_singleton, hMτ, hMσ, Matrix.mul_sub, Matrix.trace_sub,
        Complex.sub_re]
      ring
    simp_rw [hY]
    rw [integral_const_mul, haarG_eq, SU3Haar.su3_haar_reTr_sq]
    have h9 := SU3Haar.su3_frob_sub_le_nine Mσ Mτ
    have hb : 0 ≤ β ^ 2 := sq_nonneg β
    nlinarith

/-! ### The averaged influence bound -/

/-- The averaged single-link influence bound. -/
def avgBound (d : ℕ) (β : ℝ) : ℝ :=
  Real.sqrt (Real.exp (3 * β * (maxPlaquettesPerLink' d : ℝ)) * (3 / 2 * β ^ 2)) / 2

lemma tilt_zero (μ : Measure (SU 3)) (F Y : SU 3 → ℝ) (B : Set (SU 3)) :
    TiltBound.tiltP μ F Y B 0 =
      (∫ g, B.indicator (fun g => Real.exp (F g)) g ∂μ) / ∫ g, Real.exp (F g) ∂μ := by
  simp only [TiltBound.tiltP, zero_mul, add_zero]

lemma tilt_one (μ : Measure (SU 3)) (F Y F' : SU 3 → ℝ) (C : ℝ)
    (hF' : ∀ g, F' g = F g + Y g + C) (B : Set (SU 3)) :
    TiltBound.tiltP μ F Y B 1 =
      (∫ g, B.indicator (fun g => Real.exp (F' g)) g ∂μ) / ∫ g, Real.exp (F' g) ∂μ := by
  have he : ∀ g, Real.exp (F' g) = Real.exp (F g + 1 * Y g) * Real.exp C := by
    intro g; rw [hF', ← Real.exp_add]; ring_nf
  have hi : ∀ g, B.indicator (fun g => Real.exp (F' g)) g =
      B.indicator (fun g => Real.exp (F g + 1 * Y g)) g * Real.exp C := by
    intro g
    by_cases hg : g ∈ B
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, he]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul]
  simp_rw [hi, he]
  rw [integral_mul_const, integral_mul_const, TiltBound.tiltP,
    mul_div_mul_right _ _ (Real.exp_pos C).ne']

theorem su3_influence_le (hN : 2 < N) (plaq : Finset (LatticePlaquette d N))
    (β : ℝ) (hβ : 0 < β)
    (hZ_pos : ∀ (Λ : Finset (LatticeLink d N)) (σ : GaugeConnection (SU 3) d N),
      0 < gibbsConditionalZ (SU 3) 3 d N plaq β Λ σ)
    (hw_meas : Measurable
        (fun U : GaugeConnection (SU 3) d N => boltzmannWeight (SU 3) 3 d N β U plaq))
    (hw_integrable : ∀ (Λ : Finset (LatticeLink d N)) (σ : GaugeConnection (SU 3) d N),
        Integrable (fun uΛ : LatticeLink d N → SU 3 =>
            gibbsConditionalWeight (SU 3) 3 d N plaq β Λ σ uΛ)
          (Measure.pi (fun _ : LatticeLink d N => haarG (SU 3))))
    (hmeas_condDist : ∀ (Λ : Finset (LatticeLink d N))
        (A : Set (GaugeConnection (SU 3) d N)), MeasurableSet A →
        Measurable (fun σ : GaugeConnection (SU 3) d N =>
          (gibbsCondMeasure (SU 3) 3 d N plaq β Λ σ A).toReal))
    (x y : LatticeLink d N) (hxy : x ≠ y) :
    influenceCoeff (ymGibbsSpec (SU 3) 3 d N plaq β hZ_pos hw_meas hw_integrable
      hmeas_condDist) x y ≤ avgBound d β := by
  have hN1 : 1 < N := by omega
  apply influenceCoeff_le_of_cylinder_sub_bound _ x y _ (by unfold avgBound; positivity)
  intro σ τ h_diff B hB
  show (gibbsCondMeasure (SU 3) 3 d N plaq β ({x} : Finset _) τ
        ((fun U : GaugeConnection (SU 3) d N => U x) ⁻¹' B)).toReal -
      (gibbsCondMeasure (SU 3) 3 d N plaq β ({x} : Finset _) σ
        ((fun U : GaugeConnection (SU 3) d N => U x) ⁻¹' B)).toReal ≤ avgBound d β
  rw [condP_eq β plaq hN1 hw_meas τ x (hZ_pos _ τ) (hw_integrable _ τ) B hB,
    condP_eq β plaq hN1 hw_meas σ x (hZ_pos _ σ) (hw_integrable _ σ) B hB]
  set Fσ := Fs β plaq σ x
  set Fτ := Fs β plaq τ x
  set Y := Yd β plaq σ τ x y
  set C := Fτ 1 - Fσ 1 - Y 1
  have hFτ : ∀ g, Fτ g = Fσ g + Y g + C := by
    intro g; have := Fs_shift hN1 β plaq σ τ x y hxy h_diff g 1; simp only [C]; linarith
  have hYc := Yd_cont hN1 β plaq σ τ x y
  obtain ⟨cY, hcY⟩ := isCompact_univ.exists_bound_of_continuousOn hYc.continuousOn
  have hFσc := Fs_cont hN1 β plaq σ x
  have hFτc := Fs_cont hN1 β plaq τ x
  have hFYK : ∀ g, Fσ g + Y g ≤ ∫ g, (Fσ g + Y g) ∂haarG (SU 3) +
      3 * β * (maxPlaquettesPerLink' d : ℝ) := by
    intro g
    have hfun : (fun g => Fσ g + Y g) = fun g => Fτ g - C := by
      funext g; rw [hFτ]; ring
    rw [hfun, integral_sub (TiltBound.cint _ hFτc) (integrable_const _), integral_const]
    have h1 : Fτ g ≤ ∫ g, Fτ g ∂haarG (SU 3) + 3 * β * (maxPlaquettesPerLink' d : ℝ) :=
      Fs_le hN1 β hβ.le plaq τ x g
    simp only [probReal_univ, one_smul]
    linarith [hFτ g]
  have hb := TiltBound.tilt_bound (haarG (SU 3)) Fσ Y hFσc hYc cY
    (fun g => by simpa [Real.norm_eq_abs] using hcY g (Set.mem_univ g))
    (3 * β * (maxPlaquettesPerLink' d : ℝ)) (3 / 2 * β ^ 2) (by positivity)
    (Fs_le hN1 β hβ.le plaq σ x) hFYK (Yd_sq hN β plaq σ τ x y hxy) B hB
  rw [tilt_zero, tilt_one _ Fσ Y Fτ C hFτ] at hb
  exact (le_abs_self _).trans hb

/-! ### Mass gap -/

end SU3Averaged

open SU3Averaged

/-- Algebraic decay of the SU(3) plaquette correlation with the averaged
single-link bound: `avgBound d β ≤ influenceBound 3 βe` and `α(βe) < 1`. -/
theorem su3_decay_averaged
    (d N : ℕ) (hd : 2 ≤ d) (hN : 2 < N) [NeZero N]
    [Fintype (LatticeLink d N)] [DecidableEq (LatticeLink d N)]
    (β : ℝ) (hβ : 0 < β)
    (βe : ℝ) (hβe : 0 ≤ βe) (hIB : avgBound d β ≤ influenceBound 3 βe)
    (hα : dobrushinAlpha 3 d βe < 1)
    (plaq : Finset (LatticePlaquette d N))
    (p q : LatticePlaquette d N) :
    |connected2pt (SU 3) 3 d N β plaq
        (plaqObs (SU 3) 3 d N p) (plaqObs (SU 3) 3 d N q)| ≤
      32 * ((3 : ℕ) : ℝ) ^ 2 / (1 - dobrushinAlpha 3 d βe) *
        (dobrushinAlpha 3 d βe) ^ ((latticePlaquetteDist d N p q - 1) / 2) := by
  haveI : Inhabited (SU 3) := ⟨1⟩
  have hstrong :=
    ym_mass_gap_strong_coupling_of_influence
      (G := SU 3) (n := 3) (d := d) (N := N)
      hd (by norm_num) hN β hβ.le βe hβe hα
      (specialUnitaryGroup_gaugeReTr_neg_le 3)
      (specialUnitaryGroup_gaugeReTr_le 3)
      plaq p q
      (fun Λ_pos hw_meas hw_int hmeas_cd x y hxy =>
        (su3_influence_le hN plaq β hβ Λ_pos hw_meas hw_int hmeas_cd x y hxy).trans hIB)
      (specialUnitaryGroup_rep_continuous 3)
      (fun x y : LatticeLink d N => linkGraphDist d N x y)
      (fun x => linkGraphDist_self d N x)
      (fun x y z => linkGraphDist_triangle d N hd hN x y z)
      (linkGraphDist_support (G := SU 3) (n := 3) (d := d) (N := N) plaq β βe)
  have hsum :
      ∑ x ∈ ((Finset.univ : Finset (Fin 4)).image (LatticePlaquette.boundaryLinks p)),
        ∑ y ∈ ((Finset.univ : Finset (Fin 4)).image (LatticePlaquette.boundaryLinks q)),
          (dobrushinAlpha 3 d βe) ^ linkGraphDist d N y x / (1 - dobrushinAlpha 3 d βe)
        ≤ 16 * ((dobrushinAlpha 3 d βe) ^ ((latticePlaquetteDist d N p q - 1) / 2) /
              (1 - dobrushinAlpha 3 d βe)) := by
    simpa [LatticePlaquette.boundaryLinkFinset] using
      (boundary_sum_bound 3 d N hd hN βe hβe hα p q)
  have hcoef_nonneg : 0 ≤ 2 * ((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) := by positivity
  have hbound := hstrong.trans (mul_le_mul_of_nonneg_left hsum hcoef_nonneg)
  have harith :
      2 * ((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) *
          (16 * ((dobrushinAlpha 3 d βe) ^ ((latticePlaquetteDist d N p q - 1) / 2) /
              (1 - dobrushinAlpha 3 d βe))) =
        32 * ((3 : ℕ) : ℝ) ^ 2 / (1 - dobrushinAlpha 3 d βe) *
          (dobrushinAlpha 3 d βe) ^ ((latticePlaquetteDist d N p q - 1) / 2) := by
    ring
  exact hbound.trans_eq harith

lemma avgBound_four (β : ℝ) :
    avgBound 4 β = Real.sqrt (Real.exp (18 * β) * (3 / 2 * β ^ 2)) / 2 := by
  unfold avgBound; norm_num [maxPlaquettesPerLink']; ring_nf

/-- **SU(3) lattice Yang–Mills mass gap at strong coupling in four dimensions,
averaged single-link bound.** For Wilson's action with Haar measure on SU(3) on
(ℤ/Nℤ)⁴, N ≥ 3, and `0 < β` with `1083 β² e^{18β} < 8` (this holds for
`β < 1/19`, see `su3_mass_gap_4d_of_lt_19`), the connected plaquette–plaquette
correlation decays exponentially in the L¹ plaquette distance, at a rate
`m > 0` independent of `N` and of the plaquette set. -/
theorem su3_mass_gap_4d_averaged (β : ℝ) (hβ_pos : 0 < β)
    (hβ_small : 1083 * β ^ 2 * Real.exp (18 * β) < 8) :
    ∃ m : ℝ, 0 < m ∧ ∃ C : ℝ, ∀ (N : ℕ) [NeZero N] (hN : 2 < N)
      [Fintype (LatticeLink 4 N)] [DecidableEq (LatticeLink 4 N)]
      (plaq : Finset (LatticePlaquette 4 N)) (p q : LatticePlaquette 4 N),
      |connected2pt (SU 3) 3 4 N β plaq
          (plaqObs (SU 3) 3 4 N p) (plaqObs (SU 3) 3 4 N q)| ≤
        C * Real.exp (-m * ↑(latticePlaquetteDist 4 N p q)) := by
  set b : ℝ := avgBound 4 β with hb_def
  have hb_val := avgBound_four β
  have hb_pos : 0 < b := by rw [hb_def, hb_val]; positivity
  have hb19 : 19 * b < 1 := by
    rw [hb_def, hb_val]
    have hlt : Real.exp (18 * β) * (3 / 2 * β ^ 2) < (2 / 19) ^ 2 := by nlinarith
    have := Real.sqrt_lt_sqrt (by positivity) hlt
    rw [Real.sqrt_sq (by norm_num)] at this
    linarith
  have hb1 : 1 - b > 0 := by linarith
  set βe : ℝ := -Real.log (1 - b) / 12 with hβe_def
  have hβe_pos : 0 < βe :=
    div_pos (neg_pos.mpr (Real.log_neg hb1 (by linarith))) (by norm_num)
  have hIB : influenceBound 3 βe = b := by
    unfold influenceBound
    rw [show -4 * ((3 : ℕ) : ℝ) * βe = Real.log (1 - b) by rw [hβe_def]; push_cast; ring,
      Real.exp_log hb1]
    ring
  set α : ℝ := dobrushinAlpha 3 4 βe with hα_def
  have hα_val : α = 19 * b := by
    rw [hα_def]; unfold dobrushinAlpha; rw [hIB, su3_4d_neighbors]
  have hα_pos : 0 < α := su_dobrushinAlpha_pos 3 4 (by norm_num) (by norm_num) βe hβe_pos
  have hα_lt : α < 1 := by rw [hα_val]; exact hb19
  refine ⟨(-Real.log α) / 2, div_pos (neg_pos.mpr (Real.log_neg hα_pos hα_lt)) (by norm_num),
    32 * ((3 : ℕ) : ℝ) ^ 2 / (α * (1 - α)), ?_⟩
  intro N _ hN _ _ plaq p q
  have hK := su3_decay_averaged 4 N (by norm_num) hN β hβ_pos βe hβe_pos.le
    (by rw [hIB]) hα_lt plaq p q
  have hden_pos : 0 < 1 - α := by linarith
  have hC_nonneg : 0 ≤ 32 * ((3 : ℕ) : ℝ) ^ 2 / (1 - α) := by positivity
  have hpow := su_pow_floor_le_exp_rate hα_pos hα_lt (latticePlaquetteDist 4 N p q)
  refine hK.trans ?_
  calc 32 * ((3 : ℕ) : ℝ) ^ 2 / (1 - α) * α ^ ((latticePlaquetteDist 4 N p q - 1) / 2)
      ≤ 32 * ((3 : ℕ) : ℝ) ^ 2 / (1 - α) *
          (α⁻¹ * Real.exp (-((-Real.log α) / 2) * ↑(latticePlaquetteDist 4 N p q))) :=
        mul_le_mul_of_nonneg_left hpow hC_nonneg
    _ = 32 * ((3 : ℕ) : ℝ) ^ 2 / (α * (1 - α)) *
          Real.exp (-((-Real.log α) / 2) * ↑(latticePlaquetteDist 4 N p q)) := by
        field_simp

/-- `β < 1/19` implies the averaged window condition `1083 β² e^{18β} < 8`. -/
lemma su3_window_of_lt_19 (β : ℝ) (hβ_pos : 0 < β) (hβ_small : β < 1 / 19) :
    1083 * β ^ 2 * Real.exp (18 * β) < 8 := by
  have he1 : Real.exp (18 / 19) * Real.exp (1 / 19) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hlow : 1 / 19 + 1 ≤ Real.exp (1 / 19) := Real.add_one_le_exp _
  have he := Real.exp_one_lt_d9
  have hpos := Real.exp_pos (18 / 19)
  have hE : Real.exp (18 / 19) < 2.6 := by nlinarith
  have hexp : Real.exp (18 * β) < Real.exp (18 / 19) := Real.exp_lt_exp.mpr (by linarith)
  have hsq : β ^ 2 < (1 / 19) ^ 2 := by nlinarith
  have h1 : β ^ 2 * Real.exp (18 * β) < (1 / 19) ^ 2 * 2.6 := by
    have := Real.exp_pos (18 * β)
    nlinarith
  nlinarith

/-- `su3_mass_gap_4d_averaged` with the simple rational window `0 < β < 1/19`. -/
theorem su3_mass_gap_4d_of_lt_19 (β : ℝ) (hβ_pos : 0 < β) (hβ_small : β < 1 / 19) :
    ∃ m : ℝ, 0 < m ∧ ∃ C : ℝ, ∀ (N : ℕ) [NeZero N] (hN : 2 < N)
      [Fintype (LatticeLink 4 N)] [DecidableEq (LatticeLink 4 N)]
      (plaq : Finset (LatticePlaquette 4 N)) (p q : LatticePlaquette 4 N),
      |connected2pt (SU 3) 3 4 N β plaq
          (plaqObs (SU 3) 3 4 N p) (plaqObs (SU 3) 3 4 N q)| ≤
        C * Real.exp (-m * ↑(latticePlaquetteDist 4 N p q)) :=
  su3_mass_gap_4d_averaged β hβ_pos (su3_window_of_lt_19 β hβ_pos hβ_small)

end
