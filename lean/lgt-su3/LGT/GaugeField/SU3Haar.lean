/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.

# First and second Haar moments on SU(3)

For the left-invariant Haar probability measure on SU(3):

* `su3_haar_reTr_mean`  : `∫ Re Tr(g M) = 0`
* `su3_haar_reTr_sq`    : `∫ (Re Tr(g D))² = ‖D‖²_F / 6`
* `su3_frob_sub_le_nine`: `‖X' - X‖²_F ≤ 9` for `X, X' ∈ SU(3)`

The proofs use only left invariance: multiplying by the diagonal matrices
`diag(i, -i, 1)` and `diag(1, i, -i)` kills the off-diagonal moments, and the
cyclic permutation matrix shows that all rows have the same second moments,
which then equal `1/3` by unitarity.
-/

import LGT.GaugeField.SU3Trace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Matrix Complex MeasureTheory

noncomputable section

namespace SU3Haar

/-! ### Integrability -/

lemma integrable_of_continuous {f : SU 3 → ℂ} (hf : Continuous f) :
    Integrable f (suHaar 3) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ x))

lemma integrable_of_continuous_real {f : SU 3 → ℝ} (hf : Continuous f) :
    Integrable f (suHaar 3) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ x))

lemma continuous_entry (i j : Fin 3) : Continuous fun g : SU 3 => g.val i j :=
  (continuous_subtype_val (p := fun A => A ∈ specialUnitaryGroup (Fin 3) ℂ)).matrix_elem i j

/-! ### Special elements -/

lemma diag_mem (v : Fin 3 → ℂ) (hv : ∀ i, star (v i) * v i = 1)
    (hdet : v 0 * v 1 * v 2 = 1) :
    diagonal v ∈ specialUnitaryGroup (Fin 3) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal]
    rw [show (fun i => (star v) i * v i) = fun _ => (1 : ℂ) from funext hv]
    exact diagonal_one
  · rw [det_diagonal, Fin.prod_univ_three]; exact hdet

def vA : Fin 3 → ℂ := ![I, -I, 1]
def vB : Fin 3 → ℂ := ![1, I, -I]

lemma vA_mem : diagonal vA ∈ specialUnitaryGroup (Fin 3) ℂ :=
  diag_mem vA (fun i => by fin_cases i <;> simp [vA]) (by simp [vA])

lemma vB_mem : diagonal vB ∈ specialUnitaryGroup (Fin 3) ℂ :=
  diag_mem vB (fun i => by fin_cases i <;> simp [vB]) (by simp [vB])

/-- Cyclic row shift. -/
def Pm : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

lemma Pm_mem : Pm ∈ specialUnitaryGroup (Fin 3) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply]
  · simp [Pm, Matrix.det_fin_three]

lemma Pm_mul_apply (M : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) :
    (Pm * M) 0 j = M 1 j ∧ (Pm * M) 1 j = M 2 j ∧ (Pm * M) 2 j = M 0 j := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Pm, Matrix.mul_apply, Fin.sum_univ_three]

/-! ### Left invariance -/

lemma coe_mul' (x y : SU 3) : (x * y).val = x.val * y.val := rfl

lemma integral_left (h : SU 3) (f : SU 3 → ℂ) :
    ∫ g, f (h * g) ∂suHaar 3 = ∫ g, f g ∂suHaar 3 :=
  integral_mul_left_eq_self f h

lemma eq_zero_of_mul_eq {k m : ℂ} (hk : k ≠ 1) (h : k * m = m) : m = 0 := by
  have : (k - 1) * m = 0 := by rw [sub_mul, h, one_mul, sub_self]
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd (sub_eq_zero.mp h') hk
  · exact h'

lemma diag_moment1 (v : Fin 3 → ℂ) (hv : diagonal v ∈ specialUnitaryGroup (Fin 3) ℂ)
    (a b : Fin 3) :
    v a * ∫ g, g.val a b ∂suHaar 3 = ∫ g, g.val a b ∂suHaar 3 := by
  have h := integral_left ⟨diagonal v, hv⟩ (fun g => g.val a b)
  conv_rhs => rw [← h]
  rw [← integral_const_mul]
  congr 1; funext g
  rw [coe_mul', diagonal_mul]

lemma diag_moment2 (v : Fin 3 → ℂ) (hv : diagonal v ∈ specialUnitaryGroup (Fin 3) ℂ)
    (a b c e : Fin 3) :
    (v a * v c) * ∫ g, g.val a b * g.val c e ∂suHaar 3 =
      ∫ g, g.val a b * g.val c e ∂suHaar 3 := by
  have h := integral_left ⟨diagonal v, hv⟩ (fun g => g.val a b * g.val c e)
  conv_rhs => rw [← h]
  rw [← integral_const_mul]
  congr 1; funext g
  rw [coe_mul', diagonal_mul, diagonal_mul]; ring

lemma diag_momentc (v : Fin 3 → ℂ) (hv : diagonal v ∈ specialUnitaryGroup (Fin 3) ℂ)
    (a b c e : Fin 3) :
    (v a * starRingEnd ℂ (v c)) * ∫ g, g.val a b * starRingEnd ℂ (g.val c e) ∂suHaar 3 =
      ∫ g, g.val a b * starRingEnd ℂ (g.val c e) ∂suHaar 3 := by
  have h := integral_left ⟨diagonal v, hv⟩
    (fun g => g.val a b * starRingEnd ℂ (g.val c e))
  conv_rhs => rw [← h]
  rw [← integral_const_mul]
  congr 1; funext g
  rw [coe_mul', diagonal_mul, diagonal_mul, map_mul]; ring

/-! ### Moments -/

lemma vAB1 (a : Fin 3) : vA a ≠ 1 ∨ vB a ≠ 1 := by
  fin_cases a <;> simp [vA, vB, Complex.ext_iff] <;> norm_num

lemma vAB2 (a c : Fin 3) : vA a * vA c ≠ 1 ∨ vB a * vB c ≠ 1 := by
  fin_cases a <;> fin_cases c <;> simp [vA, vB, Complex.ext_iff] <;> norm_num

lemma vAc (a c : Fin 3) (h : a ≠ c) : vA a * starRingEnd ℂ (vA c) ≠ 1 := by
  fin_cases a <;> fin_cases c <;> simp [vA, Complex.ext_iff] at h ⊢ <;> norm_num

theorem moment1 (a b : Fin 3) : ∫ g, g.val a b ∂suHaar 3 = 0 := by
  rcases vAB1 a with h | h
  · exact eq_zero_of_mul_eq h (diag_moment1 vA vA_mem a b)
  · exact eq_zero_of_mul_eq h (diag_moment1 vB vB_mem a b)

theorem moment2 (a b c e : Fin 3) : ∫ g, g.val a b * g.val c e ∂suHaar 3 = 0 := by
  rcases vAB2 a c with h | h
  · exact eq_zero_of_mul_eq h (diag_moment2 vA vA_mem a b c e)
  · exact eq_zero_of_mul_eq h (diag_moment2 vB vB_mem a b c e)

theorem momentc_off (a b c e : Fin 3) (hac : a ≠ c) :
    ∫ g, g.val a b * starRingEnd ℂ (g.val c e) ∂suHaar 3 = 0 :=
  eq_zero_of_mul_eq (vAc a c hac) (diag_momentc vA vA_mem a b c e)

lemma row_shift (b e : Fin 3) :
    (∫ g, g.val 0 b * starRingEnd ℂ (g.val 0 e) ∂suHaar 3 =
      ∫ g, g.val 1 b * starRingEnd ℂ (g.val 1 e) ∂suHaar 3) ∧
    (∫ g, g.val 1 b * starRingEnd ℂ (g.val 1 e) ∂suHaar 3 =
      ∫ g, g.val 2 b * starRingEnd ℂ (g.val 2 e) ∂suHaar 3) := by
  have h0 := integral_left ⟨Pm, Pm_mem⟩ (fun g => g.val 0 b * starRingEnd ℂ (g.val 0 e))
  have h1 := integral_left ⟨Pm, Pm_mem⟩ (fun g => g.val 1 b * starRingEnd ℂ (g.val 1 e))
  simp only [] at h0 h1
  refine ⟨?_, ?_⟩
  · rw [← h0]; congr 1; funext g
    rw [coe_mul', (Pm_mul_apply g.val b).1, (Pm_mul_apply g.val e).1]
  · rw [← h1]; congr 1; funext g
    rw [coe_mul', (Pm_mul_apply g.val b).2.1, (Pm_mul_apply g.val e).2.1]

lemma col_orth (g : SU 3) (b e : Fin 3) :
    ∑ a, g.val a b * starRingEnd ℂ (g.val a e) = if e = b then 1 else 0 := by
  have hu : star g.val * g.val = 1 :=
    (mem_unitaryGroup_iff'.mp ((mem_specialUnitaryGroup_iff.mp g.2).1))
  have := congrFun (congrFun hu e) b
  rw [Matrix.mul_apply] at this
  simp only [star_eq_conjTranspose, conjTranspose_apply] at this
  rw [Matrix.one_apply] at this
  rw [← this]; apply Finset.sum_congr rfl; intro a _; simp [mul_comm]

theorem momentc_diag (a b e : Fin 3) :
    ∫ g, g.val a b * starRingEnd ℂ (g.val a e) ∂suHaar 3 =
      if e = b then 1 / 3 else 0 := by
  obtain ⟨h01, h12⟩ := row_shift b e
  have hint : ∀ r : Fin 3, Integrable (fun g : SU 3 => g.val r b * starRingEnd ℂ (g.val r e))
      (suHaar 3) := fun r => integrable_of_continuous
        ((continuous_entry r b).mul (continuous_conj.comp (continuous_entry r e)))
  have hsum : ∑ r : Fin 3, ∫ g, g.val r b * starRingEnd ℂ (g.val r e) ∂suHaar 3 =
      if e = b then 1 else 0 := by
    rw [← integral_finsetSum _ (fun r _ => hint r)]
    simp_rw [col_orth]
    split_ifs <;> simp
  rw [Fin.sum_univ_three, ← h12, ← h01] at hsum
  have h3 : ∫ g, g.val 0 b * starRingEnd ℂ (g.val 0 e) ∂suHaar 3 =
      if e = b then 1 / 3 else 0 := by
    by_cases h : e = b
    · rw [if_pos h] at hsum ⊢; linear_combination hsum / 3
    · rw [if_neg h] at hsum ⊢; linear_combination hsum / 3
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  · exact h3
  · rw [← h01]; exact h3
  · rw [← h12, ← h01]; exact h3

theorem momentc (a b c e : Fin 3) :
    ∫ g, g.val a b * starRingEnd ℂ (g.val c e) ∂suHaar 3 =
      if a = c then (if e = b then 1 / 3 else 0) else 0 := by
  by_cases hac : a = c
  · subst hac; rw [momentc_diag, if_pos rfl]
  · rw [if_neg hac]; exact momentc_off a b c e hac

/-! ### Traces -/

lemma trace_mul_eq (M : Matrix (Fin 3) (Fin 3) ℂ) (g : SU 3) :
    (g.val * M).trace = ∑ a, ∑ b, g.val a b * M b a := by
  simp [Matrix.trace, Matrix.mul_apply]

lemma continuous_trace_mul (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Continuous fun g : SU 3 => (g.val * M).trace := by
  simp_rw [trace_mul_eq]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (continuous_entry a b).mul continuous_const

lemma cont_ec (a b c e : Fin 3) (k : ℂ) :
    Continuous fun g : SU 3 => g.val a b * starRingEnd ℂ (g.val c e) * k :=
  ((continuous_entry a b).mul (continuous_conj.comp (continuous_entry c e))).mul
    continuous_const

lemma cont_ee (a b c e : Fin 3) (k : ℂ) :
    Continuous fun g : SU 3 => g.val a b * g.val c e * k :=
  ((continuous_entry a b).mul (continuous_entry c e)).mul continuous_const

lemma integral_sum3 (f : Fin 3 → SU 3 → ℂ) (hf : ∀ i, Integrable (f i) (suHaar 3)) :
    ∫ g, ∑ i, f i g ∂suHaar 3 = ∑ i, ∫ g, f i g ∂suHaar 3 :=
  integral_finsetSum _ (fun i _ => hf i)

lemma integrable_sum3 (f : Fin 3 → SU 3 → ℂ) (hf : ∀ i, Integrable (f i) (suHaar 3)) :
    Integrable (fun g => ∑ i, f i g) (suHaar 3) :=
  integrable_finsetSum _ (fun i _ => hf i)

theorem su3_haar_trace_mean (M : Matrix (Fin 3) (Fin 3) ℂ) :
    ∫ g, (g.val * M).trace ∂suHaar 3 = 0 := by
  simp_rw [trace_mul_eq]
  rw [integral_sum3 (fun a g => ∑ b, g.val a b * M b a) (fun a => integrable_sum3 _ (fun b =>
    integrable_of_continuous ((continuous_entry a b).mul continuous_const)))]
  apply Finset.sum_eq_zero; intro a _
  rw [integral_sum3 (fun b g => g.val a b * M b a) (fun b =>
    integrable_of_continuous ((continuous_entry a b).mul continuous_const))]
  apply Finset.sum_eq_zero; intro b _
  rw [integral_mul_const, moment1, zero_mul]

lemma integral_re' {f : SU 3 → ℂ} (hf : Continuous f) :
    ∫ g, (f g).re ∂suHaar 3 = (∫ g, f g ∂suHaar 3).re := by
  have h := integral_re (integrable_of_continuous hf)
  simpa only [RCLike.re_to_complex] using h

theorem su3_haar_reTr_mean (M : Matrix (Fin 3) (Fin 3) ℂ) :
    ∫ g, (g.val * M).trace.re ∂suHaar 3 = 0 := by
  rw [integral_re' (continuous_trace_mul M), su3_haar_trace_mean]; rfl

/-- Integral of a 4-fold sum of continuous terms. -/
lemma integral_sum3_4 (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → SU 3 → ℂ)
    (hf : ∀ a b c e, Continuous (f a b c e)) :
    ∫ g, ∑ a, ∑ b, ∑ c, ∑ e, f a b c e g ∂suHaar 3 =
      ∑ a, ∑ b, ∑ c, ∑ e, ∫ g, f a b c e g ∂suHaar 3 := by
  have i4 : ∀ a b c e, Integrable (f a b c e) (suHaar 3) :=
    fun a b c e => integrable_of_continuous (hf a b c e)
  have i3 : ∀ a b c, Integrable (fun g => ∑ e, f a b c e g) (suHaar 3) :=
    fun a b c => integrable_sum3 _ (i4 a b c)
  have i2 : ∀ a b, Integrable (fun g => ∑ c, ∑ e, f a b c e g) (suHaar 3) :=
    fun a b => integrable_sum3 _ (i3 a b)
  have i1 : ∀ a, Integrable (fun g => ∑ b, ∑ c, ∑ e, f a b c e g) (suHaar 3) :=
    fun a => integrable_sum3 _ (i2 a)
  rw [integral_sum3 (fun a g => ∑ b, ∑ c, ∑ e, f a b c e g) i1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_sum3 (fun b g => ∑ c, ∑ e, f a b c e g) (i2 a)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_sum3 (fun c g => ∑ e, f a b c e g) (i3 a b)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_sum3 (fun e g => f a b c e g) (i4 a b c)]

theorem su3_haar_trace_sq (D : Matrix (Fin 3) (Fin 3) ℂ) :
    ∫ g, (g.val * D).trace ^ 2 ∂suHaar 3 = 0 := by
  have hexp : ∀ g : SU 3, (g.val * D).trace ^ 2 =
      ∑ a, ∑ b, ∑ c, ∑ e, g.val a b * g.val c e * (D b a * D e c) := by
    intro g
    rw [trace_mul_eq, sq]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  simp_rw [hexp]
  rw [integral_sum3_4 (fun a b c e g => g.val a b * g.val c e * (D b a * D e c))
    (fun a b c e => cont_ee a b c e _)]
  simp only [integral_mul_const, moment2, zero_mul, Finset.sum_const_zero]

theorem su3_haar_trace_normSq (D : Matrix (Fin 3) (Fin 3) ℂ) :
    ∫ g, (g.val * D).trace * starRingEnd ℂ ((g.val * D).trace) ∂suHaar 3 =
      (∑ a, ∑ b, (Complex.normSq (D a b) : ℂ)) / 3 := by
  have hexp : ∀ g : SU 3, (g.val * D).trace * starRingEnd ℂ ((g.val * D).trace) =
      ∑ a, ∑ b, ∑ c, ∑ e,
        g.val c e * starRingEnd ℂ (g.val a b) * (D e c * starRingEnd ℂ (D b a)) := by
    intro g
    rw [trace_mul_eq]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  simp_rw [hexp]
  rw [integral_sum3_4 (fun a b c e g =>
      g.val c e * starRingEnd ℂ (g.val a b) * (D e c * starRingEnd ℂ (D b a)))
    (fun a b c e => cont_ec c e a b _)]
  simp only [integral_mul_const, momentc]
  simp only [Fin.sum_univ_three, Complex.normSq_eq_conj_mul_self, Complex.ofReal_add]
  simp
  ring

theorem su3_haar_reTr_sq (D : Matrix (Fin 3) (Fin 3) ℂ) :
    ∫ g, ((g.val * D).trace.re) ^ 2 ∂suHaar 3 =
      (∑ a, ∑ b, Complex.normSq (D a b)) / 6 := by
  have hc := continuous_trace_mul D
  have hA : Continuous fun g : SU 3 =>
      (g.val * D).trace * starRingEnd ℂ ((g.val * D).trace) :=
    hc.mul (continuous_conj.comp hc)
  have hB : Continuous fun g : SU 3 => (g.val * D).trace ^ 2 := hc.pow 2
  have hAB : Continuous fun g : SU 3 =>
      ((g.val * D).trace * starRingEnd ℂ ((g.val * D).trace) + (g.val * D).trace ^ 2) / 2 :=
    (hA.add hB).div_const 2
  have hfun : (fun g : SU 3 => ((g.val * D).trace.re) ^ 2) = fun g =>
      (((g.val * D).trace * starRingEnd ℂ ((g.val * D).trace) + (g.val * D).trace ^ 2) / 2).re := by
    funext g
    simp [Complex.div_ofNat_re, sq, Complex.mul_re]
  rw [hfun, integral_re' hAB, integral_div,
    integral_add (integrable_of_continuous hA) (integrable_of_continuous hB),
    su3_haar_trace_normSq, su3_haar_trace_sq, add_zero]
  rw [show (∑ a, ∑ b, (Complex.normSq (D a b) : ℂ)) / 3 / 2 =
      (((∑ a, ∑ b, Complex.normSq (D a b)) / 6 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

/-! ### Frobenius distance between SU(3) elements -/

lemma sum_normSq_eq (M : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ a, ∑ b, Complex.normSq (M a b) = (Mᴴ * M).trace.re := by
  simp only [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diag,
    Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  rw [← Complex.ofReal_re (Complex.normSq _), Complex.normSq_eq_conj_mul_self]; rfl

theorem su3_frob_sub_le_nine (X X' : SU 3) :
    ∑ a, ∑ b, Complex.normSq ((X'.val - X.val) a b) ≤ 9 := by
  rw [sum_normSq_eq]
  have hX : X.valᴴ * X.val = 1 :=
    mem_unitaryGroup_iff'.mp ((mem_specialUnitaryGroup_iff.mp X.2).1)
  have hX' : X'.valᴴ * X'.val = 1 :=
    mem_unitaryGroup_iff'.mp ((mem_specialUnitaryGroup_iff.mp X'.2).1)
  have hexp : (X'.val - X.val)ᴴ * (X'.val - X.val) =
      2 - (X.valᴴ * X'.val)ᴴ - X.valᴴ * X'.val := by
    rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub, hX, hX', conjTranspose_mul,
      conjTranspose_conjTranspose]
    rw [show (2 : Matrix (Fin 3) (Fin 3) ℂ) = 1 + 1 by norm_num]; abel
  rw [hexp, trace_sub, trace_sub, trace_conjTranspose]
  have h2 : (2 : Matrix (Fin 3) (Fin 3) ℂ).trace = 6 := by
    rw [show (2 : Matrix (Fin 3) (Fin 3) ℂ) = (2 : ℂ) • 1 by simp [two_smul, one_add_one_eq_two]]
    simp [Matrix.trace_smul, Matrix.trace_one]; norm_num
  have hge := su3_gaugeReTr_ge (X⁻¹ * X')
  have heq : gaugeReTr (SU 3) 3 (X⁻¹ * X') = (X.valᴴ * X'.val).trace.re := rfl
  rw [heq] at hge
  simp only [Complex.sub_re, h2, star_def, Complex.conj_re]
  norm_num
  linarith

end SU3Haar
