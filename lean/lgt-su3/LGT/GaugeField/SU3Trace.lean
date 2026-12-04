/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.

# The SU(3) trace range

For `g ∈ SU(3)`, `-3/2 ≤ Re Tr g ≤ 3`. The lower bound is sharp
(attained at `diag(1, ω, ω²)`) and is better than the U(3) bound `-3`.

Proof: the eigenvalues `a, b, c` of `g` lie on the unit circle and
`abc = 1`, so `c̄ = ab` and
`3 + 2 Re(a + b + c) = |a + b̄ + 1|² ≥ 0`.
-/

import LGT.GaugeField.SpecialUnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

open Matrix Complex Polynomial

noncomputable section

/-- Every root of the characteristic polynomial of a unitary matrix has modulus one. -/
lemma unitary_charpoly_root_mul_conj {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (hA : star A * A = 1) (r : ℂ) (hr : A.charpoly.IsRoot r) :
    (starRingEnd ℂ) r * r = 1 := by
  have hdet : (scalar (Fin k) r - A).det = 0 := by
    rw [← eval_charpoly]; exact hr
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : A *ᵥ v = r • v := by
    rw [sub_mulVec, sub_eq_zero] at hv
    rw [← hv]; ext i; simp [scalar_apply, mulVec_diagonal]
  have hvv : star v ⬝ᵥ v ≠ 0 := by
    open ComplexOrder in
    intro h; exact hv0 (dotProduct_star_self_eq_zero.mp h)
  have h1 : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    rw [show Aᴴ = star A from rfl, hA, one_mulVec]
  rw [hAv, star_smul, smul_dotProduct, dotProduct_smul, smul_smul] at h1
  have h2 : (star r * r) • (star v ⬝ᵥ v) = (1 : ℂ) • (star v ⬝ᵥ v) := by
    rw [one_smul]; exact h1
  have := smul_left_injective ℂ hvv h2
  simpa using this

/-- Three unit complex numbers with product one have `Re (a + b + c) ≥ -3/2`. -/
lemma re_add_add_ge_of_unit (a b c : ℂ)
    (ha : (starRingEnd ℂ) a * a = 1) (hb : (starRingEnd ℂ) b * b = 1)
    (hc : (starRingEnd ℂ) c * c = 1) (habc : a * b * c = 1) :
    -(3 / 2 : ℝ) ≤ (a + b + c).re := by
  have hcc : (starRingEnd ℂ) c = a * b := by
    calc (starRingEnd ℂ) c = (starRingEnd ℂ) c * (a * b * c) := by rw [habc, mul_one]
      _ = a * b * ((starRingEnd ℂ) c * c) := by ring
      _ = a * b := by rw [hc, mul_one]
  have hcre : c.re = (a * b).re := by
    have := congrArg Complex.re hcc; simpa using this
  have ha' := congrArg Complex.re ha
  have hb' := congrArg Complex.re hb
  simp only [mul_re, conj_re, conj_im, one_re] at ha' hb'
  rw [add_re, add_re, hcre, mul_re]
  nlinarith [sq_nonneg (a.re + b.re + 1), sq_nonneg (a.im - b.im)]

/-- **SU(3) trace lower bound**: `-3/2 ≤ Re Tr g`. -/
theorem su3_gaugeReTr_ge (g : SU 3) : -(3 / 2 : ℝ) ≤ gaugeReTr (SU 3) 3 g := by
  set A : Matrix (Fin 3) (Fin 3) ℂ := g.val
  have hA : star A * A = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp ((Matrix.mem_specialUnitaryGroup_iff).mp g.2).1
  have hdet : A.det = 1 := SU.det_eq_one 3 g
  have hcard : A.charpoly.roots.card = 3 := by
    rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
      charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hcard
  have hroot : ∀ r ∈ A.charpoly.roots, (starRingEnd ℂ) r * r = 1 := fun r hr =>
    unitary_charpoly_root_mul_conj A hA r
      ((mem_roots (charpoly_monic A).ne_zero).mp hr)
  have htr : A.trace = a + b + c := by
    rw [trace_eq_sum_roots_charpoly, habc]; simp [add_assoc]
  have hprod : a * b * c = 1 := by
    rw [← hdet, det_eq_prod_roots_charpoly, habc]; simp [mul_assoc]
  have hgt : gaugeReTr (SU 3) 3 g = (A.trace).re := rfl
  rw [hgt, htr]
  exact re_add_add_ge_of_unit a b c (hroot a (by simp [habc])) (hroot b (by simp [habc]))
    (hroot c (by simp [habc])) hprod

end
