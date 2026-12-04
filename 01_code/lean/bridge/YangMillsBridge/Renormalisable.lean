/-
  DT-YM bridge: the renormalisable Lagrangian of DT's content is the Standard Model's
  (selection rules; the Lovelock analogue for the SM sector)

  Lovelock: in four dimensions the metric field equations of second order are fixed up to
  two constants. Here: given DT's field content per generation (left-handed Weyl fields
  `Q, u^c, d^c, L, e^c`, with the anomaly-fixed hypercharges of `Electroweak.lean`), the
  adopted Higgs doublet `H` (`Y = 1/2`) and renormalisability (mass dimension ≤ 4), the
  non-derivative terms of the Lagrangian are fixed up to their coefficients.

  A monomial with field strengths or derivatives aside is a list of at most two fermion
  fields (indices 0..4 = `Q u d L e`, 5..9 = their conjugates) and `a` copies of `H`, `b` of
  `H†`. Necessary conditions for a gauge- and Lorentz-invariant contraction (`allowed`):
  hypercharge zero, SU(3) triality zero, an even number of SU(2) doublets, and even numbers
  of undotted and dotted spinor indices. We prove (`sm_unique`) that under dimension ≤ 4
  they leave exactly the constant, `|H|²`, `|H|⁴` and the three Yukawa contents `Q u^c H`,
  `Q d^c H†`, `L e^c H†` with their conjugates: no fermion mass term, no odd or charged
  scalar term. Each surviving content has an invariant (SageMath
  `renormalisable_uniqueness.py`, which also counts the flavour structures, the kinetic and
  `F²` terms, and the 19 physical parameters). At dimension 5 the Weinberg content `LLHH`
  passes (`weinberg_allowed`): renormalisability is what excludes it.
  Not claimed here: the derivative and field-strength terms (Sage) or the parameter count.
-/

import YangMillsBridge.Electroweak

set_option autoImplicit false

namespace DTYM.Renormalisable

open DTYM.Electroweak

/-- Six times the hypercharge: `Q u^c d^c L e^c` then their conjugates. -/
def y6 : Fin 10 → ℤ := ![1, -4, 2, -3, 6, -1, 4, -2, 3, -6]
/-- SU(3) triality (triplet 1, antitriplet 2). -/
def tri : Fin 10 → ℕ := ![1, 2, 2, 0, 0, 2, 1, 1, 0, 0]
/-- SU(2) doublet or singlet. -/
def dbl : Fin 10 → ℕ := ![1, 0, 0, 1, 0, 1, 0, 0, 1, 0]
/-- Dotted (right-handed, the conjugates) or undotted spinor. -/
def dotted : Fin 10 → ℕ := ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1]

/-- The hypercharges are the anomaly-free ones of `anomaly_free_three` (lepton values
`−1/2`, `1`; quark values `1/6`, `−2/3`, `1/3`). -/
theorem y6_anomaly_free :
    anSU2 3 ((y6 0 : ℝ) / 6) ((y6 3 : ℝ) / 6) = 0 ∧
      anSU3 ((y6 0 : ℝ) / 6) ((y6 1 : ℝ) / 6) ((y6 2 : ℝ) / 6) = 0 ∧
      anGrav 3 ((y6 0 : ℝ) / 6) ((y6 1 : ℝ) / 6) ((y6 2 : ℝ) / 6) ((y6 3 : ℝ) / 6)
        ((y6 4 : ℝ) / 6) = 0 ∧
      anCubic 3 ((y6 0 : ℝ) / 6) ((y6 1 : ℝ) / 6) ((y6 2 : ℝ) / 6) ((y6 3 : ℝ) / 6)
        ((y6 4 : ℝ) / 6) = 0 := by
  simp [y6, anSU2, anSU3, anGrav, anCubic]
  norm_num

/-- Conjugation negates hypercharge and triality and swaps the spinor type. -/
theorem conj_charges (i : Fin 5) :
    y6 ⟨i + 5, by omega⟩ = -y6 ⟨i, by omega⟩ ∧
      (tri ⟨i + 5, by omega⟩ + tri ⟨i, by omega⟩) % 3 = 0 ∧
      dbl ⟨i + 5, by omega⟩ = dbl ⟨i, by omega⟩ ∧
      dotted ⟨i + 5, by omega⟩ = 1 ∧ dotted ⟨i, by omega⟩ = 0 := by
  fin_cases i <;> decide

/-- Necessary conditions for a gauge- and Lorentz-invariant monomial with fermions `fs`,
`a` Higgs fields (`Y = 1/2`, i.e. `6Y = 3`) and `b` conjugate Higgs fields. -/
def allowed (fs : List (Fin 10)) (a b : ℕ) : Bool :=
  let Y : ℤ := (fs.map y6).sum + 3 * a - 3 * b
  let t := (fs.map tri).sum
  let d := (fs.map dbl).sum + a + b
  let nd := (fs.map dotted).sum
  Y == 0 && t % 3 == 0 && d % 2 == 0 && (fs.length - nd) % 2 == 0 && nd % 2 == 0

/-- **Scalar potential**: with no fermions and dimension ≤ 4, exactly `H^a H†^a`, i.e.
`1`, `|H|²`, `|H|⁴`. -/
theorem scalar_terms : ∀ a b : Fin 5, a.val + b.val ≤ 4 →
    (allowed [] a.val b.val = true ↔ a.val = b.val) := by
  decide

/-- **One fermion**: never (a single spinor index cannot be contracted). -/
theorem one_fermion : ∀ (i : Fin 10) (a b : Fin 3), allowed [i] a.val b.val = false := by
  decide

/-- The Yukawa contents: `Q u^c H`, `Q d^c H†`, `L e^c H†` and their conjugates, as
(fermion, fermion, #H, #H†), in both orders. -/
def yukawa : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 1, 0), (1, 0, 1, 0), (0, 2, 0, 1), (2, 0, 0, 1), (3, 4, 0, 1), (4, 3, 0, 1),
   (5, 6, 0, 1), (6, 5, 0, 1), (5, 7, 1, 0), (7, 5, 1, 0), (8, 9, 1, 0), (9, 8, 1, 0)]

/-- **Two fermions** (dimension 3 or 4, so at most one Higgs field): exactly the Yukawa
contents. In particular no mass term (`a = b = 0`): DT's content is chiral. -/
theorem two_fermions : ∀ (i j : Fin 10) (a b : Fin 2), a.val + b.val ≤ 1 →
    (allowed [i, j] a.val b.val = true ↔ (i.val, j.val, a.val, b.val) ∈ yukawa) := by
  decide

/-- **No fermion mass term**, Dirac or Majorana. -/
theorem no_mass_term (i j : Fin 10) : allowed [i, j] 0 0 = false := by
  have h := two_fermions i j 0 0 (by decide)
  revert h; revert i j; decide

/-- **The renormalisable Lagrangian's field contents are the Standard Model's.** Any
monomial of mass dimension ≤ 4 (`3/2` per fermion, `1` per Higgs field) passing the
invariance conditions is the constant, `|H|²`, `|H|⁴` or a Yukawa content. -/
theorem sm_unique (fs : List (Fin 10)) (a b : ℕ) (hdim : 3 * fs.length + 2 * (a + b) ≤ 8) :
    allowed fs a b = true ↔
      (fs = [] ∧ a = b) ∨ ∃ i j : Fin 10, fs = [i, j] ∧ (i.val, j.val, a, b) ∈ yukawa := by
  rcases fs with _ | ⟨i, _ | ⟨j, _ | ⟨k, t⟩⟩⟩
  · have := scalar_terms ⟨a, by simp at hdim; omega⟩ ⟨b, by simp at hdim; omega⟩
      (by simp at hdim ⊢; omega)
    simp only at this
    rw [this]; simp
  · have := one_fermion i ⟨a, by simp at hdim; omega⟩ ⟨b, by simp at hdim; omega⟩
    simp only at this
    simp [this]
  · have := two_fermions i j ⟨a, by simp at hdim; omega⟩ ⟨b, by simp at hdim; omega⟩
      (by simp at hdim ⊢; omega)
    simp only at this
    rw [this]; simp
  · simp at hdim; omega

/-- The constant, `|H|²`, `|H|⁴` and the twelve ordered Yukawa contents pass. -/
theorem sm_terms_allowed :
    allowed [] 0 0 = true ∧ allowed [] 1 1 = true ∧ allowed [] 2 2 = true ∧
      (∀ x ∈ yukawa, ∃ i j : Fin 10, i.val = x.1 ∧ j.val = x.2.1 ∧
        allowed [i, j] x.2.2.1 x.2.2.2 = true) := by
  decide

/-- **Renormalisability is the cut**: at dimension 5 the Weinberg content `L L H H` (the
first neutrino-mass operator) passes the same conditions. -/
theorem weinberg_allowed : allowed [3, 3] 2 0 = true := by decide

end DTYM.Renormalisable
