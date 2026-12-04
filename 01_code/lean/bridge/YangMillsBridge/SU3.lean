import YM.Gauge.Lie
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# SU(3) in the YM gauge interface

DT-YM bridge, milestone 3. The defining representation of SU(3) as a `YM.Gauge`
(`n := 2`), membership of the eight anti-Hermitian Gell-Mann-type generators in its
Lie algebra, the characterisation `lie = {X | X* = -X, tr X = 0}` and simplicity.
Pattern: `YM/Next/FOUNDATIONS/SU2.lean` and `YM/Examples/SU2.lean` (Apache-2.0).
-/

set_option autoImplicit false
noncomputable section
namespace DTYM.SU3
open Matrix Function Filter NormedSpace YM YM.Gauge
open scoped Topology Matrix.Norms.Frobenius BigOperators

/-- The defining-representation group SU(3): det one in U(3). -/
def SUthree : Gauge where
  n := 2
  imageGroup := {
    carrier := {X | X.val.det = 1}
    one_mem' := Matrix.det_one
    mul_mem' {X Y} hx hy := by
      change (X.val * Y.val).det = 1
      rw [Matrix.det_mul, hx, hy, mul_one]
    inv_mem' {X} hx := by
      change (star X.val).det = 1
      rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hx, star_one] }
  closed_imageGroup := isClosed_eq
    (show Continuous fun X : GaugeU 2 => X.val.det from by fun_prop) continuous_const

abbrev M := Matrix (Fin 3) (Fin 3) ℂ
abbrev G := SUthree

/-! ## Membership via explicit one-parameter curves -/

lemma lies (X : M) (hh : star X = -X) (hc : X * X * X = -X)
    (h : ∀ c s : ℝ, s ^ 2 + c ^ 2 = 1 →
      det ((1 : M) + (s • X + (1 - c) • (X * X))) = 1) : X ∈ G.lie := by
  let f (z : ℝ) : M := (1 : M) + (Real.sin z • X + (1 - Real.cos z) • (X * X))
  have hF : HasDerivAt f X 0 := by
    have h1 := ((Real.hasDerivAt_sin 0).smul_const X).add
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (Real.hasDerivAt_cos 0)).smul_const (X * X))
    exact (h1.const_add (1 : M)).congr_deriv (by simp)
  refine G.tangent_generates (f := f) hF (by change f 0 = (1 : M); simp [f]) fun t => ?_
  let s := Real.sin t; let c := Real.cos t
  have he : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hXP : X * (X * X) = -X := by rw [← mul_assoc, hc]
  have hPP : X * X * (X * X) = -(X * X) := by rw [← mul_assoc, hc, neg_mul]
  have hz : f t ∈ unitary M := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change ((1 : M) + (s • X + (1 - c) • (X * X))) *
      star ((1 : M) + (s • X + (1 - c) • (X * X))) = 1
    have hsP : star (X * X) = X * X := by rw [star_mul, hh, neg_mul_neg]
    rw [star_add, star_add, star_smul, star_smul, star_one, hh, hsP]
    simp_rw [star_trivial]
    have key : ((1 : M) + (s • X + (1 - c) • (X * X))) * (1 + (s • -X + (1 - c) • (X * X)))
        = (1 : M) + ((1 : ℝ) - s ^ 2 - c ^ 2) • (X * X) := by
      simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, smul_neg,
        mul_neg, hc, hXP, hPP]
      module
    rw [key, show (1 : ℝ) - s ^ 2 - c ^ 2 = 0 by linarith, zero_smul, add_zero]
  let x : GaugeU G.n := ⟨f t, hz⟩
  have hx : x ∈ G.imageGroup := h c s he
  exact ⟨⟨x, hx⟩, rfl⟩

/-! ## The generators -/

/-- Root-type matrix: `u` at `(j,k)`, `-conj u` at `(k,j)`. -/
def Mr (j k : Fin 3) (u : ℂ) : M :=
  Matrix.of fun x y => if x = j ∧ y = k then u else if x = k ∧ y = j then -(starRingEnd ℂ u) else 0

abbrev R01 : M := Mr 0 1 1
abbrev S01 : M := Mr 0 1 Complex.I
abbrev R02 : M := Mr 0 2 1
abbrev S02 : M := Mr 0 2 Complex.I
abbrev R12 : M := Mr 1 2 1
abbrev S12 : M := Mr 1 2 Complex.I
abbrev H1 : M := diagonal ![Complex.I, -Complex.I, 0]
abbrev H2 : M := diagonal ![0, Complex.I, -Complex.I]

local macro "entry" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
  simp [Mr, Matrix.star_eq_conjTranspose, Complex.star_def, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.diagonal, Complex.ext_iff]))

local macro "detc" : tactic => `(tactic| (intro c s he; rw [Matrix.det_fin_three]; simp [Mr, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal, Complex.ext_iff, Matrix.one_apply, Complex.mul_re, Complex.mul_im] <;> (try refine ⟨?_, ?_⟩) <;> nlinarith [he]))

lemma R01_in : R01 ∈ G.lie := lies _ (by entry) (by entry) (by detc)
lemma S01_in : S01 ∈ G.lie := lies _ (by entry) (by entry) (by detc)
lemma R02_in : R02 ∈ G.lie := lies _ (by entry) (by entry) (by detc)
lemma S02_in : S02 ∈ G.lie := lies _ (by entry) (by entry) (by detc)
lemma R12_in : R12 ∈ G.lie := lies _ (by entry) (by entry) (by detc)
lemma S12_in : S12 ∈ G.lie := lies _ (by entry) (by entry) (by detc)
lemma H1_in : H1 ∈ G.lie := lies _ (by entry) (by entry) (by detc)
lemma H2_in : H2 ∈ G.lie := lies _ (by entry) (by entry) (by detc)
lemma D02_in : diagonal ![Complex.I, 0, -Complex.I] ∈ G.lie := by
  have e : (diagonal ![Complex.I, 0, -Complex.I] : M) = H1 + H2 := by entry
  rw [e]; exact G.lie.add_mem H1_in H2_in

/-! ## The Lie algebra is traceless anti-Hermitian, spanned by the eight generators -/

lemma trzero (X : M) (ht : X ∈ G.lie) : X 0 0 + X 1 1 + X 2 2 = 0 := by
  let f (t : ℝ) : M := NormedSpace.exp (t • X)
  have hV : HasDerivAt f X 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using!
      hasDerivAt_exp_smul_const X (0 : ℝ)
  have hv (t : ℝ) : det (f t) = 1 := by
    obtain ⟨q, hp⟩ := (show G.Generates X from ht) t
    change G.mat q = f t at hp; rw [← hp]; exact q.property
  have hh (i j : Fin 3) : HasDerivAt (fun t => f t i j) (X i j) 0 := by
    let A : M →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun y => y i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact A.hasFDerivAt.comp_hasDerivAt _ hV
  have hz := (((((((hh 0 0).mul (hh 1 1)).mul (hh 2 2)).sub
    (((hh 0 0).mul (hh 1 2)).mul (hh 2 1))).sub (((hh 0 1).mul (hh 1 0)).mul (hh 2 2))).add
    (((hh 0 1).mul (hh 1 2)).mul (hh 2 0))).add (((hh 0 2).mul (hh 1 0)).mul (hh 2 1))).sub
    (((hh 0 2).mul (hh 1 1)).mul (hh 2 0))
  have hH : HasDerivAt (fun t => det (f t)) _ 0 :=
    hz.congr_of_eventuallyEq (Eventually.of_forall fun t => Matrix.det_fin_three _)
  simp_rw [hv] at hH
  have h0 : f 0 = 1 := by simp [f]
  have e := hH.unique (hasDerivAt_const _ _)
  simp [h0] at e
  linear_combination e

lemma express (X : M) (hX : X ∈ G.lie) : X =
    (X 0 0).im • H1 + (-(X 2 2).im) • H2 + (X 0 1).re • R01 + (X 0 1).im • S01 +
    (X 0 2).re • R02 + (X 0 2).im • S02 + (X 1 2).re • R12 + (X 1 2).im • S12 := by
  have ht := trzero X hX
  have hp (x y : Fin 3) : star (X y x) = -(X x y) :=
    congr_fun (congr_fun (G.generates_skew hX) x) y
  have hre (x y : Fin 3) : (X y x).re = -(X x y).re := by
    simpa using congr_arg Complex.re (hp x y)
  have him (x y : Fin 3) : (X y x).im = (X x y).im := by
    simpa using congr_arg Complex.im (hp x y)
  have tre := congr_arg Complex.re ht
  have tim := congr_arg Complex.im ht
  simp only [Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im] at tre tim
  have d0 := hre 0 0; have d1 := hre 1 1; have d2 := hre 2 2
  have o1 := hre 0 1; have o2 := hre 0 2; have o3 := hre 1 2
  have p1 := him 0 1; have p2 := him 0 2; have p3 := him 1 2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mr, Matrix.diagonal, Complex.ext_iff] <;> (try constructor) <;> linarith

/-! ## Root extraction with Cartan elements -/

lemma adDiag (d : Fin 3 → ℂ) (Y : M) :
    diagonal d * Y - Y * diagonal d = Matrix.of fun x y => (d x - d y) * Y x y := by
  ext x y; simp [diagonal_mul, mul_diagonal]; ring

lemma Mr_add (j k : Fin 3) (u v : ℂ) : Mr j k u + Mr j k v = Mr j k (u + v) := by
  ext x y; simp only [Mr, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp; ring

lemma Mr_smul (j k : Fin 3) (r : ℝ) (u : ℂ) : r • Mr j k u = Mr j k (r * u) := by
  ext x y; simp only [Mr, Matrix.smul_apply, Matrix.of_apply]
  split_ifs <;> simp [Complex.real_smul]

lemma drank {I : Submodule ℝ M} {A B : M} (c : ℝ) (hc : c ≠ 0) (h : A ∈ I)
    (he : A = c • B) : B ∈ I := by
  subst he; simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using I.smul_mem c⁻¹ h

lemma spanC {I : Submodule ℝ M} (j k : Fin 3) {w : ℂ} (hw : w ≠ 0) (h1 : Mr j k w ∈ I)
    (h2 : Mr j k (Complex.I * w) ∈ I) (u : ℂ) : Mr j k u ∈ I := by
  set q := u / w
  have hu : u = (q.re : ℂ) * w + (q.im : ℂ) * (Complex.I * w) := by
    calc u = q * w := (div_mul_cancel₀ u hw).symm
      _ = ((q.re : ℂ) + q.im * Complex.I) * w := by rw [Complex.re_add_im]
      _ = _ := by ring
  rw [hu, ← Mr_add, ← Mr_smul, ← Mr_smul]
  exact I.add_mem (I.smul_mem _ h1) (I.smul_mem _ h2)

section Ideal
variable {I : Submodule ℝ M} (hI : I ≤ G.lie) (ht : ∀ X : M, X ∈ G.lie → ∀ Y ∈ I, X * Y - Y * X ∈ I)
include hI ht

omit hI in
lemma extract (d : Fin 3 → ℂ) (hD : diagonal d ∈ G.lie) {Y : M} (hY : Y ∈ I) :
    (Matrix.of fun x y => ((d x - d y) ^ 4 + (d x - d y) ^ 2) * Y x y) ∈ I := by
  have h1 := ht _ hD _ hY
  have h2 := ht _ hD _ h1
  have h3 := ht _ hD _ h2
  have h4 := ht _ hD _ h3
  convert I.add_mem h4 h2 using 1
  simp only [adDiag]; ext x y; simp; ring

local macro "cfin" : tactic => `(tactic| (ext x y; fin_cases x <;> fin_cases y <;>
  simp [Mr, Matrix.diagonal, hs] <;> ring_nf <;>
  simp [Complex.I_sq, Complex.I_pow_four] <;> ring_nf))

omit hI in
lemma pairGen (j k : Fin 3) (d : Fin 3 → ℂ) (hD : diagonal d ∈ G.lie) {Y : M} (hY : Y ∈ I)
    (hw : Y j k ≠ 0)
    (hext : (Matrix.of fun x y => ((d x - d y) ^ 4 + (d x - d y) ^ 2) * Y x y) =
      (12 : ℝ) • Mr j k (Y j k))
    (had : ∀ u, diagonal d * Mr j k u - Mr j k u * diagonal d = Mr j k (2 * Complex.I * u)) :
    ∀ u, Mr j k u ∈ I := by
  have h1 : Mr j k (Y j k) ∈ I := drank 12 (by norm_num) (extract ht d hD hY) hext
  have h2 : Mr j k (Complex.I * Y j k) ∈ I := by
    refine drank 2 (by norm_num) (ht _ hD _ h1) ?_
    rw [had, Mr_smul]; congr 1; push_cast; ring
  exact spanC j k hw h1 h2

local macro "comm" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
  simp [Mr, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal, Complex.ext_iff] <;> norm_num))

omit hI in
lemma fill01 (h1 : R01 ∈ I) (h2 : S01 ∈ I) : G.lie ≤ I := by
  have r02 : R02 ∈ I := drank (-1) (by norm_num) (ht _ R12_in _ h1) (by comm)
  have r12 : R12 ∈ I := drank 1 (by norm_num) (ht _ R02_in _ h1) (by comm)
  have s02 : S02 ∈ I := drank (-1) (by norm_num) (ht _ S12_in _ h1) (by comm)
  have s12 : S12 ∈ I := drank 1 (by norm_num) (ht _ S02_in _ h1) (by comm)
  have h1' : H1 ∈ I := drank (-2) (by norm_num) (ht _ S01_in _ h1) (by comm)
  have h2' : H2 ∈ I := drank (-2) (by norm_num) (ht _ S12_in _ r12) (by comm)
  intro X hX
  rw [express X hX]
  repeat' first | apply I.add_mem | apply I.smul_mem
  all_goals assumption

omit ht in
lemma skewI {Y : M} (hY : Y ∈ I) (x y : Fin 3) : Y y x = -(starRingEnd ℂ (Y x y)) := by
  have hp : star (Y y x) = -(Y x y) :=
    congr_fun (congr_fun (G.generates_skew (hI hY)) x) y
  rw [← star_star (Y y x), hp]; simp

lemma pair01 {Y : M} (hY : Y ∈ I) (hw : Y 0 1 ≠ 0) : G.lie ≤ I := by
  have hs := skewI hI hY 0 1
  have h := pairGen ht 0 1 _ H1_in hY hw (by
    ext x y; fin_cases x <;> fin_cases y <;> simp [Mr, hs] <;> ring_nf <;>
      simp [Complex.I_sq, Complex.I_pow_four] <;> ring_nf <;> (try simp))
    (fun u => by comm <;> ring_nf <;> (try simp))
  exact fill01 ht (h 1) (h Complex.I)

lemma pair02 {Y : M} (hY : Y ∈ I) (hw : Y 0 2 ≠ 0) : G.lie ≤ I := by
  have hs := skewI hI hY 0 2
  have h := pairGen ht 0 2 _ D02_in hY hw (by
    ext x y; fin_cases x <;> fin_cases y <;> simp [Mr, hs] <;> ring_nf <;>
      simp [Complex.I_sq, Complex.I_pow_four] <;> ring_nf <;> (try simp))
    (fun u => by comm <;> ring_nf <;> (try simp))
  exact fill01 ht (drank 1 (by norm_num) (ht _ R12_in _ (h 1)) (by comm))
    (drank 1 (by norm_num) (ht _ R12_in _ (h Complex.I)) (by comm))

lemma pair12 {Y : M} (hY : Y ∈ I) (hw : Y 1 2 ≠ 0) : G.lie ≤ I := by
  have hs := skewI hI hY 1 2
  have h := pairGen ht 1 2 _ H2_in hY hw (by
    ext x y; fin_cases x <;> fin_cases y <;> simp [Mr, hs] <;> ring_nf <;>
      simp [Complex.I_sq, Complex.I_pow_four] <;> ring_nf <;> (try simp))
    (fun u => by comm <;> ring_nf <;> (try simp))
  exact fill01 ht (drank (-1) (by norm_num) (ht _ R02_in _ (h 1)) (by comm))
    (drank 1 (by norm_num) (ht _ R02_in _ (h Complex.I)) (by comm))

lemma nonzero {Y : M} (hY : Y ∈ I) (hne : Y ≠ 0) : G.lie ≤ I := by
  by_cases a : Y 0 1 ≠ 0; · exact pair01 hI ht hY a
  by_cases b : Y 0 2 ≠ 0; · exact pair02 hI ht hY b
  by_cases c : Y 1 2 ≠ 0; · exact pair12 hI ht hY c
  push Not at a b c
  have tr := trzero Y (hI hY)
  have a' := skewI hI hY 0 1; have b' := skewI hI hY 0 2; have c' := skewI hI hY 1 2
  rw [a] at a'; rw [b] at b'; rw [c] at c'; simp at a' b' c'
  by_cases d : Y 0 0 = Y 1 1
  · by_cases e : Y 1 1 = Y 2 2
    · exfalso; apply hne
      have z : Y 0 0 = 0 := by linear_combination tr / 3 + (2 / 3) * d + (1 / 3) * e
      have z1 : Y 1 1 = 0 := by rw [← d, z]
      have z2 : Y 2 2 = 0 := by rw [← e, ← d, z]
      ext x y; fin_cases x <;> fin_cases y <;> simp [a, b, c, a', b', c', z, z1, z2]
    · refine pair12 hI ht (ht _ R12_in _ hY) ?_
      simp [Mr, Matrix.mul_apply]
      exact fun h => e (by linear_combination -h)
  · refine pair01 hI ht (ht _ R01_in _ hY) ?_
    simp [Mr, Matrix.mul_apply]
    exact fun h => d (by linear_combination -h)

end Ideal

theorem simple : SUthree.Simple := by
  refine ⟨⟨S01, S01_in, R01, R01_in, fun h => ?_⟩, fun I hI ht => ?_⟩
  · have e : S01 * R01 - R01 * S01 = (-2 : ℝ) • H1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Mr, Matrix.mul_apply, Matrix.diagonal, Complex.ext_iff] <;> norm_num
    have h' : S01 * R01 - R01 * S01 = (0 : M) := h
    rw [e] at h'
    have := congr_fun (congr_fun h' 0) 0
    simp [Complex.ext_iff] at this
  · by_cases h0 : I = ⊥
    · exact Or.inl h0
    · right
      obtain ⟨Y, hY, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      exact le_antisymm hI (nonzero hI (fun X hX Y hY => ht X hX Y hY) hY hne)



end DTYM.SU3
