import Mathlib.Algebra.Star.Unitary
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# DT colour field: its unitary symmetry group is U(3) acting on colour only

  Supplementary Materials: step [S5], Sec. S4 (code index: Sec. S6).

Formalises the core of `Layer3/Sage/su3_larger_rep.sage` [A] for a = 3, b = 0
(ASSUMPTIONS.md Q14). Williams' 4x4 representation of the 5D Clifford algebra
(LA-8370-MS Eqs 109-112), three copies: `Γ j = γ j ⊗ 1₃`, written as a 4x4 matrix
of 3x3 blocks. Main result `commutant`: a block matrix commutes with every `Γ j`
iff it is `1₄ ⊗ V`; `unitary_iff`: then it is unitary iff `V ∈ U(3)`.

Mathlib-only and toolchain-portable: compiled under DT's Lean v4.34.1 and under
the YangMillsBridge's v4.32.0 (identical copies), where `V` with `det V = 1` is
matched to `SUthree`. Scope: complex-linear symmetries (the Sage script treats ψ as
real and finds the complex structure is preserved automatically; not formalised).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DTWilliams.Colour
open Matrix

abbrev C4 := Matrix (Fin 4) (Fin 4) ℂ
abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ
/-- Block matrices: 4x4 Dirac index, entries are 3x3 colour matrices (≅ ℂ⁴ ⊗ ℂ³). -/
abbrev B := Matrix (Fin 4) (Fin 4) M3

def γ0 : C4 := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
def γ1 : C4 := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
def γ2 : C4 := !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0]
def γ3 : C4 := !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]
/-- γ⁴ = i γ⁵ with γ⁵ = i γ⁰γ¹γ²γ³ (the 4 of su3_larger_rep, κ = +1). -/
def γ4 : C4 := !![0, 0, Complex.I, 0; 0, 0, 0, Complex.I; Complex.I, 0, 0, 0; 0, Complex.I, 0, 0]
def gamma : Fin 5 → C4 := ![γ0, γ1, γ2, γ3, γ4]
def eta : Fin 5 → ℂ := ![1, -1, -1, -1, -1]

set_option hygiene false in
local macro "mcalc" : tactic => `(tactic| (ext x y; fin_cases x <;> fin_cases y <;>
  simp [γ0, γ1, γ2, γ3, γ4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply,
    Matrix.one_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf))


/-- γ⁴ = i γ⁵, γ⁵ = i γ⁰γ¹γ²γ³. -/
lemma γ4_eq : γ4 = Complex.I • (Complex.I • (γ0 * γ1 * γ2 * γ3)) := by mcalc

set_option maxHeartbeats 4000000 in
/-- The 5D Clifford algebra, Eq 112: {γʲ, γᵏ} = 2 ηʲ δʲᵏ. -/
theorem clifford (j k : Fin 5) :
    gamma j * gamma k + gamma k * gamma j = (2 * eta j * if j = k then 1 else 0) • (1 : C4) := by
  fin_cases j <;> fin_cases k <;> simp [gamma, eta] <;> mcalc

lemma E01 : (Matrix.single 0 1 1 : C4) = (1/4 : ℂ) • ((1 : ℂ) • (γ1 * γ3) + Complex.I • (γ2 * γ3) + (1 : ℂ) • (γ0 * γ1 * γ3) + Complex.I • (γ0 * γ2 * γ3)) := by mcalc
lemma E02 : (Matrix.single 0 2 1 : C4) = (1/4 : ℂ) • ((1 : ℂ) • (γ3) + (1 : ℂ) • (γ0 * γ3) + Complex.I • (γ1 * γ2 * γ3) + Complex.I • (γ0 * γ1 * γ2 * γ3)) := by mcalc
lemma E03 : (Matrix.single 0 3 1 : C4) = (1/4 : ℂ) • ((1 : ℂ) • (γ1) + Complex.I • (γ2) + (1 : ℂ) • (γ0 * γ1) + Complex.I • (γ0 * γ2)) := by mcalc
lemma E10 : (Matrix.single 1 0 1 : C4) = (1/4 : ℂ) • ((-1 : ℂ) • (γ1 * γ3) + Complex.I • (γ2 * γ3) + (-1 : ℂ) • (γ0 * γ1 * γ3) + Complex.I • (γ0 * γ2 * γ3)) := by mcalc
lemma E12 : (Matrix.single 1 2 1 : C4) = (1/4 : ℂ) • ((1 : ℂ) • (γ1) + (-Complex.I) • (γ2) + (1 : ℂ) • (γ0 * γ1) + (-Complex.I) • (γ0 * γ2)) := by mcalc
lemma E13 : (Matrix.single 1 3 1 : C4) = (1/4 : ℂ) • ((-1 : ℂ) • (γ3) + (-1 : ℂ) • (γ0 * γ3) + Complex.I • (γ1 * γ2 * γ3) + Complex.I • (γ0 * γ1 * γ2 * γ3)) := by mcalc
lemma E20 : (Matrix.single 2 0 1 : C4) = (1/4 : ℂ) • ((-1 : ℂ) • (γ3) + (1 : ℂ) • (γ0 * γ3) + (-Complex.I) • (γ1 * γ2 * γ3) + Complex.I • (γ0 * γ1 * γ2 * γ3)) := by mcalc
lemma E21 : (Matrix.single 2 1 1 : C4) = (1/4 : ℂ) • ((-1 : ℂ) • (γ1) + (-Complex.I) • (γ2) + (1 : ℂ) • (γ0 * γ1) + Complex.I • (γ0 * γ2)) := by mcalc
lemma E23 : (Matrix.single 2 3 1 : C4) = (1/4 : ℂ) • ((1 : ℂ) • (γ1 * γ3) + Complex.I • (γ2 * γ3) + (-1 : ℂ) • (γ0 * γ1 * γ3) + (-Complex.I) • (γ0 * γ2 * γ3)) := by mcalc
lemma E30 : (Matrix.single 3 0 1 : C4) = (1/4 : ℂ) • ((-1 : ℂ) • (γ1) + Complex.I • (γ2) + (1 : ℂ) • (γ0 * γ1) + (-Complex.I) • (γ0 * γ2)) := by mcalc
lemma E31 : (Matrix.single 3 1 1 : C4) = (1/4 : ℂ) • ((1 : ℂ) • (γ3) + (-1 : ℂ) • (γ0 * γ3) + (-Complex.I) • (γ1 * γ2 * γ3) + Complex.I • (γ0 * γ1 * γ2 * γ3)) := by mcalc
lemma E32 : (Matrix.single 3 2 1 : C4) = (1/4 : ℂ) • ((-1 : ℂ) • (γ1 * γ3) + Complex.I • (γ2 * γ3) + (1 : ℂ) • (γ0 * γ1 * γ3) + (-Complex.I) • (γ0 * γ2 * γ3)) := by mcalc

/-- The colour field: three copies of the 4, `Γ j = γ j ⊗ 1₃`. -/
def φ : C4 →ₐ[ℂ] B := (Algebra.ofId ℂ M3).mapMatrix
def Γ (j : Fin 5) : B := φ (gamma j)

lemma φ_single (a b : Fin 4) : φ (Matrix.single a b 1) = Matrix.single a b (1 : M3) := by
  ext x y : 2
  simp only [φ, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp

/-! ## N colour blocks (Q14 for every N)

The proof of `commutant` uses only the 4×4 gamma algebra (the matrix units `E_ab`) and
Mathlib's `mem_range_scalar_of_commute_single`, so it holds for `n` blocks for every `n`:
a DT field of `n` copies of Williams' `4` has unitary symmetry group exactly `1₄ ⊗ U(n)`
(`symmetry_group_N`), i.e. internal symmetry `u(n)`. The case `n = 3` is `commutant`,
`unitary_iff` below. (Fields mixing `4` and `4'` are not covered here.) -/

/-- Colour matrices for `n` blocks. -/
abbrev Mn (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
/-- 4×4 block matrices of `n × n` colour matrices. -/
abbrev Bn (n : ℕ) := Matrix (Fin 4) (Fin 4) (Mn n)

def φn (n : ℕ) : C4 →ₐ[ℂ] Bn n := (Algebra.ofId ℂ (Mn n)).mapMatrix
def Γn (n : ℕ) (j : Fin 5) : Bn n := φn n (gamma j)

lemma φn_single (n : ℕ) (a b : Fin 4) :
    φn n (Matrix.single a b 1) = Matrix.single a b (1 : Mn n) := by
  ext x y : 2
  simp only [φn, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- **Commutant for N colour blocks**: the symmetries of a field of `n` copies of Williams'
`4` act on colour only. -/
theorem commutant_N (n : ℕ) (U : Bn n) :
    (∀ j, Commute (Γn n j) U) ↔ ∃ V : Mn n, U = Matrix.scalar (Fin 4) V := by
  constructor
  · intro h
    obtain ⟨S, hS⟩ : ∃ S : Subalgebra ℂ C4, S = (Subalgebra.centralizer ℂ {U}).comap (φn n) := ⟨_, rfl⟩
    have hg (j : Fin 5) : gamma j ∈ S := by
      simp only [hS, Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff,
        forall_eq]
      exact ((h j).eq).symm
    have h0 : γ0 ∈ S := hg 0
    have h1 : γ1 ∈ S := hg 1
    have h2 : γ2 ∈ S := hg 2
    have h3 : γ3 ∈ S := hg 3
    have e01 : (Matrix.single 0 1 1 : C4) ∈ S := by
      rw [E01]; exact S.smul_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem (S.mul_mem (h1) h3) _) (S.smul_mem (S.mul_mem (h2) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (h0) h1) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (h0) h2) h3) _)) _
    have e02 : (Matrix.single 0 2 1 : C4) ∈ S := by
      rw [E02]; exact S.smul_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem (h3) _) (S.smul_mem (S.mul_mem (h0) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (h1) h2) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (S.mul_mem (h0) h1) h2) h3) _)) _
    have e03 : (Matrix.single 0 3 1 : C4) ∈ S := by
      rw [E03]; exact S.smul_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem (h1) _) (S.smul_mem (h2) _)) (S.smul_mem (S.mul_mem (h0) h1) _)) (S.smul_mem (S.mul_mem (h0) h2) _)) _
    have e10 : (Matrix.single 1 0 1 : C4) ∈ S := by
      rw [E10]; exact S.smul_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem (S.mul_mem (h1) h3) _) (S.smul_mem (S.mul_mem (h2) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (h0) h1) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (h0) h2) h3) _)) _
    have e12 : (Matrix.single 1 2 1 : C4) ∈ S := by
      rw [E12]; exact S.smul_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem (h1) _) (S.smul_mem (h2) _)) (S.smul_mem (S.mul_mem (h0) h1) _)) (S.smul_mem (S.mul_mem (h0) h2) _)) _
    have e13 : (Matrix.single 1 3 1 : C4) ∈ S := by
      rw [E13]; exact S.smul_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem (h3) _) (S.smul_mem (S.mul_mem (h0) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (h1) h2) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (S.mul_mem (h0) h1) h2) h3) _)) _
    have e20 : (Matrix.single 2 0 1 : C4) ∈ S := by
      rw [E20]; exact S.smul_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem (h3) _) (S.smul_mem (S.mul_mem (h0) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (h1) h2) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (S.mul_mem (h0) h1) h2) h3) _)) _
    have e21 : (Matrix.single 2 1 1 : C4) ∈ S := by
      rw [E21]; exact S.smul_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem (h1) _) (S.smul_mem (h2) _)) (S.smul_mem (S.mul_mem (h0) h1) _)) (S.smul_mem (S.mul_mem (h0) h2) _)) _
    have e23 : (Matrix.single 2 3 1 : C4) ∈ S := by
      rw [E23]; exact S.smul_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem (S.mul_mem (h1) h3) _) (S.smul_mem (S.mul_mem (h2) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (h0) h1) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (h0) h2) h3) _)) _
    have e30 : (Matrix.single 3 0 1 : C4) ∈ S := by
      rw [E30]; exact S.smul_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem (h1) _) (S.smul_mem (h2) _)) (S.smul_mem (S.mul_mem (h0) h1) _)) (S.smul_mem (S.mul_mem (h0) h2) _)) _
    have e31 : (Matrix.single 3 1 1 : C4) ∈ S := by
      rw [E31]; exact S.smul_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem (h3) _) (S.smul_mem (S.mul_mem (h0) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (h1) h2) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (S.mul_mem (h0) h1) h2) h3) _)) _
    have e32 : (Matrix.single 3 2 1 : C4) ∈ S := by
      rw [E32]; exact S.smul_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem (S.mul_mem (h1) h3) _) (S.smul_mem (S.mul_mem (h2) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (h0) h1) h3) _)) (S.smul_mem (S.mul_mem (S.mul_mem (h0) h2) h3) _)) _
    have hE (a b : Fin 4) (hab : a ≠ b) : (Matrix.single a b 1 : C4) ∈ S := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | assumption
    obtain ⟨V, hV⟩ := Matrix.mem_range_scalar_of_commute_single (M := U) fun a b hab => by
      have := hE a b hab
      simp only [hS, Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff,
        forall_eq, φn_single n] at this
      exact this.symm
    exact ⟨V, hV.symm⟩
  · rintro ⟨V, rfl⟩ j
    ext x y : 2
    simp [Γn, φn, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Algebra.commutes]


theorem unitary_iff_N (n : ℕ) (V : Mn n) :
    Matrix.scalar (Fin 4) V ∈ unitary (Bn n) ↔ V ∈ unitary (Mn n) := by
  change (star (Matrix.scalar (Fin 4) V) * Matrix.scalar (Fin 4) V = 1 ∧
      Matrix.scalar (Fin 4) V * star (Matrix.scalar (Fin 4) V) = 1) ↔ (star V * V = 1 ∧ V * star V = 1)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa [Matrix.star_eq_conjTranspose] using congr_fun (congr_fun h1 0) 0,
      by simpa [Matrix.star_eq_conjTranspose] using congr_fun (congr_fun h2 0) 0⟩
  · rintro ⟨h1, h2⟩
    constructor <;> ext a b : 2 <;>
      by_cases hab : a = b <;> simp_all [Matrix.star_eq_conjTranspose, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.one_apply]

/-- **Q14 for every N**: the unitary symmetries of a field of `n` copies of Williams' `4`
(unitary block matrices commuting with every `Γ_j`) are exactly `1₄ ⊗ V`, `V ∈ U(n)`. -/
theorem symmetry_group_N (n : ℕ) (U : Bn n) :
    (U ∈ unitary (Bn n) ∧ ∀ j, Commute (Γn n j) U) ↔
      ∃ V ∈ unitary (Mn n), U = Matrix.scalar (Fin 4) V := by
  constructor
  · rintro ⟨hu, hc⟩
    obtain ⟨V, rfl⟩ := (commutant_N n U).mp hc
    exact ⟨V, (unitary_iff_N n V).mp hu, rfl⟩
  · rintro ⟨V, hV, rfl⟩
    exact ⟨(unitary_iff_N n V).mpr hV, (commutant_N n _).mpr ⟨V, rfl⟩⟩

/-- Commutant: the symmetries of the colour field act on colour only. -/
theorem commutant (U : B) : (∀ j, Commute (Γ j) U) ↔ ∃ V : M3, U = Matrix.scalar (Fin 4) V :=
  commutant_N 3 U

/-- Unitarity of a colour-only symmetry is unitarity of its colour block. -/
theorem unitary_iff (V : M3) : Matrix.scalar (Fin 4) V ∈ unitary B ↔ V ∈ unitary M3 :=
  unitary_iff_N 3 V

/-! ## Real-linear symmetries (P3)

`su3_larger_rep.sage` [A] computes the REAL-linear maps commuting with `i Γ_j`,
`j = 0..4` (ψ treated as real), and finds u(N). The reason: the product of the five
`i γ_j` is `i · 1`, so such a map commutes with multiplication by `i`, i.e. it is
complex-linear, and `commutant` applies. The hypothesis cannot be weakened to "commutes
with the `Γ_j`": `gamma_only_insufficient` gives an antilinear map commuting with all
five `γ_j`. -/

/-- DT colour-spinor fields `ψ s c` (spinor index `s`, colour index `c`). -/
abbrev V := Fin 4 → Fin 3 → ℂ

/-- Action of a 4×4 block matrix of 3×3 colour matrices on `V`. -/
def act (X : B) (v : V) : V := fun s => ∑ t, X s t *ᵥ v t

lemma act_mul (X Y : B) (v : V) : act (X * Y) v = act X (act Y v) := by
  funext s
  simp only [act, Matrix.mul_apply, Matrix.sum_mulVec, Matrix.mulVec_sum, ← Matrix.mulVec_mulVec]
  exact Finset.sum_comm

lemma act_smul_one (c : ℂ) (v : V) : act (c • (1 : B)) v = c • v := by
  funext s d
  fin_cases s <;> fin_cases d <;>
    simp [act, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
      Matrix.one_apply]

lemma prod_iγ : (Complex.I • γ0) * (Complex.I • γ1) * (Complex.I • γ2) * (Complex.I • γ3) *
    (Complex.I • γ4) = Complex.I • (1 : C4) := by mcalc

lemma prod_iΓ : (Complex.I • Γ 0) * (Complex.I • Γ 1) * (Complex.I • Γ 2) * (Complex.I • Γ 3) *
    (Complex.I • Γ 4) = Complex.I • (1 : B) := by
  have h (j : Fin 5) : Complex.I • Γ j = φ (Complex.I • gamma j) := (map_smul φ _ _).symm
  rw [h 0, h 1, h 2, h 3, h 4, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  change φ ((Complex.I • γ0) * (Complex.I • γ1) * (Complex.I • γ2) * (Complex.I • γ3) *
    (Complex.I • γ4)) = _
  rw [prod_iγ, map_smul, map_one]

lemma comm_mul (U : V →ₗ[ℝ] V) {X Y : B} (hX : ∀ v, U (act X v) = act X (U v))
    (hY : ∀ v, U (act Y v) = act Y (U v)) (v : V) : U (act (X * Y) v) = act (X * Y) (U v) := by
  rw [act_mul, hX, hY, act_mul]

/-- **P3 (corrected).** A real-linear map of DT's colour-spinor space commuting with every
`i Γ_j` (`j = 0..4`) is complex-linear; `commutant` then makes it `1₄ ⊗ V`. -/
theorem real_commutant_complex_linear (U : V →ₗ[ℝ] V)
    (hU : ∀ j v, U (act (Complex.I • Γ j) v) = act (Complex.I • Γ j) (U v)) (c : ℂ) (v : V) :
    U (c • v) = c • U v := by
  have hP : ∀ v, U (act ((Complex.I • Γ 0) * (Complex.I • Γ 1) * (Complex.I • Γ 2) *
      (Complex.I • Γ 3) * (Complex.I • Γ 4)) v) = act ((Complex.I • Γ 0) * (Complex.I • Γ 1) *
      (Complex.I • Γ 2) * (Complex.I • Γ 3) * (Complex.I • Γ 4)) (U v) :=
    comm_mul U (comm_mul U (comm_mul U (comm_mul U (hU 0) (hU 1)) (hU 2)) (hU 3)) (hU 4)
  have hI : ∀ w, U (Complex.I • w) = Complex.I • U w := fun w => by
    have := hP w
    rwa [prod_iΓ, act_smul_one, act_smul_one] at this
  have split (w : V) : c • w = c.re • w + c.im • (Complex.I • w) := by
    funext s d
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    conv_lhs => rw [← Complex.re_add_im c]
    ring
  rw [split v, map_add, map_smul, map_smul, hI, split (U v)]

/-- `γ⁰γ¹γ³` intertwines each `γ_j` with its complex conjugate. -/
def Cc : C4 := γ0 * γ1 * γ3

/-- The antilinear map `ψ ↦ C ψ̄` on one 4-spinor block. -/
def antiC : (Fin 4 → ℂ) →ₗ[ℝ] (Fin 4 → ℂ) where
  toFun v := Cc *ᵥ (fun a => star (v a))
  map_add' v w := by
    show Cc *ᵥ (fun a => star ((v + w) a)) = Cc *ᵥ (fun a => star (v a)) + Cc *ᵥ (fun a => star (w a))
    rw [← Matrix.mulVec_add]
    congr 1
    funext a
    simp [star_add]
  map_smul' r v := by
    funext a
    simp only [Pi.smul_apply, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
      RingHom.id_apply]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Cc, γ0, γ1, γ3, Matrix.mul_apply]
    ring

/-- **The `Γ_j`-only hypothesis is insufficient.** `antiC` commutes with every `γ_j`
(`j = 0..4`) but is not complex-linear. -/
theorem gamma_only_insufficient :
    (∀ j (v : Fin 4 → ℂ), antiC (gamma j *ᵥ v) = gamma j *ᵥ antiC v) ∧
      ¬ ∀ (c : ℂ) (v : Fin 4 → ℂ), antiC (c • v) = c • antiC v := by
  constructor
  · intro j v
    funext a
    fin_cases j <;> fin_cases a <;>
      simp [antiC, Cc, gamma, γ0, γ1, γ2, γ3, γ4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Complex.star_def]
  · intro h
    have := congrFun (h Complex.I (Pi.single 0 1)) 1
    simp [antiC, Cc, γ0, γ1, γ3, dotProduct, Fin.sum_univ_four, Complex.ext_iff] at this
    norm_num at this

end DTWilliams.Colour
