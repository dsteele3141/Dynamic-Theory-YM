/-
  DT-YM bridge, milestone 6: the DT-facing existence theorem

  `dt_pure_colour_sector` packages, from ONE construction witness of
  `YangMills.constructed su3` (the stronger target the YM working group verified,
  retaining the construction certificate `C.Makes`):
  * DT's colour symmetry IS the gauge group fed to YM (`ColourLink`);
  * DT's metric at the edge y = 0 IS YM's Minkowski square (`Spacetime`);
  * the family's bare coupling in DT's normalisation, g² = 6/β, is asymptotically
    free (`WilsonPrescription`);
  * for every volume sequence, a refinement and ONE hierarchy `T` on it with YM's
    four public properties (Wilson-limit convergence, Wightman reconstruction, OPE,
    non-free trace test), the contact-distribution extension, the Wightman axioms
    (W0 spectrum + translations, W1, W2 Poincaré covariance, W3 locality) and the
    SU(3) trace coefficient 24/π⁴ (from dim su(3) = 8, `su3_finrank`).
  Every property is extracted from the same `C` and, per volume sequence, the same `T`.

  Negative check: `centralU1_excluded` — the central U(1) of U(3) commutes with DT's
  Clifford structure and is unitary, but is NOT in the colour group (det ≠ 1), so it
  does not silently become an extra colour gauge boson.
-/

import Construction
import YangMillsBridge.ConcreteSU3
import YangMillsBridge.ColourLink
import YangMillsBridge.Spacetime
import YangMillsBridge.WilsonPrescription
import YangMillsBridge.Observables

set_option autoImplicit false

noncomputable section

namespace DTYM.Existence

open YangMills Filter Topology

/-! ## dim_ℝ su(3) = 8 -/

open DTYM.SU3 in
/-- Coordinates of an element of the SU(3) Lie algebra in the generator basis of `express`. -/
def coords : su3.lieAlgebra →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun X := ![(X.1 0 0).im, -(X.1 2 2).im, (X.1 0 1).re, (X.1 0 1).im,
    (X.1 0 2).re, (X.1 0 2).im, (X.1 1 2).re, (X.1 1 2).im]
  map_add' X Y := by
    ext k; fin_cases k <;> simp; ring
  map_smul' r X := by
    ext k; fin_cases k <;> simp

open DTYM.SU3 in
theorem coords_injective : Function.Injective coords := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  let Y : M := X.1
  have hY : Y ∈ G.lie := X.2
  have e0 : (Y 0 0).im = 0 := by
    have h := congrFun hX 0; simp [coords] at h; exact h
  have e1 : (Y 2 2).im = 0 := by
    have h := congrFun hX 1; simp [coords] at h; exact h
  have e2 : (Y 0 1).re = 0 := by
    have h := congrFun hX 2; simp [coords] at h; exact h
  have e3 : (Y 0 1).im = 0 := by
    have h := congrFun hX 3; simp [coords] at h; exact h
  have e4 : (Y 0 2).re = 0 := by
    have h := congrFun hX 4; simp [coords] at h; exact h
  have e5 : (Y 0 2).im = 0 := by
    have h := congrFun hX 5; simp [coords] at h; exact h
  have e6 : (Y 1 2).re = 0 := by
    have h := congrFun hX 6; simp [coords] at h; exact h
  have e7 : (Y 1 2).im = 0 := by
    have h := congrFun hX 7; simp [coords] at h; exact h
  apply Subtype.ext
  show Y = 0
  rw [express Y hY, e0, e1, e2, e3, e4, e5, e6, e7]
  simp

open DTYM.SU3 in
theorem coords_surjective : Function.Surjective coords := by
  intro c
  let X : M := c 0 • H1 + c 1 • H2 + c 2 • R01 + c 3 • S01 + c 4 • R02 + c 5 • S02 +
    c 6 • R12 + c 7 • S12
  have hX : X ∈ su3.lieAlgebra := by
    show X ∈ G.lie
    simp only [X]
    refine G.lie.add_mem (G.lie.add_mem (G.lie.add_mem (G.lie.add_mem (G.lie.add_mem
      (G.lie.add_mem (G.lie.add_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
      exact G.lie.smul_mem _ (by first | exact H1_in | exact H2_in | exact R01_in | exact S01_in | exact R02_in | exact S02_in | exact R12_in | exact S12_in)
  refine ⟨⟨X, hX⟩, ?_⟩
  ext k
  fin_cases k <;> simp [coords, X, Mr, Matrix.diagonal]

theorem su3_finrank : Module.finrank ℝ su3.lieAlgebra = 8 := by
  rw [(LinearEquiv.ofBijective coords ⟨coords_injective, coords_surjective⟩).finrank_eq,
    Module.finrank_fin_fun]

/-- YM's trace-test coefficient `3 · dim_ℝ 𝔤 / π⁴` is `24/π⁴` for SU(3). -/
theorem su3_trace_coefficient :
    3 * (Module.finrank ℝ su3.lieAlgebra : ℝ) / Real.pi ^ 4 = 24 / Real.pi ^ 4 := by
  rw [su3_finrank]; norm_num

/-! ## Negative check: the central U(1) is not a colour symmetry -/

/-- `U = 1₄ ⊗ (i·1₃)` is unitary and commutes with every `Γ j`, but is not of the form
`1₄ ⊗ g` with `g ∈ SUthree` (its colour determinant is `i³ = −i ≠ 1`). -/
theorem centralU1_excluded :
    ∃ U : DTWilliams.Colour.B, U ∈ unitary DTWilliams.Colour.B ∧
      (∀ j, Commute (DTWilliams.Colour.Γ j) U) ∧
      ¬ ∃ g ∈ DTYM.SU3.SUthree.imageGroup,
        U = Matrix.scalar (Fin 4) (g.val : DTWilliams.Colour.M3) := by
  let V : DTWilliams.Colour.M3 := Complex.I • (1 : DTWilliams.Colour.M3)
  have hV : V ∈ unitary DTWilliams.Colour.M3 := by
    rw [Unitary.mem_iff]
    simp only [V, star_smul, star_one, Complex.star_def, Complex.conj_I, smul_mul_smul_comm,
      mul_one, neg_mul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, and_self]
  refine ⟨Matrix.scalar (Fin 4) V, (DTWilliams.Colour.unitary_iff V).mpr hV,
    (DTWilliams.Colour.commutant _).mpr ⟨V, rfl⟩ |> fun h => h, ?_⟩
  rintro ⟨g, hg, hU⟩
  have hgV : V = (g.val : DTWilliams.Colour.M3) := (Matrix.scalar_inj).mp hU
  have hdet : V.det = 1 := by rw [hgV]; exact hg
  have hV3 : V.det = -Complex.I := by
    simp only [V, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    rw [pow_succ, Complex.I_sq]; ring
  rw [hV3] at hdet
  have h2 := congrArg Complex.im hdet
  simp at h2

/-! ## The DT-facing endpoint -/

lemma su3_two_N : 2 * ((DTYM.su3.n + 1 : ℕ) : ℝ) = 6 := by
  show 2 * ((2 + 1 : ℕ) : ℝ) = 6
  norm_num

/-- **DT's pure SU(3) colour sector admits the YM construction** (flat background,
pure gauge, Wilson prescription adopted; see the bridge README for scope). -/
theorem dt_pure_colour_sector :
    -- DT colour symmetry = the gauge group of the construction
    (∀ U : DTWilliams.Colour.B,
      (U ∈ unitary DTWilliams.Colour.B ∧ (∀ j, Commute (DTWilliams.Colour.Γ j) U) ∧
          (U 0 0).det = 1) ↔
        ∃ g ∈ DTYM.SU3.SUthree.imageGroup,
          U = Matrix.scalar (Fin 4) (g.val : DTWilliams.Colour.M3)) ∧
    -- DT's metric at the edge y = 0 = YM's Minkowski square
    (∀ x : DTYM.Spacetime.DTCoord, minkowskiSquare (DTYM.Spacetime.toYM x) =
      DTWilliams.Minkowski5.Q5 (x 0) (x 1) (x 2) (x 3) 0) ∧
    -- one construction witness
    ∃ C : YM.Family su3.core, C.Makes ∧ WilsonRegularity (wilsonFamily C) ∧
      (∃ slope : ℝ, 0 < slope ∧ ∀ p : ℕ,
        Tendsto (fun N => (6 / (wilsonFamily C).beta N p) * Real.log ((wilsonFamily C).mesh N)⁻¹)
          atTop (𝓝 (6 / slope)) ∧
        Tendsto (fun N => 6 / (wilsonFamily C).beta N p) atTop (𝓝 0)) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ T : Hierarchy (wilsonFamily C),
          T.Properties (p ∘ q) ∧ T.Contacts ∧ T.theory.Axioms ∧
          Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2) • T.traceTwo r) (𝓝[>] 0)
            (𝓝 ((24 / Real.pi ^ 4 : ℝ) : ℂ)) := by
  refine ⟨DTYM.dt_colour_symmetry_eq_SUthree, DTYM.Spacetime.minkowskiSquare_toYM, ?_⟩
  obtain ⟨C, _, makes, reg, orders⟩ := YangMills.constructed.{0,0} su3 su3Simple 1 one_pos
  obtain ⟨slope, hpos, haf⟩ := DTYM.Wilson.bare_coupling_asymptotically_free (wilsonFamily C) reg
  refine ⟨C, makes, reg, ⟨slope, hpos, fun p => by simpa only [su3_two_N] using haf p⟩,
    fun p hp => ?_⟩
  let a : YM.Extraction.Order := ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨q, S, F, L, Q, M, X, core, contacts, _⟩ := orders a
  refine ⟨q.per, q.per.monotone, hierarchy F Q, core, contacts, core.reconstruction.axioms, ?_⟩
  have ht := core.nonfree.shortDistance
  rwa [su3_trace_coefficient] at ht

end DTYM.Existence
