/-
Copyright (c) 2026 Michael R. Douglas; SU(n) port and general-action version 2026 dsteele3141.
Released under Apache 2.0 license as described in the file LICENSE.

# Explicit mass from a blocked Dobrushin window

Step B of the attack on hypothesis H (DT-YM paper).  Suppose the theory at mesh `a`,
blocked to a fixed physical scale `ℓ`, is described by a local potential on the blocked
lattice satisfying the Dobrushin condition with constant `α < 1`.  Then
`gen_covariance_decay_local` turns into an explicit exponential bound in *physical*
distance:

  `|⟨fg⟩ - ⟨f⟩⟨g⟩| ≤ K e^{-m R}`,  `m = -log α / ℓ`,
  `K = 2 Bf Bg |N_f| |N_g| / (α (1 - α))`,

whenever every link of the support of `g` is at blocked distance `≥ R/ℓ - 1` from every
link of the support of `f`.  Neither `K` nor `m` depends on the mesh, so a window that
holds *uniformly* in the mesh (with blocked observables uniformly bounded and of bounded
support) gives the mesh-uniform clustering that `ClusterHypothesis` asks for.  The open
input is exactly that uniform window (plus the exact blocking representation), which is
what the MCRG measurement tests at one scale.
-/

import LGT.General.GenStrongCoupling

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

noncomputable section

/-- `α^d ≤ α⁻¹ e^{-m R}` with `m = -log α / ℓ` once `d ≥ R/ℓ - 1`. -/
theorem pow_le_mass_exp {α ℓ R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hℓ : 0 < ℓ) (d : ℕ)
    (hd : R / ℓ - 1 ≤ d) :
    α ^ d ≤ α⁻¹ * Real.exp (-(-Real.log α / ℓ) * R) := by
  have hlog : Real.log α < 0 := Real.log_neg hα0 hα1
  have hpow : α ^ d = Real.exp (Real.log α * d) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hα0]
  have hinv : α⁻¹ = Real.exp (-Real.log α) := by
    rw [Real.exp_neg, Real.exp_log hα0]
  rw [hpow, hinv, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hR : -(-Real.log α / ℓ) * R = Real.log α * (R / ℓ) := by
    field_simp
  rw [hR]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hlog.le (by linarith : (0:ℝ) ≤ d - (R / ℓ - 1))]

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable [SecondCountableTopology G] [HasHaarProbability G]
variable (d N : ℕ) [Fintype (LatticeLink d N)] [DecidableEq (LatticeLink d N)]

/-- **Mass gap at fixed blocking scale.**  For a local potential in the Dobrushin window
(`0 < α < 1`) on a lattice of spacing `ℓ`, connected correlations of bounded local
observables whose supports are at least `R` apart in physical units decay like
`K e^{-m R}` with `m = -log α / ℓ`. -/
theorem gen_mass_gap_bound [Inhabited G] {ι : Type*} [Fintype ι]
    (supp : ι → Finset (LatticeLink d N))
    (Φ : ι → GaugeConnection G d N → ℝ) (osc : ι → ℝ)
    (hcont : ∀ k, Continuous (Φ k))
    (hloc : ∀ k U V, (∀ e ∈ supp k, U e = V e) → Φ k U = Φ k V)
    (hosc : ∀ k U V, |Φ k U - Φ k V| ≤ osc k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hrow : ∀ x, ∑ y, potInfl d N supp osc x y ≤ α)
    (hcol : ∀ y, ∑ x, potInfl d N supp osc x y ≤ α)
    (dLink : LatticeLink d N → LatticeLink d N → ℕ)
    (h_refl : ∀ x, dLink x x = 0)
    (h_triangle : ∀ x y z, dLink x y ≤ dLink x z + dLink z y)
    (h_far : ∀ u v, dLink u v > 1 → ∀ k, ¬(u ∈ supp k ∧ v ∈ supp k))
    (f g : GaugeConnection G d N → ℝ) (hf_meas : Measurable f) (hg_meas : Measurable g)
    (Bf Bg : ℝ) (hBf_nn : 0 ≤ Bf) (hBg_nn : 0 ≤ Bg)
    (hBf : ∀ σ, |f σ| ≤ Bf) (hBg : ∀ σ, |g σ| ≤ Bg)
    (N_f N_g : Finset (LatticeLink d N))
    (hf_local : ∀ σ τ : GaugeConnection G d N, (∀ e ∈ N_f, σ e = τ e) → f σ = f τ)
    (hg_local : ∀ σ τ : GaugeConnection G d N, (∀ e ∈ N_g, σ e = τ e) → g σ = g τ)
    (ℓ R : ℝ) (hℓ : 0 < ℓ)
    (hsep : ∀ x ∈ N_f, ∀ y ∈ N_g, R / ℓ - 1 ≤ dLink y x) :
    |∫ U, f U * g U ∂(genMeasure G d N (potWeight G d N Φ)) -
        (∫ U, f U ∂(genMeasure G d N (potWeight G d N Φ))) *
          (∫ U, g U ∂(genMeasure G d N (potWeight G d N Φ)))| ≤
      2 * Bf * Bg * N_f.card * N_g.card / (α * (1 - α)) *
        Real.exp (-(-Real.log α / ℓ) * R) := by
  have h := gen_covariance_decay_local G d N supp Φ osc hcont hloc hosc α hα0.le hα1
    hrow hcol dLink h_refl h_triangle h_far f g hf_meas hg_meas Bf Bg hBf_nn hBg_nn
    hBf hBg N_f N_g hf_local hg_local
  refine h.trans ?_
  set E := Real.exp (-(-Real.log α / ℓ) * R)
  have h1α : 0 < 1 - α := by linarith
  have hterm : ∀ x ∈ N_f, ∀ y ∈ N_g, α ^ dLink y x / (1 - α) ≤ α⁻¹ * E / (1 - α) :=
    fun x hx y hy => div_le_div_of_nonneg_right
      (pow_le_mass_exp hα0 hα1 hℓ _ (hsep x hx y hy)) h1α.le
  have hsum : ∑ x ∈ N_f, ∑ y ∈ N_g, α ^ dLink y x / (1 - α) ≤
      N_f.card * (N_g.card * (α⁻¹ * E / (1 - α))) := by
    calc ∑ x ∈ N_f, ∑ y ∈ N_g, α ^ dLink y x / (1 - α)
        ≤ ∑ x ∈ N_f, ∑ y ∈ N_g, α⁻¹ * E / (1 - α) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hterm x hx y hy
      _ = N_f.card * (N_g.card * (α⁻¹ * E / (1 - α))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hBB : 0 ≤ 2 * Bf * Bg := by positivity
  calc 2 * Bf * Bg * ∑ x ∈ N_f, ∑ y ∈ N_g, α ^ dLink y x / (1 - α)
      ≤ 2 * Bf * Bg * (N_f.card * (N_g.card * (α⁻¹ * E / (1 - α)))) :=
        mul_le_mul_of_nonneg_left hsum hBB
    _ = 2 * Bf * Bg * N_f.card * N_g.card / (α * (1 - α)) * E := by
        field_simp

end
