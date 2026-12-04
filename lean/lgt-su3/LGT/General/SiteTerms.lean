/-
Copyright (c) 2026 Michael R. Douglas; SU(n) port and general-action version 2026 dsteele3141.
Released under Apache 2.0 license as described in the file LICENSE.

# Single-link terms do not change the Dobrushin window

Add to a local potential `∑ₖ Φₖ` any family of terms `Ψⱼ`, each depending on one link
only. A single-link term never contains two distinct links, so the influence bound
`tanh(K(x,y)/2)` of `GenStrongCoupling` is unchanged (`potInfl_withLinks`), and every
Dobrushin window of `Φ` is a window of `Φ + Ψ`, whatever the size of the `Ψⱼ`
(`gen_covariance_decay_withLinks`).

Application (DT-YM paper, electroweak section): the lattice SU(2) gauge field with a
fixed-length Higgs doublet. In unitary gauge the Higgs hopping term is
`−κ ∑_links Re tr U_l`, a sum of single-link terms, so the gauge–Higgs model clusters
wherever the pure gauge action does, for every hopping `κ` (the strong-coupling corner of
the Osterwalder–Seiler / Fradkin–Shenker analytic region). The passage to unitary gauge is
standard and not formalised here.
-/

import LGT.General.GenStrongCoupling

set_option linter.unusedSectionVars false

open MeasureTheory

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable [SecondCountableTopology G] [HasHaarProbability G]
variable (d N : ℕ) [Fintype (LatticeLink d N)] [DecidableEq (LatticeLink d N)]

section WithLinks

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Supports of the combined family: `supp k` for the old terms, `{link j}` for the new. -/
def suppWithLinks (supp : ι → Finset (LatticeLink d N)) (link : κ → LatticeLink d N) :
    ι ⊕ κ → Finset (LatticeLink d N) :=
  Sum.elim supp fun j => {link j}

/-- `K(x, y)` of the combined family equals that of the old family when `x ≠ y`. -/
theorem potK_withLinks (supp : ι → Finset (LatticeLink d N)) (link : κ → LatticeLink d N)
    (osc : ι → ℝ) (oscL : κ → ℝ) (x y : LatticeLink d N) (hxy : x ≠ y) :
    potK d N (suppWithLinks d N supp link) (Sum.elim osc oscL) x y = potK d N supp osc x y := by
  unfold potK
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
  have h0 : ∑ j : κ, (if x ∈ suppWithLinks d N supp link (Sum.inr j) ∧
      y ∈ suppWithLinks d N supp link (Sum.inr j) then Sum.elim osc oscL (Sum.inr j) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    rintro ⟨hx, hy⟩
    simp only [suppWithLinks, Sum.elim_inr, Finset.mem_singleton] at hx hy
    exact hxy (hx.trans hy.symm)
  rw [h0, add_zero]
  rfl

/-- **The influence bound is unchanged by single-link terms.** -/
theorem potInfl_withLinks (supp : ι → Finset (LatticeLink d N)) (link : κ → LatticeLink d N)
    (osc : ι → ℝ) (oscL : κ → ℝ) (x y : LatticeLink d N) :
    potInfl d N (suppWithLinks d N supp link) (Sum.elim osc oscL) x y =
      potInfl d N supp osc x y := by
  unfold potInfl
  by_cases hxy : x = y
  · simp [hxy]
  · rw [if_neg hxy, if_neg hxy, potK_withLinks d N supp link osc oscL x y hxy]

/-- **Strong-coupling decay with single-link terms of any size.** If the local potential
`Φ` satisfies the Dobrushin row and column bounds with `α < 1`, then so does `Φ + Ψ` for any
continuous terms `Ψⱼ` each depending only on the link `link j` and bounded in oscillation,
and connected correlations under `exp(−∑Φ − ∑Ψ)` obey the same bound as for `Φ`. -/
theorem gen_covariance_decay_withLinks [Inhabited G]
    (supp : ι → Finset (LatticeLink d N))
    (Φ : ι → GaugeConnection G d N → ℝ) (osc : ι → ℝ)
    (hcont : ∀ k, Continuous (Φ k))
    (hloc : ∀ k U V, (∀ e ∈ supp k, U e = V e) → Φ k U = Φ k V)
    (hosc : ∀ k U V, |Φ k U - Φ k V| ≤ osc k)
    (link : κ → LatticeLink d N) (Ψ : κ → GaugeConnection G d N → ℝ) (oscL : κ → ℝ)
    (hcontL : ∀ j, Continuous (Ψ j))
    (hlocL : ∀ j U V, U (link j) = V (link j) → Ψ j U = Ψ j V)
    (hoscL : ∀ j U V, |Ψ j U - Ψ j V| ≤ oscL j)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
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
    (hg_local : ∀ σ τ : GaugeConnection G d N, (∀ e ∈ N_g, σ e = τ e) → g σ = g τ) :
    |∫ U, f U * g U ∂(genMeasure G d N (potWeight G d N (Sum.elim Φ Ψ))) -
        (∫ U, f U ∂(genMeasure G d N (potWeight G d N (Sum.elim Φ Ψ)))) *
          (∫ U, g U ∂(genMeasure G d N (potWeight G d N (Sum.elim Φ Ψ))))| ≤
      2 * Bf * Bg * ∑ x ∈ N_f, ∑ y ∈ N_g, α ^ dLink y x / (1 - α) := by
  refine gen_covariance_decay_local G d N (suppWithLinks d N supp link) (Sum.elim Φ Ψ)
    (Sum.elim osc oscL) ?_ ?_ ?_ α hα0 hα1 ?_ ?_ dLink h_refl h_triangle ?_ f g hf_meas
    hg_meas Bf Bg hBf_nn hBg_nn hBf hBg N_f N_g hf_local hg_local
  · rintro (k | j)
    · exact hcont k
    · exact hcontL j
  · rintro (k | j) U V h
    · exact hloc k U V h
    · exact hlocL j U V (h _ (Finset.mem_singleton_self _))
  · rintro (k | j) U V
    · exact hosc k U V
    · exact hoscL j U V
  · intro x
    simp only [potInfl_withLinks]
    exact hrow x
  · intro y
    simp only [potInfl_withLinks]
    exact hcol y
  · intro u v huv k
    rcases k with k | j
    · exact h_far u v huv k
    · rintro ⟨hu, hv⟩
      simp only [suppWithLinks, Sum.elim_inr, Finset.mem_singleton] at hu hv
      rw [hu, hv, h_refl] at huv
      exact absurd huv (by norm_num)

end WithLinks
