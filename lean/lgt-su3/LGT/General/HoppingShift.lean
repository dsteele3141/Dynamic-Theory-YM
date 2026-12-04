/-
Copyright (c) 2026 Michael R. Douglas; SU(n) port and general-action version 2026 dsteele3141
Released under Apache 2.0 license.

# Heavy Wilson quarks at strong coupling: the leading hopping term

For Wilson quarks, `D = 1 - κ H` with `H_{x,x+μ} = (1 - γ_μ) U_μ(x)` and
`H_{x+μ,x} = (1 + γ_μ) U_μ(x)†`. The weight of `n_f` flavours is
`det D^{n_f} = exp(-n_f Σ_n κ^n Tr H^n / n)`. This file proves the facts that turn the
order-`κ⁴` term into a shift of the Wilson coupling, and the resulting mass gap:

* `gamma_clifford`, `gamma_hermitian`: explicit Euclidean gamma matrices over `ℤ[i]`;
* `backtrack_zero`: `(1 - γ_μ)(1 + γ_μ) = 0`, so backtracking paths vanish and the first
  closed loops are plaquettes;
* `plaquette_spin_trace`: `tr[(1-γ_μ)(1-γ_ν)(1+γ_μ)(1+γ_ν)] = -8` for all 12 oriented planes;
* `kappa4_coeff`: the order-`κ⁴` plaquette coefficient per flavour is `16` (in the weight
  `exp(+16 n_f κ⁴ Σ_P Re tr U_P)`), i.e. a shift `β → β + 16 n_f κ⁴` in this library's
  normalisation (`β_Wilson → β_Wilson + 48 n_f κ⁴`);
* `boltzmannWeight_mul_hopping`: the truncated weight is a constant times the Wilson weight at
  the shifted coupling;
* `su3_mass_gap_heavy_quarks`: exponential clustering when `0 < β` and
  `β + 16 n_f κ⁴ < 1/19`;
* `hopping_shift_small`: for `n_f = 2` and `κ ≤ 1/16` (the convergence region `κ ‖H‖ < 1`) the
  shift is below one per cent of the window.

The hopping expansion itself (the identity for `det D` and the enumeration of length-4 loops
on the lattice) is not formalised; the terms of order `κ⁶` and higher are not included.
-/
import LGT.MassGap.SU3Averaged

open Matrix

namespace HoppingShift

/-- The imaginary unit in `ℤ[i]`. -/
def ii : GaussianInt := ⟨0, 1⟩

/-- Euclidean gamma matrices (chiral basis): `γ_k = [[0, -iσ_k], [iσ_k, 0]]`,
`γ_4 = [[0, 1], [1, 0]]`. -/
def gam : Fin 4 → Matrix (Fin 4) (Fin 4) GaussianInt
  | 0 => !![0, 0, 0, -ii; 0, 0, -ii, 0; 0, ii, 0, 0; ii, 0, 0, 0]
  | 1 => !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0]
  | 2 => !![0, 0, -ii, 0; 0, 0, 0, ii; ii, 0, 0, 0; 0, -ii, 0, 0]
  | 3 => !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- Clifford algebra: `γ_a γ_b + γ_b γ_a = 2 δ_ab`. -/
theorem gamma_clifford :
    ∀ a b : Fin 4, gam a * gam b + gam b * gam a = if a = b then 2 else 0 := by
  decide

/-- The gamma matrices are Hermitian. -/
theorem gamma_hermitian : ∀ a : Fin 4, (gam a)ᴴ = gam a := by
  decide

/-- Backtracking steps vanish: `(1 - γ_μ)(1 + γ_μ) = 0`. -/
theorem backtrack_zero : ∀ μ : Fin 4, (1 - gam μ) * (1 + gam μ) = 0 := by
  decide

/-- The spin trace around an oriented plaquette is `-8` in every plane. -/
theorem plaquette_spin_trace :
    ∀ μ ν : Fin 4, μ ≠ ν →
      trace ((1 - gam μ) * (1 - gam ν) * (1 + gam μ) * (1 + gam ν)) = -8 := by
  decide

/-- The order-`κ⁴` coefficient of `Re tr U_P` per flavour in `log det D`'s exponent:
`-(1/4)` from `-Tr H⁴/4`, `4` starting points per oriented plaquette, spin trace `-8`, and
`tr U_P + tr U_P† = 2 Re tr U_P`. -/
theorem kappa4_coeff : -(1 / 4 : ℚ) * 4 * (-8) * 2 = 16 := by norm_num

/-- In the Wilson normalisation `exp((β_W/3) Σ Re tr U_P)` the shift is `48 n_f κ⁴`. -/
theorem wilson_shift (nf κ : ℝ) : 3 * (16 * nf * κ ^ 4) = 48 * nf * κ ^ 4 := by ring

variable (G : Type*) (n : ℕ) [Group G] [HasGaugeTrace G n]
  (d N : ℕ)

/-- The truncated quark-corrected weight is a constant times the Wilson weight at the shifted
coupling `β + c` (`c = 16 n_f κ⁴`). The constant cancels in every normalised expectation. -/
theorem boltzmannWeight_mul_hopping (β c : ℝ) (U : GaugeConnection G d N)
    (plaq : Finset (LatticePlaquette d N)) :
    boltzmannWeight G n d N β U plaq *
        Real.exp (c * ∑ p ∈ plaq, gaugeReTr G n (plaquetteHolonomy U p)) =
      Real.exp (c * n * plaq.card) * boltzmannWeight G n d N (β + c) U plaq := by
  simp only [boltzmannWeight, wilsonAction, wilsonPlaquetteCost, ← Real.exp_add]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- Heavy quarks keep the SU(3) mass gap: with the order-`κ⁴` hopping term included, the
quark-corrected theory is the Wilson theory at `β + 16 n_f κ⁴`, which clusters exponentially
whenever that coupling is in the window `(0, 1/19)`. -/
theorem su3_mass_gap_heavy_quarks (β nf κ : ℝ) (hβ : 0 < β) (hnf : 0 ≤ nf)
    (hwin : β + 16 * nf * κ ^ 4 < 1 / 19) :
    ∃ m : ℝ, 0 < m ∧ ∃ C : ℝ, ∀ (N : ℕ) [NeZero N] (_ : 2 < N)
      [Fintype (LatticeLink 4 N)] [DecidableEq (LatticeLink 4 N)]
      (plaq : Finset (LatticePlaquette 4 N)) (p q : LatticePlaquette 4 N),
      |connected2pt (SU 3) 3 4 N (β + 16 * nf * κ ^ 4) plaq
          (plaqObs (SU 3) 3 4 N p) (plaqObs (SU 3) 3 4 N q)| ≤
        C * Real.exp (-m * ↑(latticePlaquetteDist 4 N p q)) :=
  su3_mass_gap_4d_of_lt_19 _ (by positivity) hwin

/-- For `n_f = 2` and `κ ≤ 1/16` the shift `16 n_f κ⁴` is below one per cent of the window
`1/19`. -/
theorem hopping_shift_small (κ : ℝ) (h0 : 0 ≤ κ) (h : κ ≤ 1 / 16) :
    16 * 2 * κ ^ 4 < (1 / 100) * (1 / 19) := by
  have : κ ^ 4 ≤ (1 / 16) ^ 4 := pow_le_pow_left₀ h0 h 4
  nlinarith

end HoppingShift
