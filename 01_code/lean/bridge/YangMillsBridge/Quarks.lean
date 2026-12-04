/-
  DT-YM bridge: DT's quarks in the one-loop running

  The construction (YM) is pure gauge; its slope `2 · b0 G`, `b0 = 11 · casimir / (48 π²)`,
  is the gluon loop alone. Here we add the quark loop in the same normalisation, computed
  from DT's quark representation:
  * `quark_index`: DT's colour acts on each colour block of a quark field through the
    three-dimensional defining matrices, whose trace form is `-tr(XY) = 3 ⟨x, y⟩`
    (index 3 against the adjoint Casimir 18: `T_F / C_A = 1/6`, i.e. `(1/2)/3`).
  * `b0q nf = (11 · casimir − 4 · 3 · nf) / (48 π²) = (33 − 2 nf)/(8 π²)`, which is
    `3 β₀ / (8 π²)` with `β₀ = 11 − 2 nf/3`, and `b0q 0` is YM's `b0`.
  * `b0q_pos_iff`: asymptotic freedom (`b0q > 0`) iff `nf ≤ 16`.
  * DT's field content after the truncation ansatz: three generations of four
    colour-triplet five-dimensional fields, each with one chiral zero mode, give six Dirac
    flavours and `β₀ = 7` (`dt_beta0`).
  * Without the ansatz every five-dimensional field adds a full Dirac partner flavour at
    each partner level; `af_iff_no_partner_level`: asymptotic freedom holds iff no
    partner level is open, so the first level (`nf = 18`) already destroys it.
  * `dt_quark_running`: IF a constructed family runs with the quark-corrected slope, then
    in DT's normalisation `g² ln(1/a) → 8π²/7`. The hypothesis is not supplied by YM,
    which contains no quarks.
-/

import YangMillsBridge.OneLoop

set_option autoImplicit false

noncomputable section

namespace DTYM.Quarks

open DTYM.SU3 DTYM.Existence DTYM.OneLoop Matrix YM YM.Gauge Filter Topology
open scoped InnerProductSpace

/-- **Dynkin index of DT's quark representation** in YM's colour normalisation. -/
theorem quark_index (x y : G.Color) :
    -(G.colorMat x * G.colorMat y).trace.re = 3 * ⟪x, y⟫_ℝ := by
  have h := G.trace_color x y
  have hr : (G.repDim : ℝ) = 3 := by
    show ((2 + 1 : ℕ) : ℝ) = 3
    norm_num
  rw [hr] at h
  exact h

/-- Index over Casimir: `T_F / C_A = 1/6`. -/
theorem index_over_casimir : (3 : ℝ) / SUthree.casimir = 1 / 6 := by
  rw [su3_casimir]; norm_num

/-- One-loop coefficient with `nf` Dirac quark flavours, YM's normalisation. -/
def b0q (nf : ℕ) : ℝ := (11 * SUthree.casimir - 4 * 3 * nf) / (48 * Real.pi ^ 2)

/-- With no quarks it is the construction's own coefficient. -/
theorem b0q_zero : b0q 0 = Pert.Asymptotics.b0 SUthree := by
  simp [b0q, Pert.Asymptotics.b0]

theorem b0q_eq (nf : ℕ) : b0q nf = (33 - 2 * nf) / (8 * Real.pi ^ 2) := by
  rw [b0q, su3_casimir]
  have : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- In standard units: `b0q = 3 β₀ / (8π²)`, `β₀ = 11 − 2 nf / 3`. -/
theorem b0q_eq_beta0 (nf : ℕ) :
    b0q nf = 3 * (11 - 2 / 3 * (nf : ℝ)) / (8 * Real.pi ^ 2) := by
  rw [b0q_eq]; ring

/-- **Asymptotic freedom with quarks iff `nf ≤ 16`.** -/
theorem b0q_pos_iff (nf : ℕ) : 0 < b0q nf ↔ nf ≤ 16 := by
  have hpi : (0 : ℝ) < 8 * Real.pi ^ 2 := by positivity
  rw [b0q_eq]
  constructor
  · intro h
    have h' : 0 < (33 : ℝ) - 2 * nf := (div_pos_iff_of_pos_right hpi).mp h
    by_contra hc
    have : (17 : ℝ) ≤ nf := by exact_mod_cast (by omega : 17 ≤ nf)
    linarith
  · intro h
    have : (nf : ℝ) ≤ 16 := by exact_mod_cast h
    exact div_pos (by linarith) hpi

/-! ### DT's field content -/

/-- Generations. -/
def generations : ℕ := 3

/-- Colour-triplet five-dimensional fields per generation (`u_L`, `d_L`, `u_R`, `d_R`). -/
def tripletFieldsPerGeneration : ℕ := 4

/-- Colour-triplet five-dimensional fields. -/
def tripletFields : ℕ := generations * tripletFieldsPerGeneration

/-- After the truncation ansatz each field keeps one chiral zero mode; two chiral modes
make one Dirac flavour. -/
def zeroModeFlavours : ℕ := tripletFields / 2

theorem tripletFields_eq : tripletFields = 12 := rfl

theorem zeroModeFlavours_eq : zeroModeFlavours = 6 := rfl

/-- Without the ansatz, each open partner level adds one Dirac partner per field. -/
def flavoursWithPartners (levels : ℕ) : ℕ := zeroModeFlavours + levels * tripletFields

/-- **DT's truncated quark content gives `β₀ = 7`** and is asymptotically free. -/
theorem dt_beta0 : b0q zeroModeFlavours = 3 * 7 / (8 * Real.pi ^ 2) ∧ 0 < b0q zeroModeFlavours := by
  refine ⟨?_, (b0q_pos_iff _).mpr (by decide)⟩
  rw [b0q_eq_beta0, zeroModeFlavours_eq]
  norm_num

/-- **The partners destroy asymptotic freedom at the first level.** -/
theorem af_iff_no_partner_level (levels : ℕ) :
    0 < b0q (flavoursWithPartners levels) ↔ levels = 0 := by
  rw [b0q_pos_iff, flavoursWithPartners, zeroModeFlavours_eq, tripletFields_eq]
  omega

theorem first_partner_level : b0q (flavoursWithPartners 1) < 0 := by
  rw [b0q_eq]
  have hpi : (0 : ℝ) < 8 * Real.pi ^ 2 := by positivity
  apply div_neg_of_neg_of_pos _ hpi
  simp [flavoursWithPartners, zeroModeFlavours_eq, tripletFields_eq]
  norm_num

/-- **Conditional running with DT's quarks.** If a constructed family runs with the
quark-corrected slope `2 · b0q 6`, then in DT's normalisation `g² ln(1/a) → 8π²/7`
(`α_s ln(1/a) → 2π/7`) and `g² → 0`. YM supplies no such family: it has no quarks. -/
theorem dt_quark_running {Gg : YangMills.GaugeGroup} (W : YangMills.WilsonFamily Gg)
    (hrun : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ p,
      |W.beta N p / Real.log (W.mesh N)⁻¹ - 2 * b0q zeroModeFlavours| < ε) (p : ℕ) :
    Tendsto (fun N => (6 / W.beta N p) * Real.log (W.mesh N)⁻¹) atTop
        (𝓝 (8 * Real.pi ^ 2 / 7)) ∧
      Tendsto (fun N => 6 / W.beta N p) atTop (𝓝 0) := by
  have hs : 2 * b0q zeroModeFlavours = 21 / (4 * Real.pi ^ 2) := by
    rw [dt_beta0.1]; ring
  rw [hs] at hrun
  have hpi : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have h := DTYM.Wilson.af_of_running W (21 / (4 * Real.pi ^ 2)) (by positivity) hrun 6 p
  have hv : (6 : ℝ) / (21 / (4 * Real.pi ^ 2)) = 8 * Real.pi ^ 2 / 7 := by
    field_simp; ring
  rw [hv] at h
  exact h

end DTYM.Quarks
