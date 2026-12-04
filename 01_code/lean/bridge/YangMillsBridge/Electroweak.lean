/-
  DT-YM bridge: DT's electroweak sector

  DT derives a global SU(2)_L x U(1)_Y acting on its chiral zero modes, the left-handed
  lepton doublet and |Y| = 1/2 (ledger Q6, `su2_from_5d.sage`); the gauging, the Higgs
  doublet and the Yukawas are adopted exactly as in the SM (Q5, Q6, Q12, Q13). Here:

  * The weak group. `SUtwo` (YM's defining SU(2)) is simple and YM's Wilson existence
    theorem holds for it (`weak_existence`, YM's own worked example). Its adjoint Casimir in
    YM's normalisation is `8 = 2N²` (`su2_casimir`, from `tr(ad x)² = −8`, `⟨x, x⟩ = 1` at
    x = diag(i, −i)), so the pure-gauge slope is `2 b0 = 11/(3π²)` (`su2_slope`), i.e.
    β₀ = 22/3, and the constructed SU(2) family runs with it (`weak_running`).
  * Matter in the weak running (`b0w`), with the doublet index `−tr XY = 2⟨x, y⟩`
    (`doublet_index`): DT's content after the truncation ansatz, twelve left-handed
    doublets (three generations of three coloured quark doublets and one lepton doublet)
    plus the adopted Higgs doublet, gives `β₀ = 19/6 > 0` (`dt_weak_beta0`); each open
    partner level adds twelve Dirac doublets and asymptotic freedom holds iff no level is
    open (`weak_af_iff_no_partner_level`).
  * Hypercharge is never asymptotically free: its coefficient is a sum of squares
    (`hyper_b_nonneg`); for DT's content it is `41/6` (`dt_hyper_b`).
  * Anomalies. With DT's lepton hypercharges `Y_L = −1/2`, `Y_e^c = 1` and `Nc` colours,
    the four perturbative anomaly conditions (SU(2)²Y, SU(3)²Y, grav²Y, Y³) hold iff
    `Y_Q = 1/(2Nc)` and `{Y_u^c, Y_d^c} = {−1/2 − 1/(2Nc), 1/2 − 1/(2Nc)}`
    (`anomaly_free_iff`), i.e. `Q_u = 1/2 + 1/(2Nc)`; at `Nc = 3` these are the SM values
    (`anomaly_free_three`). Witten's global SU(2) anomaly needs an even number of
    doublets per generation, `Nc + 1`, i.e. odd `Nc` (`witten_iff_odd`).
  Not claimed: a constructed electroweak theory (U(1)_Y is not asymptotically free), the
  Higgs sector, or a lattice chiral gauge theory.
-/

import YangMillsBridge.Quarks
import YM.Examples.SU2

set_option autoImplicit false

noncomputable section

namespace DTYM.Electroweak

open Matrix Function Filter NormedSpace YM YM.Gauge YM.Next.Foundations
open scoped Topology Matrix.Norms.Frobenius BigOperators InnerProductSpace

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev G := SUtwo

/-! ## The weak group: generators and coordinates (as in `YM.Examples.SU2`) -/

abbrev A : M := !![Complex.I, 0; 0, -Complex.I]
abbrev B : M := !![0, 1; -1, 0]
abbrev C : M := !![0, Complex.I; Complex.I, 0]

private lemma lies (X:M) (hh:star X = -X)(ht:X*X= -(1:M))
    (h:∀ (c s:ℝ),s^2+c^2=1 → det (c • (1:M)+s • X)=1) : X∈ G.lie:= by
    let f(z:ℝ): M:= Real.cos z • (1:M)+ Real.sin z • X
    have hF : HasDerivAt f X 0:= by
        have hh:= ((Real.hasDerivAt_cos 0).smul_const (1:M)).add ((Real.hasDerivAt_sin 0).smul_const X); simpa using! hh
    refine G.tangent_generates (f:=f) hF (by change f 0 = (1:M); simp [f]) fun t=>?_
    let s:= Real.sin t; let c:= Real.cos t; have he:s^2+c^2=1:=Real.sin_sq_add_cos_sq t
    have hz: f t ∈ unitary M:= by
        apply Matrix.mem_unitaryGroup_iff.mpr
        change (c • (1:M)+ s • X) * star (c • (1:M)+ s • X)= _
        rw [star_add,star_smul,star_smul,star_one, hh]; simp_rw [star_trivial]; rw [mul_add,add_mul,add_mul, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,smul_mul_smul_comm,one_mul,one_mul,mul_one,mul_neg,ht];
        rw[neg_neg];
        conv_rhs=> rw [← one_smul ℝ (1:M),← he]
        module
    let x : GaugeU G.n := ⟨f t,hz⟩; have hx:x∈ G.imageGroup:= h c s he
    exact ⟨⟨x,hx⟩,rfl⟩

local macro "entry" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_eq_conjTranspose, Complex.star_def,A,B,C,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im, Complex.neg_im]))

lemma a_in : A∈ G.lie:=by
   apply lies (X:=A)
   · entry
   · entry
   intro c s he; rw [Matrix.det_fin_two]; norm_num [A,Complex.real_smul]; ring_nf; simp; exact_mod_cast ((add_comm (c^2) _).trans he : c^2+s^2=1)
lemma b_in:B∈ G.lie:=by
   apply lies (X:=B)
   · entry
   · entry
   intro c s he; rw [Matrix.det_fin_two]; norm_num [B,Complex.real_smul];ring_nf; norm_cast; linarith only[he]
private abbrev comm(x y:M):M:=x*y-y*x
private lemma ab : comm A B=(2:ℝ) • C:=by unfold comm;rw [two_smul];entry
private lemma drank {L:Submodule ℝ M}{x:M}{c:ℝ}(h:c • x∈L)(he:c≠0):x∈L:=by simpa only[smul_smul,inv_mul_cancel₀ he,one_smul] using L.smul_mem c⁻¹ h
lemma c_in:C∈ G.lie:=drank (c:=2) (ab ▸ (show comm A B∈G.lie from G.bracket_mem a_in b_in)) (by norm_num)

private lemma trzero(X:M)(ht:X∈ G.lie): X 0 0+X 1 1=0:=by
    let f(t:ℝ):= NormedSpace.exp (t • X)
    have hV:HasDerivAt f X 0:=by simpa only[zero_smul,NormedSpace.exp_zero,one_mul] using! hasDerivAt_exp_smul_const X (0:ℝ)
    have hv(t:ℝ):det (f t)=1:=by
        obtain ⟨q,hp⟩:= (show G.Generates X from ht) t
        change G.mat q=f t at hp; rw[← hp]; exact q.property
    have hh(i j:Fin 2):HasDerivAt (fun t=> f t i j) (X i j) 0:=by
        let A : M →L[ℝ] ℂ:= LinearMap.toContinuousLinearMap { toFun:=fun y=> y i j, map_add':=fun _ _ => rfl, map_smul':=fun _ _=> rfl }
        exact A.hasFDerivAt.comp_hasDerivAt _ hV
    have hz:= ((hh 0 0).mul (hh 1 1)).sub ((hh 0 1).mul (hh 1 0));
    have hH: HasDerivAt (fun t=> det (f t)) _ 0 := hz.congr_of_eventuallyEq (Eventually.of_forall (fun t=> Matrix.det_fin_two ..))
    simp_rw [hv] at hH; simpa only [show f 0=(1:M) by simp [f],Matrix.one_apply, ite_true, show ¬(1:Fin 2)=0 from by decide, show ¬(0:Fin 2)=1 from by decide, ite_false, zero_mul,mul_zero,one_mul,mul_one,sub_zero, zero_add, ↓reduceIte] using hH.unique (hasDerivAt_const ..)

private lemma express(X:M)(ht:X∈ G.lie):∃ a b c:ℝ, X=a • A+b • B+c • C:=by
    have he:= trzero X ht
    let a:=(X 0 0).im; let b:=(X 0 1).re; let c:=(X 0 1).im; refine ⟨a,b,c,?_⟩
    have hp(x y:Fin 2): (star (X y x))= -(X x y):= congr_fun (congr_fun (G.generates_skew ht) x) y
    have hX: (X 1 1)= -(X 0 0):= (neg_eq_iff_add_eq_zero.mpr he).symm
    have hY:(X 1 0)= -(star (X 0 1)):=by rw [hp,neg_neg]
    have hz: (X 0 0).re=0:=by have hu:=congr_arg Complex.re (hp 0 0); simp only [Complex.star_def,Complex.conj_re,Complex.neg_re] at hu;linarith only[hu]
    ext i j;fin_cases i<;> fin_cases j<;> simp [A,B,C,Complex.real_smul,hX,hY,a,b,c]<;> apply Complex.ext<;> simp[hz]

/-- Coordinates of an element of su(2) in the basis `A, B, C`. -/
def coords : G.Alg →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun X := ![(X.1 0 0).im, (X.1 0 1).re, (X.1 0 1).im]
  map_add' X Y := by ext k; fin_cases k <;> simp
  map_smul' r X := by ext k; fin_cases k <;> simp

theorem coords_injective : Function.Injective coords := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  obtain ⟨a, b, c, h⟩ := express X.1 X.2
  have e0 := congrFun hX 0
  have e1 := congrFun hX 1
  have e2 := congrFun hX 2
  simp [coords, h, Complex.real_smul] at e0 e1 e2
  apply Subtype.ext
  show X.1 = 0
  rw [h, e0, e1, e2]
  simp only [zero_smul, add_zero]
  rfl

theorem coords_surjective : Function.Surjective coords := by
  intro v
  let X : M := v 0 • A + v 1 • B + v 2 • C
  have hX : X ∈ G.lie :=
    G.lie.add_mem (G.lie.add_mem (G.lie.smul_mem _ a_in) (G.lie.smul_mem _ b_in))
      (G.lie.smul_mem _ c_in)
  refine ⟨⟨X, hX⟩, ?_⟩
  ext k
  fin_cases k <;> simp [coords, X, Complex.real_smul]

def cE : G.Alg ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.ofBijective coords ⟨coords_injective, coords_surjective⟩

/-- `dim su(2) = 3`. -/
theorem su2_finrank : Module.finrank ℝ G.Alg = 3 := by
  rw [cE.finrank_eq, Module.finrank_fin_fun]

def genMat : Fin 3 → M := ![A, B, C]

lemma genMat_mem (k : Fin 3) : genMat k ∈ G.lie := by
  fin_cases k
  exacts [a_in, b_in, c_in]

lemma cE_gen (k : Fin 3) : cE ⟨genMat k, genMat_mem k⟩ = Pi.single k 1 := by
  show coords _ = _
  ext j
  fin_cases k <;> fin_cases j <;> simp [coords, genMat]

def gb : Module.Basis (Fin 3) ℝ G.Alg := Module.Basis.ofEquivFun cE

lemma gb_apply (k : Fin 3) : gb k = ⟨genMat k, genMat_mem k⟩ := by
  rw [gb, Module.Basis.coe_ofEquivFun]
  exact (LinearEquiv.symm_apply_eq cE).mpr (cE_gen k).symm

lemma gb_repr (X : G.Alg) (k : Fin 3) : gb.repr X k = cE X k := by
  simp [gb]

/-! ## The adjoint Casimir and the slope -/

/-- The colour of `A = diag(i, −i)`. -/
def x0 : G.Color := G.colorIso.symm ⟨A, a_in⟩

lemma colorMat_x0 : G.colorMat x0 = A := by
  simp [YM.Gauge.colorMat, x0]

lemma colorMat_symm (X : G.Alg) : G.colorMat (G.colorIso.symm X) = X.1 := by
  simp [YM.Gauge.colorMat]

lemma conj_val (k : Fin 3) :
    (G.colorIso.conj (G.ad x0 * G.ad x0) ⟨genMat k, genMat_mem k⟩).1 =
      A * (A * genMat k - genMat k * A) - (A * genMat k - genMat k * A) * A := by
  rw [LinearEquiv.conj_apply]
  change G.colorMat (G.ad x0 (G.ad x0 (G.colorIso.symm ⟨genMat k, genMat_mem k⟩))) = _
  rw [colorMat_ad, colorMat_ad, colorMat_x0, colorMat_symm]
  rfl

lemma diag_entry (k : Fin 3) :
    cE (G.colorIso.conj (G.ad x0 * G.ad x0) ⟨genMat k, genMat_mem k⟩) k = ![0, -4, -4] k := by
  show coords _ k = _
  simp only [coords, LinearMap.coe_mk, AddHom.coe_mk]
  rw [conj_val]
  fin_cases k <;>
    simp [genMat] <;> ring_nf

/-- `tr (ad x0)² = −8`. -/
theorem trace_ad_sq : LinearMap.trace ℝ G.Color (G.ad x0 * G.ad x0) = -8 := by
  rw [← LinearMap.trace_conj' (G.ad x0 * G.ad x0) G.colorIso,
    LinearMap.trace_eq_matrix_trace ℝ gb, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, gb_apply, gb_repr, diag_entry]
  simp [Fin.sum_univ_three]
  norm_num

/-- `⟨x0, x0⟩ = 1` (YM's normalisation, `N = 2`). -/
theorem inner_x0 : ⟪x0, x0⟫_ℝ = 1 := by
  have h := G.trace_color x0 x0
  have hr : (G.repDim : ℝ) = 2 := by
    show ((1 + 1 : ℕ) : ℝ) = 2
    norm_num
  have ht : -(A * A).trace.re = 2 := by
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  have key : -(G.colorMat x0 * G.colorMat x0).trace.re = 2 := by
    rw [colorMat_x0]; exact ht
  rw [key, hr] at h
  linarith

/-- **The adjoint Casimir of the weak group is 8** (= 2N² in YM's normalisation). -/
theorem su2_casimir : SUtwo.casimir = 8 := by
  have h := G.trace_adjoint YM.Examples.SU2.simple x0 x0
  rw [trace_ad_sq, inner_x0] at h
  linarith

/-- **Pure-gauge slope**: `2 b0 = 11/(3π²)`, i.e. `b0 = N β₀/(8π²)` with `β₀ = 22/3`. -/
theorem su2_slope : 2 * Pert.Asymptotics.b0 SUtwo = 11 / (3 * Real.pi ^ 2) := by
  rw [Pert.Asymptotics.b0, su2_casimir]
  have : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **YM's existence theorem for the weak group** (YM's own worked example). -/
theorem weak_existence :
    Nonperturbative.Headline.WilsonExistence.{0,0} SUtwo YM.Examples.SU2.simple 1 :=
  YM.Examples.SU2.existence

/-- **The constructed SU(2) family runs with slope `11/(3π²)`.** -/
theorem weak_running (F : YM.Family SUtwo) (h : F.Makes) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ N p : ℕ, m ≤ N →
      |F.path.β N p m / F.S.scale m - 11 / (3 * Real.pi ^ 2)| < ε := by
  rw [← su2_slope]
  exact Pert.Asymptotics.zeroUp_bound F h hε

/-! ## Matter in the weak running -/

/-- **Doublet index**: `−tr XY = 2 ⟨x, y⟩` on the defining representation. -/
theorem doublet_index (x y : G.Color) :
    -(G.colorMat x * G.colorMat y).trace.re = 2 * ⟪x, y⟫_ℝ := by
  have h := G.trace_color x y
  have hr : (G.repDim : ℝ) = 2 := by
    show ((1 + 1 : ℕ) : ℝ) = 2
    norm_num
  rw [hr] at h
  exact h

/-- One-loop coefficient of SU(2) with `nW` left-handed (Weyl) doublets and `nS` complex
scalar doublets, YM's normalisation: `(11 C_A − 2·2·nW − 2·nS)/(48π²)` (index 2). -/
def b0w (nW nS : ℕ) : ℝ := (11 * SUtwo.casimir - 2 * 2 * nW - 2 * nS) / (48 * Real.pi ^ 2)

theorem b0w_zero : b0w 0 0 = Pert.Asymptotics.b0 SUtwo := by
  simp [b0w, Pert.Asymptotics.b0]

/-- In standard units: `b0w = 2 β₀/(8π²)`, `β₀ = 22/3 − nW/3 − nS/6`. -/
theorem b0w_eq_beta0 (nW nS : ℕ) :
    b0w nW nS = 2 * (22 / 3 - (nW : ℝ) / 3 - (nS : ℝ) / 6) / (8 * Real.pi ^ 2) := by
  rw [b0w, su2_casimir]
  have : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem b0w_pos_iff (nW nS : ℕ) : 0 < b0w nW nS ↔ 2 * nW + nS < 44 := by
  have hpi : (0 : ℝ) < 48 * Real.pi ^ 2 := by positivity
  rw [b0w, su2_casimir, div_pos_iff_of_pos_right hpi]
  constructor
  · intro h
    have : (2 * nW + nS : ℝ) < 44 := by linarith
    exact_mod_cast this
  · intro h
    have : (2 * nW + nS : ℝ) < 44 := by exact_mod_cast h
    linarith

/-- Left-handed doublets per generation: three coloured quark doublets, one lepton doublet. -/
def doubletsPerGeneration : ℕ := 3 + 1

def doublets : ℕ := DTYM.Quarks.generations * doubletsPerGeneration

theorem doublets_eq : doublets = 12 := rfl

/-- The adopted Higgs doublet (ledger Q12). -/
def higgsDoublets : ℕ := 1

/-- **DT's truncated content gives `β₀ = 19/6`**, asymptotically free. -/
theorem dt_weak_beta0 :
    b0w doublets higgsDoublets = 2 * (19 / 6) / (8 * Real.pi ^ 2) ∧
      0 < b0w doublets higgsDoublets := by
  refine ⟨?_, (b0w_pos_iff _ _).mpr (by decide)⟩
  rw [b0w_eq_beta0, doublets_eq]
  norm_num [higgsDoublets]

/-- Without the ansatz each doublet field adds a Dirac partner doublet (two Weyl doublets)
at each open level. -/
def doubletsWithPartners (levels : ℕ) : ℕ := doublets + levels * (2 * doublets)

/-- **The partners destroy weak asymptotic freedom at the first level.** -/
theorem weak_af_iff_no_partner_level (levels : ℕ) :
    0 < b0w (doubletsWithPartners levels) higgsDoublets ↔ levels = 0 := by
  rw [b0w_pos_iff, doubletsWithPartners, doublets_eq, higgsDoublets]
  omega

/-! ## Hypercharge -/

/-- One-loop coefficient of `α_Y` (`dα_Y⁻¹/d ln μ = −b/(2π)`): `(2/3) ΣY²` over Weyl
fermions plus `(1/3) ΣY²` over complex scalars, multiplicities included. -/
def hyperB {ι κ : Type*} [Fintype ι] [Fintype κ] (yF : ι → ℝ) (yS : κ → ℝ) : ℝ :=
  2 / 3 * ∑ i, yF i ^ 2 + 1 / 3 * ∑ k, yS k ^ 2

/-- **Hypercharge is never asymptotically free**: its coefficient is a sum of squares. -/
theorem hyper_b_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (yF : ι → ℝ) (yS : κ → ℝ) :
    0 ≤ hyperB yF yS := by
  unfold hyperB
  have h1 : 0 ≤ ∑ i, yF i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : 0 ≤ ∑ k, yS k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  positivity

/-- `Σ Y²` over one generation of left-handed Weyl fields (`Q` ×6, `u^c` ×3, `d^c` ×3,
`L` ×2, `e^c` ×1) with `Nc` colours. -/
def genY2 (Nc : ℕ) (yQ yu yd yL ye : ℝ) : ℝ :=
  2 * Nc * yQ ^ 2 + Nc * yu ^ 2 + Nc * yd ^ 2 + 2 * yL ^ 2 + ye ^ 2

theorem genY2_dt : genY2 3 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1 = 10 / 3 := by
  norm_num [genY2]

/-- **DT's hypercharge coefficient**: three generations plus the Higgs doublet (`Y = 1/2`,
two complex components) give `b = 41/6 > 0`. -/
theorem dt_hyper_b :
    2 / 3 * (DTYM.Quarks.generations * genY2 3 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1) +
      1 / 3 * (2 * (1 / 2 : ℝ) ^ 2) = 41 / 6 := by
  rw [genY2_dt]; norm_num [DTYM.Quarks.generations]

/-! ## Anomaly cancellation -/

/-- SU(2)² Y. -/
def anSU2 (Nc : ℕ) (yQ yL : ℝ) : ℝ := Nc * yQ + yL
/-- SU(3)² Y. -/
def anSU3 (yQ yu yd : ℝ) : ℝ := 2 * yQ + yu + yd
/-- grav² Y. -/
def anGrav (Nc : ℕ) (yQ yu yd yL ye : ℝ) : ℝ := 2 * Nc * yQ + Nc * yu + Nc * yd + 2 * yL + ye
/-- Y³. -/
def anCubic (Nc : ℕ) (yQ yu yd yL ye : ℝ) : ℝ :=
  2 * Nc * yQ ^ 3 + Nc * yu ^ 3 + Nc * yd ^ 3 + 2 * yL ^ 3 + ye ^ 3

/-- SU(3)³: two triplets (`Q`) against two antitriplets (`u^c`, `d^c`) per generation. -/
theorem anSU3cubed : (2 : ℤ) * 1 - 1 - 1 = 0 := by norm_num

/-- **Anomaly cancellation fixes the quark hypercharges.** Given DT's lepton hypercharges
`Y_L = −1/2`, `Y_e^c = 1` and `Nc ≥ 1` colours, the perturbative anomalies vanish iff
`Y_Q = 1/(2Nc)` and `{Y_u^c, Y_d^c} = {−1/2 − 1/(2Nc), 1/2 − 1/(2Nc)}`. -/
theorem anomaly_free_iff (Nc : ℕ) (hN : 0 < Nc) (yQ yu yd : ℝ) :
    (anSU2 Nc yQ (-1 / 2) = 0 ∧ anSU3 yQ yu yd = 0 ∧ anGrav Nc yQ yu yd (-1 / 2) 1 = 0 ∧
        anCubic Nc yQ yu yd (-1 / 2) 1 = 0) ↔
      yQ = 1 / (2 * Nc) ∧
        ((yu = -1 / 2 - 1 / (2 * Nc) ∧ yd = 1 / 2 - 1 / (2 * Nc)) ∨
          (yu = 1 / 2 - 1 / (2 * Nc) ∧ yd = -1 / 2 - 1 / (2 * Nc))) := by
  have hn : (0 : ℝ) < Nc := by exact_mod_cast hN
  have hn0 : (Nc : ℝ) ≠ 0 := hn.ne'
  unfold anSU2 anSU3 anGrav anCubic
  constructor
  · rintro ⟨h2, h3, -, hc⟩
    have hQ : yQ = 1 / (2 * Nc) := by field_simp; linarith
    have hd : yd = -1 / Nc - yu := by
      rw [hQ] at h3; field_simp at h3 ⊢; linarith
    refine ⟨hQ, ?_⟩
    rw [hQ, hd] at hc
    have key : (yu - (1 / 2 - 1 / (2 * Nc))) * (yu - (-1 / 2 - 1 / (2 * Nc))) = 0 := by
      field_simp at hc ⊢
      linear_combination (-1 / 3 : ℝ) * hc
    rcases mul_eq_zero.mp key with h | h
    · right
      refine ⟨by linarith, ?_⟩
      rw [hd]; field_simp at h ⊢; linarith
    · left
      refine ⟨by linarith, ?_⟩
      rw [hd]; field_simp at h ⊢; linarith
  · rintro ⟨hQ, (⟨hu, hd⟩ | ⟨hu, hd⟩)⟩ <;> subst hQ hu hd <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **At `Nc = 3`: the SM hypercharges** `Y_Q = 1/6`, `{Y_u^c, Y_d^c} = {−2/3, 1/3}`. -/
theorem anomaly_free_three (yQ yu yd : ℝ) :
    (anSU2 3 yQ (-1 / 2) = 0 ∧ anSU3 yQ yu yd = 0 ∧ anGrav 3 yQ yu yd (-1 / 2) 1 = 0 ∧
        anCubic 3 yQ yu yd (-1 / 2) 1 = 0) ↔
      yQ = 1 / 6 ∧ ((yu = -2 / 3 ∧ yd = 1 / 3) ∨ (yu = 1 / 3 ∧ yd = -2 / 3)) := by
  rw [show (3 : ℕ) = (3 : ℕ) from rfl, anomaly_free_iff 3 (by norm_num)]
  norm_num

/-- The up-quark charge `Q = T₃ + Y_Q = 1/2 + 1/(2Nc)`; `2/3` at `Nc = 3`. -/
theorem up_charge_three : (1 / 2 : ℝ) + 1 / (2 * 3) = 2 / 3 := by norm_num

/-- **Witten's global anomaly**: an even number of doublets per generation (`Nc + 1`)
iff `Nc` is odd. -/
theorem witten_iff_odd (Nc : ℕ) : Even (Nc + 1) ↔ Odd Nc := by
  rw [Nat.even_add_one, Nat.not_even_iff_odd]

end DTYM.Electroweak
