import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Basic
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.BoxArgPathPow
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.NzReadings
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.RemArg
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.ShiftEuler
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Readings
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchDynamics
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.ComplexifyPath
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.CoordDerivReal
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.FderivDirection
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.OnBranch
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.TransverseNe
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.MixedField
/-!
# The additive equation along actual paths of a root branch

From `(λ + D_r) H + R = b`, `H = H₀ h^λ + R log h` and `D_r R = -λ R` the
transverse coefficient splits as `b h = (λ H₀ h^λ + R)(h + D_r h)`. Along an
actual path the action `w = B |H₀| (τ h)^λ` has
`w' = w λ ℓ' (h + D_r h) / h ≠ 0`, and the linear state has
`v' = ℓ' (D_r ψ + B τ^λ b ψ) = w' (σ (1 + γ / w) v + ĝ / w)`.
Source: 10-terminal.tex:283–306.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.AdditivePrimitives Set Metric Filter
open scoped Topology

namespace NonzeroLinearization

/-- The transverse coefficient splits as `b h = (λ H₀ h^λ + R)(h + D_r h)`.
Source: 10-terminal.tex:288–295. -/
theorem transverse_split {k r : ℕ} {g : ComplexSpace (k + r + 1) → ℂ} {rt : Fin r → ℚ} {lam : ℚ}
    {ω₀ : ComplexSpace k} {root lin : ComplexSpace (k + r + 1) → ℂ} {ρ₁ ρ₃ M C : ℝ}
    (Z : NonzeroLinearization g rt lam ω₀ root lin ρ₁ ρ₃ M C) (hρ₁ : 0 < ρ₁)
    {w : ComplexSpace (k + r + 1)} (hw : w ∈ baseBoxC ω₀ ρ₁) :
    stateDeriv g (setStateC w (root w)) * Z.shift w =
      ((lam : ℂ) * Z.pot (zeroProfC w) * Z.shift w ^ ((lam : ℚ) : ℂ) + Z.rest w) *
        (Z.shift w + rateEuler rt Z.shift w) := by
  have hDpot := rateEuler_shift_eq rt lam (baseBoxC_isOpen ω₀ ρ₁) Z.pot_analytic Z.rest_analytic
    Z.shift_analytic (fun w hw => zeroProfC_mem hρ₁ hw) Z.shift_eq Z.shift_near hw
  have hh : Z.shift w ≠ 0 := by
    intro h0
    have := Z.shift_near w hw
    rw [h0, zero_sub, norm_neg, norm_one] at this
    norm_num at this
  have hpow : Z.shift w ^ (((lam : ℚ) : ℂ) - 1) = Z.shift w ^ ((lam : ℚ) : ℂ) / Z.shift w := by
    rw [Complex.cpow_sub _ _ hh, Complex.cpow_one]
  rw [← Z.pot_eq w hw, hDpot, Z.rest_euler w hw, Z.shift_eq w hw, hpow]
  field_simp
  ring

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ ρ₃ M₁ C₁ M₂ C₂ : ℝ}
variable {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}
variable {L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁}
variable (Z : NonzeroLinearization N.factor.field.value N.profiles.clockPower N.clockPower
  (complexify ω₀) L.root L.lin ρ₁ ρ₃ M₂ C₂)

/-- The imaginary part of a rate Euler derivative of a function real on real
points vanishes at real points of an open set. -/
theorem rateEuler_im_eq_zero {F : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1) → ℂ}
    {U : Set (ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))}
    (hF : AnalyticOnNhd ℂ F U) {w : Space (N.factor.ordinaryCount + N.profiles.count + 1)}
    (hU : U ∈ 𝓝 (complexify w))
    (hreal : ∀ y : Space (N.factor.ordinaryCount + N.profiles.count + 1),
      complexify y ∈ U → (F (complexify y)).im = 0) :
    (rateEuler N.profiles.clockPower F (complexify w)).im = 0 := by
  unfold rateEuler
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hc := coordDeriv_im_eq_zero hF hU hreal
    (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j))
  have hXj : argProfC (complexify w) j = ((argProf w j : ℝ) : ℂ) := by
    rw [argProfC_complexify]; rfl
  rw [hXj]
  simp only [Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add]
  rw [hc, mul_zero]

/-- The additive equation along actual paths of the branch: the action
`w = B |H₀| (τ h)^λ` has nonzero derivative and
`v' = w' (σ (1 + γ / w) v + ĝ(ω, (Y, γ / w), v) / w)`.
Source: 10-terminal.tex:283–306. -/
theorem nz_dynamics (F : TerminalAnalyticFrame) (hsimple : SimpleRootHyp F N)
    (hεR : ε ≤ N.factor.radius)
    (hlam : N.clockPower ≠ 0)
    (hε : 4 * C₁ * ε < ρ₂) (hε₁ : 2 * ε < ρ₁) (hC₁ : 1 ≤ C₁) (hρ₁ : 0 < ρ₁)
    (hε₃ : C₂ * ε < ρ₃) (hC₂ : 1 ≤ C₂)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (start finish : ℝ)
    (hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s)
    (hsupp : ∀ s ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ L.brSupp) :
    ∀ s ∈ Icc start finish,
    let p := A.parameter V
    let y := fun u => chartAlong P V curve u
    let wa := fun u => boxArg N p (y u)
    let act := fun u => N.amplitude p * |Z.rBase (wa u)| *
      ((y u).1 * Z.rShift (wa u)) ^ (N.clockPower : ℝ)
    let σ := Z.rBase (wa s) / |Z.rBase (wa s)|
    let γ := σ * N.amplitude p * (y s).1 ^ (N.clockPower : ℝ) * Z.rRest (wa s) / N.clockPower
    let v := fun u => L.rLin (wa u)
    let Y := fun j => N.profiles.coefficient j p *
      ((y s).1 * Z.rShift (wa s)) ^ (N.profiles.clockPower j : ℝ)
    ∃ a' : ℝ, HasDerivAt act a' s ∧ a' ≠ 0 ∧
      HasDerivAt v (a' * (σ * (1 + γ / act s) * v s +
        Z.remA.realValue (mkArg (N.factor.ordinary p) (Fin.snoc Y (γ / act s)) (v s)) /
          act s)) s := by
  intro s hs p y wa act σ γ v Y
  set x := Fin.append p (planeCoordinates (curve s)) with hxdef
  have hxs := hsupp s hs
  have hreg : x ∈ P.region := hxs.1
  have htube : boxArg N p (chartAlong P V curve s) ∈ L.tube (3 * ρ₁ / 4) := by
    have := hxs.2
    rw [append_castAdd_param] at this
    exact this
  set τ := (chartAlong P V curve s).1 with hτdef
  set z := (chartAlong P V curve s).2 with hzdef
  set w := boxArg N p (chartAlong P V curve s) with hwdef
  set W := complexify w with hWdef
  set X := N.profiles.value p τ 1 with hXdef
  obtain ⟨hωt, hXt, hzt⟩ := htube
  have hprofRad : ZeroLinearization.profRad ρ₁ ρ₂ C₁ ≤ ρ₁ / 2 := min_le_left _ _
  have hω' : ‖argOrd w - ω₀‖ < ρ₁ := by linarith
  have hX' : ‖argProf w‖ < ρ₁ := hXt.trans_le (hprofRad.trans (by linarith))
  have hW : W ∈ baseBoxC (complexify ω₀) ρ₁ := ZeroLinearization.complexify_mem_baseBoxC hω' hX'
  have hWn : baseBoxC (r := N.profiles.count) (complexify ω₀) ρ₁ ∈ 𝓝 W :=
    (baseBoxC_isOpen _ _).mem_nhds hW
  have hrootR : L.root W = (L.rRoot w : ℂ) := eq_ofReal_re_of_im (L.root_real w hW)
  have hbbarR : L.bbar W = (L.rBbar w : ℂ) := eq_ofReal_re_of_im (L.bbar_real w hW)
  have hlast : w (Fin.last _) = z := boxArg_last p _
  have hWlast : W (Fin.last _) = (z : ℂ) := by rw [hWdef]; simp [complexify, hlast]
  have hrn := L.root_near W hW
  rw [hrootR] at hrn
  have hrn' : |L.rRoot w - ζ₀| < ρ₂ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hrn; exact hrn
  have hz3 : |(P.coordinate x).2 - ζ₀| < 3 * ρ₂ := by
    have e : (P.coordinate x).2 = z := rfl
    rw [e]
    rw [hlast] at hzt
    have := abs_sub_lt_iff.mp hzt
    have := abs_sub_lt_iff.mp hrn'
    rw [abs_sub_lt_iff]; constructor <;> linarith
  have hωx : ‖N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) - ω₀‖ < ρ₁ := by
    rw [append_castAdd_param, ← boxArg_ord p (chartAlong P V curve s)]; exact hω'
  have hon := L.realized_on_branch F hsimple hεR hε hε₁ hC₁ hreg hωx hz3
  rw [append_castAdd_param] at hon
  have hon' : |z - L.rRoot w| < ε := hon
  have hεpos : 0 < ε := lt_of_le_of_lt (abs_nonneg _) hon'
  have hC₂pos : 0 < C₂ := by linarith
  have hρ₂ : 0 < ρ₂ := by nlinarith
  have hερ₃ : ε < ρ₃ / C₂ := by rw [lt_div_iff₀ hC₂pos]; linarith
  have hdist : ‖W (Fin.last _) - L.root W‖ = |z - L.rRoot w| := by
    rw [hWlast, hrootR, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hd2 : ‖W (Fin.last _) - L.root W‖ < ρ₂ := by rw [hdist]; nlinarith
  have hd3 : ‖W (Fin.last _) - L.root W‖ < ρ₃ / C₂ := by rw [hdist]; linarith
  have hXw : argProf w = X := by
    funext j; simp [argProf, w, boxArg, ScalarFactor.arguments, X]; rfl
  have hXC : argProfC W = complexify X := by rw [hWdef, argProfC_complexify, hXw]
  have hXsmall : ‖argProfC W‖ < ρ₃ / C₂ := by
    rw [hXC, Hilbert16.TerminalAnnuli.norm_complexify, ← hXw]
    have := realized_prof_norm (N := N) hreg hεpos
    rw [append_castAdd_param] at this
    exact this.trans hερ₃
  have hlinR : L.lin W = (L.rLin w : ℂ) := eq_ofReal_re_of_im (L.lin_real w hW hd2)
  -- the chart dynamics
  obtain ⟨hτd, hcv, -⟩ := box_chart_dynamics N V hV curve s (hγ s hs) hreg
  have hτpos : 0 < τ := P.positive_clock x hreg
  set ℓ := P.clockVelocity x / τ with hℓdef
  have hℓne : ℓ ≠ 0 := div_ne_zero hcv hτpos.ne'
  have hcvℓ : P.clockVelocity x = ℓ * τ := by rw [hℓdef]; field_simp
  have hbox := boxArg_hasDerivAt_pow N V hV curve s (hγ s hs) hreg
  set f := N.factor.value p X z with hfdef
  -- complex derivatives
  have hdshift : DifferentiableAt ℂ Z.shift W := (Z.shift_analytic _ hW).differentiableAt
  have hdlin : DifferentiableAt ℂ L.lin W := (L.lin_analytic _ ⟨hW, hd2⟩).differentiableAt
  have hSh := hasDerivAt_comp_complexify hdshift hbox
  have hLin := hasDerivAt_comp_complexify hdlin hbox
  rw [fderiv_mkArg_dir _ hdshift X hXC] at hSh
  rw [fderiv_mkArg_dir _ hdlin X hXC] at hLin
  rw [stateDeriv_eq_zero_of_read Z.shift_read, mul_zero, add_zero] at hSh
  set b := stateDeriv N.factor.field.value (setStateC W (L.root W)) with hbdef
  have hbne : b ≠ 0 := L.stateDeriv_root_ne hW
  have hbim : b.im = 0 := by
    have h1 := L.pot_euler W hW
    have : b = rateEuler N.profiles.clockPower L.pot W + L.bbar W := by rw [h1]; ring
    rw [this, Complex.add_im, rateEuler_im_eq_zero L.pot_analytic hWn (fun y hy => L.pot_real y hy),
      hbbarR, Complex.ofReal_im, add_zero]
  have hbR : b = (b.re : ℂ) := eq_ofReal_re_of_im hbim
  have hbre : b.re ≠ 0 := fun h0 => hbne (by rw [hbR, h0, Complex.ofReal_zero])
  set Dh := (rateEuler N.profiles.clockPower Z.shift W).re with hDhdef
  have hDhR : rateEuler N.profiles.clockPower Z.shift W = (Dh : ℂ) :=
    eq_ofReal_re_of_im (rateEuler_im_eq_zero Z.shift_analytic hWn (fun y hy => Z.shift_real y hy))
  -- real readings at the point
  set h := Z.rShift w with hhdef
  set H0 := Z.rBase w with hH0def
  set R := Z.rRest w with hRdef
  have hshR : Z.shift W = (h : ℂ) := eq_ofReal_re_of_im (Z.shift_real w hW)
  have hRR : Z.rest W = (R : ℂ) := eq_ofReal_re_of_im (Z.rest_real w hW)
  have hzp : zeroProfC W = complexify (mkArg (argOrd w) 0 (w (Fin.last _))) := by
    rw [complexify_mkArg, zeroProfC, hWdef, argOrdC_complexify]
    congr 1
  have hbaseR : Z.pot (zeroProfC W) = (H0 : ℂ) := by
    refine eq_ofReal_re_of_im ?_
    have hm := zeroProfC_mem hρ₁ hW
    rw [hzp] at hm ⊢
    exact Z.pot_real _ hm
  have hh1 : |h - 1| ≤ 1 / 2 := by
    have := Z.shift_near W hW
    rw [hshR, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at this
    exact this
  have hhpos : 0 < h := by linarith [(abs_le.mp hh1).1]
  have hH0 : H0 ≠ 0 := fun h0 => Z.base_ne W hW (by rw [hbaseR, h0, Complex.ofReal_zero])
  have hcp : (h : ℂ) ^ (((N.clockPower : ℚ)) : ℂ) = ((h ^ (N.clockPower : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hhpos.le, Complex.ofReal_ratCast]
  -- the transverse split, real form
  have hsplit := Z.transverse_split hρ₁ hW
  rw [← hbdef, hshR, hDhR, hbaseR, hRR, hcp, hbR] at hsplit
  have hsplitR : b.re * h = ((N.clockPower : ℝ) * H0 * h ^ (N.clockPower : ℝ) + R) * (h + Dh) := by
    exact_mod_cast hsplit
  -- the shift along the path
  have hSh' : HasDerivAt (fun t => Z.shift (complexify (wa t))) ((ℓ : ℂ) * (Dh : ℂ)) s := by
    rw [← hDhR]; exact hSh
  have hhd : HasDerivAt (fun t => Z.rShift (wa t)) (ℓ * Dh) s := by
    have := hasDerivAt_re_of hSh'
    refine this.congr_deriv ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  -- the base value is constant along the path
  have hread := (nz_readings Z hC₁ hρ₁).2.2.2.2.2.1
  have hbase_const : ∀ u, Z.rBase (wa u) = H0 := fun u =>
    hread _ _ (by
      show argOrd (boxArg N p (y u)) = argOrd (boxArg N p (chartAlong P V curve s))
      rw [boxArg_ord, boxArg_ord])
  -- the action
  have hτd' : HasDerivAt (fun t => (y t).1) (ℓ * τ) s := by rw [← hcvℓ]; exact hτd
  have hu : HasDerivAt (fun t => (y t).1 * Z.rShift (wa t)) (ℓ * τ * h + τ * (ℓ * Dh)) s :=
    hτd'.mul hhd
  have hupos : 0 < τ * h := mul_pos hτpos hhpos
  have hpowd := hu.rpow_const (p := (N.clockPower : ℝ)) (Or.inl hupos.ne')
  have hB : 0 < N.amplitude p := by
    have := N.amplitude_positive x hreg
    rwa [append_castAdd_param] at this
  set lamR : ℝ := (N.clockPower : ℝ) with hlamR
  have hlamne : lamR ≠ 0 := by rw [hlamR]; exact_mod_cast hlam
  set a' := N.amplitude p * |H0| * ((ℓ * τ * h + τ * (ℓ * Dh)) * lamR * (τ * h) ^ (lamR - 1))
    with ha'
  have hact : HasDerivAt act a' s := by
    have e : act = fun t => N.amplitude p * |H0| * ((y t).1 * Z.rShift (wa t)) ^ lamR := by
      funext t; simp only [act, hbase_const, hlamR]
    rw [e]; exact hpowd.const_mul _
  have hsum : h + Dh ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsplitR; exact mul_ne_zero hbre hhpos.ne' hsplitR
  set den := lamR * H0 * h ^ lamR + R with hden
  have hdenne : den ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hsplitR; exact mul_ne_zero hbre hhpos.ne' hsplitR
  have hpowpos : 0 < (τ * h) ^ (lamR - 1) := Real.rpow_pos_of_pos hupos _
  have hH0abs : 0 < |H0| := abs_pos.mpr hH0
  have ha'ne : a' ≠ 0 := by
    have e : ℓ * τ * h + τ * (ℓ * Dh) = ℓ * τ * (h + Dh) := by ring
    rw [ha', e]
    exact mul_ne_zero (mul_ne_zero hB.ne' hH0abs.ne') (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hℓne hτpos.ne') hsum) hlamne) hpowpos.ne')
  refine ⟨a', hact, ha'ne, ?_⟩
  -- the linear state
  have hgR : N.factor.field.value W = (f : ℂ) := by
    have hroom := N.room x hreg
    rw [append_castAdd_param] at hroom
    have hdomg : (fun j => (w j : ℂ)) ∈ N.factor.field.domain :=
      N.factor.larger_room (ball_subset_ball (by linarith [N.factor.radius_positive]) hroom)
    exact eq_ofReal_re_of_im (N.factor.field.real_values w hdomg)
  have hlin_eq := L.lin_eq W hW hd2
  rw [← hbdef] at hlin_eq
  have e1 : stateDeriv L.lin W * (f : ℂ) = (b.re : ℂ) * (L.rLin w : ℂ) := by
    rw [← hgR, ← hbR, ← hlinR]; exact hlin_eq
  have hrem_eq := Z.remA_eq W hW hd3 hXsmall
  rw [← hbdef, hbaseR, hshR, hcp, hRR, hbR] at hrem_eq
  set G := Z.remA.value (mkArgC (argOrdC W)
    (Fin.snoc (shiftProf N.profiles.clockPower Z.shift W)
      (ratioC N.clockPower Z.pot Z.rest Z.shift W)) (L.lin W)) with hG
  have hDψ : rateEuler N.profiles.clockPower L.lin W = G * ((lamR : ℂ) * (b.re : ℂ)) / (den : ℂ) := by
    have hdenC : (den : ℂ) ≠ 0 := by exact_mod_cast hdenne
    rw [eq_div_iff hdenC]
    have e2 : ((N.clockPower : ℚ) : ℂ) = (lamR : ℂ) := by rw [hlamR, Complex.ofReal_ratCast]
    rw [e2] at hrem_eq
    rw [hrem_eq, hden]; push_cast; ring
  have hγact : γ / act s = R / (lamR * H0 * h ^ lamR) := by
    show (H0 / |H0| * N.amplitude p * τ ^ lamR * R / lamR) /
      (N.amplitude p * |H0| * (τ * h) ^ lamR) = R / (lamR * H0 * h ^ lamR)
    rw [Real.mul_rpow hτpos.le hhpos.le]
    have hτp : 0 < τ ^ lamR := Real.rpow_pos_of_pos hτpos _
    have hhp : 0 < h ^ lamR := Real.rpow_pos_of_pos hhpos _
    rcases lt_or_gt_of_ne hH0 with hneg | hpos
    · rw [abs_of_neg hneg]; field_simp
    · rw [abs_of_pos hpos]; field_simp
  have harg : complexify (mkArg (N.factor.ordinary p) (Fin.snoc Y (γ / act s)) (v s)) =
      mkArgC (argOrdC W) (Fin.snoc (shiftProf N.profiles.clockPower Z.shift W)
        (ratioC N.clockPower Z.pot Z.rest Z.shift W)) (L.lin W) := by
    have hpx : (fun i => x (Fin.castAdd 2 i)) = p := append_castAdd_param p (curve s)
    have := Z.nz_remA_arg hε₁ hC₁ hxs (v s)
    simp only [append_castAdd_param] at this
    rw [hγact, hlinR]
    exact this
  have hLin' : HasDerivAt (fun t => L.lin (complexify (wa t)))
      ((ℓ : ℂ) * rateEuler N.profiles.clockPower L.lin W +
        ((N.amplitude p * τ ^ lamR * f * ℓ : ℝ) : ℂ) * stateDeriv L.lin W) s := hLin
  have hvd := hasDerivAt_re_of hLin'
  refine hvd.congr_deriv ?_
  show _ = a' * (σ * (1 + γ / act s) * v s +
    (Z.remA.value (complexify (mkArg (N.factor.ordinary p) (Fin.snoc Y (γ / act s)) (v s)))).re /
      act s)
  rw [harg, ← hG, hDψ]
  have hsd : ((N.amplitude p * τ ^ lamR * f * ℓ : ℝ) : ℂ) * stateDeriv L.lin W =
      ((N.amplitude p * τ ^ lamR * ℓ * b.re * L.rLin w : ℝ) : ℂ) := by
    push_cast
    linear_combination ((N.amplitude p : ℂ) * ((τ ^ lamR : ℝ) : ℂ) * (ℓ : ℂ)) * e1
  rw [hsd]
  have hL : (ℓ : ℂ) * (G * ((lamR : ℂ) * (b.re : ℂ)) / (den : ℂ)) +
      ((N.amplitude p * τ ^ lamR * ℓ * b.re * L.rLin w : ℝ) : ℂ) =
      ((ℓ * lamR * b.re / den : ℝ) : ℂ) * G +
        ((N.amplitude p * τ ^ lamR * ℓ * b.re * L.rLin w : ℝ) : ℂ) := by
    push_cast; ring
  rw [hL, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, hγact]
  have hbre' : b.re = den * (h + Dh) / h := by
    field_simp; linarith [hsplitR]
  show ℓ * lamR * b.re / den * G.re + N.amplitude p * τ ^ lamR * ℓ * b.re * L.rLin w =
    a' * (H0 / |H0| * (1 + R / (lamR * H0 * h ^ lamR)) * L.rLin w +
      G.re / (N.amplitude p * |H0| * (τ * h) ^ lamR))
  rw [hbre', ha', Real.rpow_sub_one hupos.ne', Real.mul_rpow hτpos.le hhpos.le, hden]
  have hτp : 0 < τ ^ lamR := Real.rpow_pos_of_pos hτpos _
  have hhp : 0 < h ^ lamR := Real.rpow_pos_of_pos hhpos _
  have hden' : lamR * H0 * h ^ lamR + R ≠ 0 := hdenne
  rcases lt_or_gt_of_ne hH0 with hneg | hpos
  · rw [abs_of_neg hneg]; field_simp; ring
  · rw [abs_of_pos hpos]; field_simp; ring

end NonzeroLinearization

end Hilbert16.BoxKernels
