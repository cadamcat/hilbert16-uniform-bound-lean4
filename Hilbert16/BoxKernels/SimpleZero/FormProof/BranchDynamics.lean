import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.BoxArgPath
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.ComplexifyPath
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.CoordDerivReal
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.FderivDirection
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.OnBranch
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.TransverseNe
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
import Hilbert16.BoxKernels.ZeroNozero.LogPath
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.MixedField
/-!
# The linearized equation along actual paths of a root branch

Along an actual path the factor argument moves in the clock direction
`(0, (r_j X_j)_j, B f) ℓ'` with `ℓ' = (log τ)'`. The chain rule then gives
`H' = ℓ' D_r H = ℓ' (b - b̄)`, `b̄' = ℓ' D_r b̄ = 0`, so the clock
`θ = log τ + H/b̄` has `θ' = ℓ' b/b̄ ≠ 0`, and the linear state has
`v' = ℓ' (D_r ψ + B f ψ_z) = ℓ' (g̃ b/b̄ + B b ψ) = θ' (B b̄ v + g̃)`.
Source: 10-terminal.tex:220–245.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.AdditivePrimitives Set Metric Filter
open scoped Topology

section Blocks

variable {k r : ℕ}

theorem argOrdC_setStateC_BranchDynamics (w : ComplexSpace (k + r + 1)) (ζ : ℂ) :
    argOrdC (setStateC w ζ) = argOrdC w := by
  funext i
  simp only [argOrdC, setStateC]
  rw [Function.update_of_ne]
  exact (Fin.castSucc_lt_last _).ne

theorem argProfC_setStateC_BranchDynamics (w : ComplexSpace (k + r + 1)) (ζ : ℂ) :
    argProfC (setStateC w ζ) = argProfC w := by
  funext i
  simp only [argProfC, setStateC]
  rw [Function.update_of_ne]
  exact (Fin.castSucc_lt_last _).ne

/-- A function of the ordinary and profile blocks has zero state derivative. -/
theorem stateDeriv_eq_zero_of_read {F : ComplexSpace (k + r + 1) → ℂ}
    (hF : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → F w = F w')
    (w : ComplexSpace (k + r + 1)) : stateDeriv F w = 0 := by
  unfold stateDeriv
  have : (fun ζ => F (setStateC w ζ)) = fun _ => F w :=
    funext fun ζ => hF _ _ (argOrdC_setStateC_BranchDynamics w ζ) (argProfC_setStateC_BranchDynamics w ζ)
  rw [this, deriv_const]

theorem baseBoxC_isOpen (ω₀ : ComplexSpace k) (ρ : ℝ) : IsOpen (baseBoxC (r := r) ω₀ ρ) := by
  have h1 : Continuous fun w : ComplexSpace (k + r + 1) => argOrdC w :=
    continuous_pi fun _ => continuous_apply _
  have h2 : Continuous fun w : ComplexSpace (k + r + 1) => argProfC w :=
    continuous_pi fun _ => continuous_apply _
  exact (isOpen_lt (continuous_norm.comp (h1.sub continuous_const)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp h2) continuous_const)

theorem complexify_mkArg (ω : Space k) (X : Space r) (z : ℝ) :
    complexify (mkArg ω X z) = mkArgC (complexify ω) (complexify X) (z : ℂ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [mkArg, mkArgC, complexify]
  · simp [mkArg, mkArgC, complexify]

end Blocks

theorem hasDerivAt_re_of {f : ℝ → ℂ} {c : ℂ} {s : ℝ} (h : HasDerivAt f c s) :
    HasDerivAt (fun t => (f t).re) c.re s := by
  exact (Complex.reCLM.hasFDerivAt (x := f s)).comp_hasDerivAt s h

theorem eq_ofReal_re_of_im {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simp [h])

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ M₁ C₁ : ℝ} {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

namespace ZeroLinearization

variable (L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁)

/-- The linearized equation along actual paths of the branch: with
`θ = log τ + H/b̄`, `θ' = (b/b̄)(log τ)' ≠ 0` and
`v' = θ' (B b̄ v + g̃(ω, Y, v))`, `Y_j = b_j e^{r_j θ}`, from `ψ_z f = b ψ`,
`D_r H = b - b̄`, `D_r b̄ = 0` and `g̃ b = b̄ D_r ψ`. Source: 10-terminal.tex:220–245. -/
theorem brDynamics (F : TerminalAnalyticFrame) (hsimple : SimpleRootHyp F N) (hlam : N.clockPower = 0)
    (hεR : ε ≤ N.factor.radius)
    (hε : 4 * C₁ * ε < ρ₂) (hε₁ : 2 * ε < ρ₁) (hC₁ : 1 ≤ C₁) (hρ₁ : 0 < ρ₁)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (start finish : ℝ)
    (hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s)
    (hsupp : ∀ s ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ L.brSupp) :
    ∀ s ∈ Icc start finish,
    let p := A.parameter V
    let θ := fun t => Real.log (chartAlong P V curve t).1 +
      L.rPot (boxArg N p (chartAlong P V curve t)) / L.rBbar (boxArg N p (chartAlong P V curve t))
    let v := fun t => L.rLin (boxArg N p (chartAlong P V curve t))
    ∃ θ' : ℝ, HasDerivAt θ θ' s ∧ θ' ≠ 0 ∧
      HasDerivAt v (θ' * (N.amplitude p * L.rBbar (boxArg N p (chartAlong P V curve s)) * v s +
        L.rem.realValue (mkArg (N.factor.ordinary p)
          (fun j => N.profiles.coefficient j p * Real.exp ((N.profiles.clockPower j : ℝ) * θ s))
          (v s)))) s := by
  intro s hs p θ v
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
  have hprofRad : profRad ρ₁ ρ₂ C₁ ≤ ρ₁ / 2 := min_le_left _ _
  have hω' : ‖argOrd w - ω₀‖ < ρ₁ := by linarith
  have hX' : ‖argProf w‖ < ρ₁ := hXt.trans_le (hprofRad.trans (by linarith))
  have hW : W ∈ baseBoxC (complexify ω₀) ρ₁ := complexify_mem_baseBoxC hω' hX'
  have hWn : baseBoxC (r := N.profiles.count) (complexify ω₀) ρ₁ ∈ 𝓝 W :=
    (baseBoxC_isOpen _ _).mem_nhds hW
  -- reality of the readings at `W`
  have hrootR : L.root W = (L.rRoot w : ℂ) := eq_ofReal_re_of_im (L.root_real w hW)
  have hbbarR : L.bbar W = (L.rBbar w : ℂ) := eq_ofReal_re_of_im (L.bbar_real w hW)
  have hpotR : L.pot W = (L.rPot w : ℂ) := eq_ofReal_re_of_im (L.pot_real w hW)
  have hlast : w (Fin.last _) = z := boxArg_last p _
  have hWlast : W (Fin.last _) = (z : ℂ) := by rw [hWdef]; simp [complexify, hlast]
  -- the realized state follows the selected root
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
  have hC₁pos : 0 < C₁ := by linarith
  have hερ : ε < ρ₂ / C₁ := by
    rw [lt_div_iff₀ hC₁pos]; nlinarith
  have hρ₂C : ρ₂ / C₁ ≤ ρ₂ := by
    have hρ₂ : 0 < ρ₂ := by nlinarith
    exact div_le_self hρ₂.le hC₁
  have hdist : ‖W (Fin.last _) - L.root W‖ = |z - L.rRoot w| := by
    rw [hWlast, hrootR, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdC : ‖W (Fin.last _) - L.root W‖ < ρ₂ / C₁ := by rw [hdist]; linarith
  have hd2 : ‖W (Fin.last _) - L.root W‖ < ρ₂ := hdC.trans_le hρ₂C
  have hXw : argProf w = X := by
    funext j; simp [argProf, w, boxArg, ScalarFactor.arguments, X]; rfl
  have hXC : argProfC W = complexify X := by rw [hWdef, argProfC_complexify, hXw]
  have hXsmall : ‖argProfC W‖ < ρ₂ / C₁ := by
    rw [hXC, Hilbert16.TerminalAnnuli.norm_complexify, ← hXw]
    have := realized_prof_norm (N := N) hreg hεpos
    rw [append_castAdd_param] at this
    exact this.trans hερ
  have hlinR : L.lin W = (L.rLin w : ℂ) := eq_ofReal_re_of_im (L.lin_real w hW hd2)
  -- the chart dynamics
  obtain ⟨hℓ, hℓne, -⟩ := box_log_dynamics N hlam V hV curve s (hγ s hs) hreg
  set ℓ := P.clockVelocity x / τ with hℓdef
  have hbox := boxArg_hasDerivAt N hlam V hV curve s (hγ s hs) hreg
  set f := N.factor.value p X z with hfdef
  -- complex derivatives
  have hdpot : DifferentiableAt ℂ L.pot W := (L.pot_analytic _ hW).differentiableAt
  have hdbbar : DifferentiableAt ℂ L.bbar W := (L.bbar_analytic _ hW).differentiableAt
  have hdlin : DifferentiableAt ℂ L.lin W := (L.lin_analytic _ ⟨hW, hd2⟩).differentiableAt
  have hPot := hasDerivAt_comp_complexify hdpot hbox
  have hBbar := hasDerivAt_comp_complexify hdbbar hbox
  have hLin := hasDerivAt_comp_complexify hdlin hbox
  rw [fderiv_mkArg_dir _ hdpot X hXC] at hPot
  rw [fderiv_mkArg_dir _ hdbbar X hXC] at hBbar
  rw [fderiv_mkArg_dir _ hdlin X hXC] at hLin
  rw [stateDeriv_eq_zero_of_read L.pot_read, L.pot_euler W hW] at hPot
  rw [stateDeriv_eq_zero_of_read L.bbar_read, L.bbar_euler W hW] at hBbar
  set b := stateDeriv N.factor.field.value (setStateC W (L.root W)) with hbdef
  -- the transverse coefficient is real and nonzero
  have hbne : b ≠ 0 := L.stateDeriv_root_ne hW
  have hpotEulerIm : (rateEuler N.profiles.clockPower L.pot W).im = 0 := by
    unfold rateEuler
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hc := coordDeriv_im_eq_zero L.pot_analytic hWn (fun y hy => L.pot_real y hy)
      (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j))
    have hXj : argProfC W j = (X j : ℂ) := by rw [hXC]; rfl
    rw [hXj]
    simp only [Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add]
    rw [hc, mul_zero]
  have hbim : b.im = 0 := by
    have h1 := L.pot_euler W hW
    have : b = rateEuler N.profiles.clockPower L.pot W + L.bbar W := by rw [h1]; ring
    rw [this, Complex.add_im, hpotEulerIm, hbbarR, Complex.ofReal_im, add_zero]
  have hbR : b = (b.re : ℂ) := eq_ofReal_re_of_im hbim
  have hbre : b.re ≠ 0 := fun h0 => hbne (by rw [hbR, h0, Complex.ofReal_zero])
  have hbbne : L.rBbar w ≠ 0 := by
    intro h0
    exact L.bbar_ne W hW (by rw [hbbarR, h0, Complex.ofReal_zero])
  -- real derivatives
  have hPotR := hasDerivAt_re_of hPot
  have hBbarR := hasDerivAt_re_of hBbar
  have hLin' : HasDerivAt (fun t => L.lin (complexify (boxArg N p (chartAlong P V curve t))))
      ((ℓ : ℂ) * rateEuler N.profiles.clockPower L.lin W +
        ((N.amplitude p * f * ℓ : ℝ) : ℂ) * stateDeriv L.lin W) s := hLin
  have hLinR := hasDerivAt_re_of hLin'
  have hθ := hℓ.add (hPotR.div hBbarR hbbne)
  have hθ' : HasDerivAt θ (ℓ * b.re / L.rBbar w) s := by
    refine hθ.congr_deriv ?_
    rw [hbbarR]
    simp only [mul_zero, add_zero, Complex.zero_re, sub_zero, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, Complex.sub_re, Complex.sub_im]
    field_simp
    ring
  refine ⟨_, hθ', div_ne_zero (mul_ne_zero hℓne hbre) hbbne, ?_⟩
  -- the factor value is real at `W`
  have hroom := N.room x hreg
  rw [append_castAdd_param] at hroom
  have hdomg : (fun j => (w j : ℂ)) ∈ N.factor.field.domain :=
    N.factor.larger_room (ball_subset_ball (by linarith [N.factor.radius_positive]) hroom)
  have hgR : N.factor.field.value W = (f : ℂ) :=
    eq_ofReal_re_of_im (N.factor.field.real_values w hdomg)
  have hlin_eq := L.lin_eq W hW hd2
  have hrem_eq := L.rem_eq W hW hdC hXsmall
  rw [← hbdef] at hlin_eq hrem_eq
  -- the remainder argument is the realized one
  have hτpos : 0 < τ := P.positive_clock x hreg
  have hprofC : profChange N.profiles.clockPower L.pot L.bbar W =
      complexify (fun j => N.profiles.coefficient j p *
        Real.exp ((N.profiles.clockPower j : ℝ) * θ s)) := by
    funext j
    have hXj : argProfC W j = (X j : ℂ) := by rw [hXC]; rfl
    simp only [profChange, hXj, hpotR, hbbarR, complexify]
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul]
    congr 1
    show N.profiles.value p τ 1 j * Real.exp (_) = _
    simp only [ScalarProfiles.value, Real.rpow_eq_pow, Real.one_rpow, mul_one]
    rw [Real.rpow_def_of_pos hτpos, mul_assoc, ← Real.exp_add]
    congr 2
    show _ = (N.profiles.clockPower j : ℝ) * (Real.log τ + L.rPot w / L.rBbar w)
    ring
  have hmk : complexify (mkArg (N.factor.ordinary p) (fun j => N.profiles.coefficient j p *
        Real.exp ((N.profiles.clockPower j : ℝ) * θ s)) (v s)) =
      mkArgC (argOrdC W) (profChange N.profiles.clockPower L.pot L.bbar W) (L.lin W) := by
    rw [complexify_mkArg, hprofC, hlinR, hWdef, argOrdC_complexify, boxArg_ord]
  refine hLinR.congr_deriv ?_
  show _ = ℓ * b.re / L.rBbar w * (N.amplitude p * L.rBbar w * L.rLin w +
    (L.rem.value (complexify (mkArg (N.factor.ordinary p) (fun j => N.profiles.coefficient j p *
        Real.exp ((N.profiles.clockPower j : ℝ) * θ s)) (v s)))).re)
  rw [hmk]
  set g' := L.rem.value (mkArgC (argOrdC W) (profChange N.profiles.clockPower L.pot L.bbar W) (L.lin W))
  have hDr : rateEuler N.profiles.clockPower L.lin W = g' * b / L.bbar W := by
    refine eq_div_of_mul_eq (L.bbar_ne W hW) ?_
    rw [hrem_eq]; ring
  have hsd : (↑(N.amplitude p * f * ℓ) : ℂ) * stateDeriv L.lin W =
      (N.amplitude p : ℂ) * ℓ * (b * L.lin W) := by
    rw [← hlin_eq, hgR]; push_cast; ring
  rw [hDr, hsd, hbR, hbbarR, hlinR]
  simp only [Complex.add_re, Complex.mul_re, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_im, Complex.mul_im, Complex.normSq_ofReal]
  field_simp
  ring

end ZeroLinearization

end Hilbert16.BoxKernels
