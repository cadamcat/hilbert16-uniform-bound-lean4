import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.ComplexifyPath
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.CoordDerivReal
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.FderivDirection
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.PowerAnnuli.Pending.LogPowerDynamics
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalModels.RealFactorCharts
/-!
# Residual path: `action_deriv`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC mkArg mkArgC)
open Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
variable (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)

/- Proof sketch. As for `gamma_const`, every function of the pure profiles has derivative
`(τ'/T) D_p` along the path. Differentiate `shift_eq` (`H = H₀ h + R log h`, valid on the box,
`H₀` constant along the path) and use `pot_eq` (`H + D_p H + R = F⁰`) and `rest_euler`:
`(1 + D_p h / h)(H₀ h + R) = F⁰`. Then `w' = |A| H₀ (τ' h + T (τ'/T) D_p h) = w (τ'/T) F⁰ /
(H₀ h + R)`, i.e. `w' (1 + R/(H₀ h)) = |A| τ' F⁰`, with `R/(H₀ h)` the real part of
`ratioA` (`|ratioA| ≤ C ‖X‖ < 1/2` by `ratio_size` and `small`). `w' ≠ 0` since `τ' ≠ 0`
(`clock_nonzero`), `|F⁰ - 1| ≤ 1/2` (`diag_near`), `|A| > 0`. Real parts: all functions are
real on real points (`pot_real`, `rest_real`, `shift_real`), and `|h - 1| ≤ 1/2`. -/
/-- The action clock `w` has derivative `w'` with `w' (1 + γ/w) = |A| τ' F⁰`,
and `w' ≠ 0`. Source: 10-terminal.tex:476-485. -/
private theorem ratioA_norm_lt_half {V : PolynomialVectorField} {curve : ℝ → Plane}
    {start finish : ℝ} (h : ResidualPath Rd V curve start finish) {s : ℝ}
    (hs : s ∈ Icc start finish) :
    ‖ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)‖ < 1 / 2 := by
  have hbox := h.box s hs
  have hsmall := h.small s hs
  have hratio := Rd.ratio_size (argAt N V curve s) hbox
  by_cases hC : 0 < C
  · have hmin : min ρ₃ (1 / 2) / C ≤ (1 / 2) / C := by
      exact div_le_div_of_nonneg_right (min_le_right _ _) hC.le
    have hlt : ‖argProfC (argAt N V curve s)‖ < (1 / 2) / C := hsmall.trans_le hmin
    have hmul : C * ‖argProfC (argAt N V curve s)‖ < 1 / 2 := by
      calc
        C * ‖argProfC (argAt N V curve s)‖ < C * ((1 / 2) / C) := mul_lt_mul_of_pos_left hlt hC
        _ = 1 / 2 := mul_div_cancel₀ (1 / 2) hC.ne'
    exact hratio.trans_lt hmul
  · have hC0 : C ≤ 0 := not_lt.mp hC
    have h0 : C * ‖argProfC (argAt N V curve s)‖ ≤ 0 := by
      nlinarith [norm_nonneg (argProfC (argAt N V curve s))]
    have : ‖ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)‖ ≤ 0 := hratio.trans h0
    linarith

private theorem one_add_ratioA_re_pos {V : PolynomialVectorField} {curve : ℝ → Plane}
    {start finish : ℝ} (h : ResidualPath Rd V curve start finish) {s : ℝ}
    (hs : s ∈ Icc start finish) :
    0 < 1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re := by
  have hlt := ratioA_norm_lt_half Rd h hs
  have hre : |(ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re| ≤
      ‖ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)‖ :=
    Complex.abs_re_le_norm _
  have hlt' : |(ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re| < 1 / 2 :=
    hre.trans_lt hlt
  have := abs_lt.mp hlt'
  linarith

private theorem diagRe_pos {V : PolynomialVectorField} {curve : ℝ → Plane}
    {start finish : ℝ} (h : ResidualPath Rd V curve start finish) {s : ℝ}
    (hs : s ∈ Icc start finish) :
    0 < diagRe N V curve s := by
  have hbox := h.box s hs
  have hnear := Rd.diag_near (argAt N V curve s) hbox
  have hre : |(diagInput N.factor.field.value N.profiles.statePower (argAt N V curve s) - 1).re| ≤
      ‖diagInput N.factor.field.value N.profiles.statePower (argAt N V curve s) - 1‖ :=
    Complex.abs_re_le_norm _
  have h2 : |(diagInput N.factor.field.value N.profiles.statePower (argAt N V curve s)).re - 1| ≤ 1 / 2 := by
    simpa using hre.trans hnear
  have := abs_le.mp h2
  unfold diagRe
  linarith

private theorem amplitude_ne_zero {V : PolynomialVectorField} {curve : ℝ → Plane}
    {start finish : ℝ} (h : ResidualPath Rd V curve start finish) {s : ℝ}
    (hs : s ∈ Icc start finish) :
    N.amplitude (A.parameter V) ≠ 0 := by
  have hreg := h.region s hs
  have hamp := N.amplitude_nonzero (Fin.append (A.parameter V) (planeCoordinates (curve s))) hreg
  have hp : (fun j => (Fin.append (A.parameter V) (planeCoordinates (curve s))) (Fin.castAdd 2 j)) =
      A.parameter V := by
    funext j
    simp
  rwa [hp] at hamp

private theorem clock_velocity_ne_zero {V : PolynomialVectorField} {curve : ℝ → Plane}
    {start finish : ℝ} (h : ResidualPath Rd V curve start finish) {s : ℝ}
    (hs : s ∈ Icc start finish) :
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) ≠ 0 := by
  have hreg := h.region s hs
  exact P.clock_nonzero _ hreg

private theorem pureProfilePath_hasDerivAt {r : ℕ} (b : Fin r → ℚ)
    (χ α : Fin r → ℝ) {T : ℝ → ℝ} {s T' : ℝ}
    (hT : HasDerivAt T T' s) (hTs : 0 < T s) :
    HasDerivAt (fun t : ℝ => fun j : Fin r =>
      if b j = 0 then χ j * T t ^ α j else 0)
      (fun j => if b j = 0 then χ j * (α j * T s ^ (α j - 1) * T') else 0) s := by
  refine hasDerivAt_pi.mpr fun j => ?_
  by_cases hb : b j = 0
  · simp only [hb, if_pos]
    have hp := hT.rpow_const (p := α j) (Or.inl hTs.ne')
    have hmul := hp.const_mul (χ j)
    convert hmul using 1 <;> ring
  · simp only [hb, if_false]
    exact hasDerivAt_const s 0

private theorem mkArg_profilePath_hasDerivAt {k r : ℕ} {ω : Space k}
    {X : ℝ → Space r} {X' : Space r} {s : ℝ} (hX : HasDerivAt X X' s) :
    HasDerivAt (fun t : ℝ => mkArg ω (X t) 0) (mkArg 0 X' 0) s := by
  refine hasDerivAt_pi.mpr fun i => ?_
  refine Fin.addCases (fun m => ?_) (fun z => ?_) i
  · refine Fin.addCases (fun o => ?_) (fun j => ?_) m
    · simp only [mkArg, Fin.append_left, Fin.append_left]
      exact hasDerivAt_const s (ω o)
    · simpa only [mkArg, Fin.append_left, Fin.append_right, Fin.append_right] using
        (hasDerivAt_pi.mp hX j)
  · simp only [mkArg, Fin.append_right]
    exact hasDerivAt_const s 0

private theorem hasDerivAt_complexify {n : ℕ} {x : ℝ → Space n} {x' : Space n} {s : ℝ}
    (hx : HasDerivAt x x' s) :
    HasDerivAt (fun t => complexify (x t)) (complexify x') s := by
  have h := (Hilbert16.TerminalModels.complexifyLinear n).hasFDerivAt.comp_hasDerivAt s hx
  simpa only [Function.comp_def, Hilbert16.TerminalModels.complexifyLinear_apply] using h

private theorem baseBoxC_open {k r : ℕ} (ω₀ : ComplexSpace k) (ρ : ℝ) :
    IsOpen (baseBoxC (r := r) ω₀ ρ) := by
  have h1 : Continuous fun w : ComplexSpace (k + r + 1) => argOrdC w :=
    continuous_pi fun _ => continuous_apply _
  have h2 : Continuous fun w : ComplexSpace (k + r + 1) => argProfC w :=
    continuous_pi fun _ => continuous_apply _
  exact (isOpen_lt (continuous_norm.comp (h1.sub continuous_const)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp h2) continuous_const)

private theorem complex_eq_ofReal_re {z : ℂ} (hz : z.im = 0) :
    z = (z.re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using hz

private theorem complexify_mkArg_local {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) :
    complexify (mkArg ω X z) = mkArgC (complexify ω) (complexify X) (z : ℂ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [mkArg, mkArgC, complexify]
  · simp [mkArg, mkArgC, complexify]

private theorem fderiv_mkArg_rateEuler {k r : ℕ} (rt : Fin r → ℚ)
    {F : ComplexSpace (k + r + 1) → ℂ} {W : ComplexSpace (k + r + 1)}
    (hF : DifferentiableAt ℂ F W) (X : Space r)
    (hX : argProfC W = complexify X) (ℓ : ℝ) :
    fderiv ℂ F W (complexify (mkArg (0 : Space k)
      (fun j => (rt j : ℝ) * X j * ℓ) 0)) =
      (ℓ : ℂ) * Hilbert16.BoxKernels.rateEuler rt F W := by
  rw [Hilbert16.AdditivePrimitives.fderiv_apply_eq_sum,
    Fin.sum_univ_castSucc, Fin.sum_univ_add]
  have hOrd (i : Fin k) :
      complexify (mkArg (0 : Space k)
        (fun j => (rt j : ℝ) * X j * ℓ) 0) ((Fin.castAdd r i).castSucc) = 0 := by
    change ((Fin.append (Fin.append (0 : Space k)
      (fun j => (rt j : ℝ) * X j * ℓ)) (fun _ : Fin 1 => 0)
      ((Fin.castAdd r i).castSucc) : ℝ) : ℂ) = 0
    rw [show (Fin.castAdd r i).castSucc = Fin.castAdd 1 (Fin.castAdd r i) by rfl]
    simp [Fin.append_left, complexify]
  have hProf (j : Fin r) :
      complexify (mkArg (0 : Space k)
        (fun j => (rt j : ℝ) * X j * ℓ) 0) ((Fin.natAdd k j).castSucc) =
        (rt j : ℂ) * (complexify X j) * (ℓ : ℂ) := by
    change ((Fin.append (Fin.append (0 : Space k)
      (fun j => (rt j : ℝ) * X j * ℓ)) (fun _ : Fin 1 => 0)
      ((Fin.natAdd k j).castSucc) : ℝ) : ℂ) = _
    rw [show (Fin.natAdd k j).castSucc = Fin.castAdd 1 (Fin.natAdd k j) by rfl]
    simp only [Fin.append_left, Fin.append_right]
    simp [complexify] <;> ring
  have hLast :
      complexify (mkArg (0 : Space k)
        (fun j => (rt j : ℝ) * X j * ℓ) 0) (Fin.last (k + r)) = 0 := by
    have hi : Fin.last (k + r) = Fin.natAdd (k + r) (0 : Fin 1) := by
      ext
      simp
    rw [hi]
    change ((Fin.append (Fin.append (0 : Space k)
      (fun j => (rt j : ℝ) * X j * ℓ)) (fun _ : Fin 1 => 0)
      (Fin.natAdd (k + r) (0 : Fin 1)) : ℝ) : ℂ) = 0
    simp [Fin.append_right, complexify]
  simp_rw [hOrd, hProf, hLast]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    Hilbert16.BoxKernels.rateEuler, Hilbert16.AdditivePrimitives.coordDeriv,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hX]
  have hidx : (Fin.natAdd k j).castSucc = Fin.castAdd 1 (Fin.natAdd k j) := by
    apply Fin.ext
    rfl
  have hsingle : (Pi.single (Fin.natAdd k j).castSucc (1 : ℂ) : ComplexSpace (k + r + 1)) =
      Pi.single (Fin.castAdd 1 (Fin.natAdd k j)) 1 :=
    congrArg (fun i => (Pi.single i (1 : ℂ) : ComplexSpace (k + r + 1))) hidx
  rw [hsingle]
  push_cast
  ring

private theorem hasDerivAt_comp_mkArg_rateEuler {k r : ℕ} (rt : Fin r → ℚ)
    {ω : Space k} {X : ℝ → Space r} {X' : Space r} {ℓ s : ℝ}
    {F : ComplexSpace (k + r + 1) → ℂ}
    (hF : DifferentiableAt ℂ F (complexify (mkArg ω (X s) 0)))
    (hX : argProfC (complexify (mkArg ω (X s) 0)) = complexify (X s))
    (hpath : HasDerivAt (fun t => complexify (mkArg ω (X t) 0))
      (complexify (mkArg 0 X' 0)) s)
    (hX' : X' = fun j => (rt j : ℝ) * X s j * ℓ) :
    HasDerivAt (fun t => F (complexify (mkArg ω (X t) 0)))
      ((ℓ : ℂ) * Hilbert16.BoxKernels.rateEuler rt F
        (complexify (mkArg ω (X s) 0))) s := by
  have hcomp := (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hpath
  refine hcomp.congr_deriv ?_
  rw [hX']
  exact fderiv_mkArg_rateEuler rt hF (X s) hX ℓ

set_option maxHeartbeats 1000000 in
theorem AnnularResidual.action_deriv (hc : N.clockPower = 1) (hm : N.statePower = 1)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) :
    ∀ s ∈ Icc start finish, ∃ w' : ℝ, HasDerivAt (Rd.wAt V curve) w' s ∧ w' ≠ 0 ∧
      w' * (1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re) =
        |N.amplitude (A.parameter V)| *
          P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) *
          diagRe N V curve s := by
  intro s hs
  let num := |N.amplitude (A.parameter V)| *
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) *
    diagRe N V curve s
  let den := 1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re
  have hden_pos : 0 < den := one_add_ratioA_re_pos Rd h hs
  have hden_ne : den ≠ 0 := hden_pos.ne'
  have hamp_ne : N.amplitude (A.parameter V) ≠ 0 := amplitude_ne_zero Rd h hs
  have habs_ne : |N.amplitude (A.parameter V)| ≠ 0 := abs_ne_zero.mpr hamp_ne
  have hvel_ne : P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) ≠ 0 :=
    clock_velocity_ne_zero Rd h hs
  have hdiag_pos : 0 < diagRe N V curve s := diagRe_pos Rd h hs
  have hdiag_ne : diagRe N V curve s ≠ 0 := hdiag_pos.ne'
  have hnum_ne : num ≠ 0 := mul_ne_zero (mul_ne_zero habs_ne hvel_ne) hdiag_ne
  let p : Space a := A.parameter V
  let T : ℝ → ℝ := fun t => (chartAlong P V curve t).1
  let c : ℝ := P.clockVelocity (Fin.append p (planeCoordinates (curve s)))
  have hTderiv : HasDerivAt T c s := by
    simpa [T, c, p] using
      (chartAlong_hasDerivAt P V h.degree curve s (h.solution s hs) (h.region s hs)).1
  have hTpos : 0 < T s := P.positive_clock _ (h.region s hs)
  let χ : Fin N.profiles.count → ℝ := fun j => N.profiles.coefficient j p
  let α : Fin N.profiles.count → ℝ := fun j => (N.profiles.clockPower j : ℝ)
  let β : Fin N.profiles.count → ℚ := N.profiles.statePower
  let rt : Fin N.profiles.count → ℚ :=
    diagRates N.profiles.clockPower N.profiles.statePower
  let X : ℝ → Space N.profiles.count := fun t j =>
    if β j = 0 then χ j * T t ^ α j else 0
  let X' : Space N.profiles.count := fun j =>
    if β j = 0 then χ j * (α j * T s ^ (α j - 1) * c) else 0
  have hXderiv : HasDerivAt X X' s := by
    simpa [X, X', χ, α, β] using
      pureProfilePath_hasDerivAt N.profiles.statePower χ α hTderiv hTpos
  let ell : ℝ := c / T s
  have hXrate : X' = fun j => (rt j : ℝ) * X s j * ell := by
    funext j
    by_cases hb : β j = 0
    · simp [X', X, χ, α, β, rt, ell, diagRates, hb]
      rw [Real.rpow_sub_one hTpos.ne' (α j)]
      field_simp [hTpos.ne']
      ring
    · simp [X', X, χ, α, β, rt, ell, diagRates, hb]
  let xPath : ℝ → Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
    fun t => mkArg (N.factor.ordinary p) (X t) 0
  let W : ℝ → ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1) :=
    fun t => complexify (xPath t)
  have hxPath : HasDerivAt xPath (mkArg 0 X' 0) s :=
    mkArg_profilePath_hasDerivAt hXderiv
  have hWderiv : HasDerivAt W (complexify (mkArg 0 X' 0)) s := by
    simpa [W, xPath] using hasDerivAt_complexify hxPath
  have hWrepr (t : ℝ) : W t =
      mkArgC (complexify (N.factor.ordinary p)) (complexify (X t)) 0 := by
    simpa [W, xPath] using complexify_mkArg_local (N.factor.ordinary p) (X t) 0
  have hArgrepr (t : ℝ) : argAt N V curve t =
      mkArgC (complexify (N.factor.ordinary p))
        (complexify (N.profiles.value p (chartAlong P V curve t).1
          (chartAlong P V curve t).2)) 0 := by
    simpa [argAt, annArgC] using complexify_mkArg_local (N.factor.ordinary p)
      (N.profiles.value p (chartAlong P V curve t).1 (chartAlong P V curve t).2) 0
  have hXmask (t : ℝ) : maskProf β
      (complexify (N.profiles.value p (chartAlong P V curve t).1
        (chartAlong P V curve t).2)) = complexify (X t) := by
    funext j
    by_cases hb : β j = 0
    · simp only [maskProf, hb, if_pos, complexify]
      change ((N.profiles.coefficient j p *
        Real.rpow (chartAlong P V curve t).1 (N.profiles.clockPower j : ℝ) *
        Real.rpow (chartAlong P V curve t).2 (N.profiles.statePower j : ℝ) : ℝ) : ℂ) = _
      simp [X, χ, α, β, p, T, hb, Real.rpow_zero]
    · simp only [maskProf, hb, if_neg, complexify, X, β]
      simp
  have hMaskrepr (t : ℝ) : pureMask β (argAt N V curve t) =
      mkArgC (complexify (N.factor.ordinary p))
        (maskProf β (complexify (N.profiles.value p (chartAlong P V curve t).1
          (chartAlong P V curve t).2))) 0 := by
    rw [pureMask_eq, hArgrepr t, ordA_mkArgC, profA_mkArgC, lastA_mkArgC]
  have hW_eq : ∀ t, W t = pureMask β (argAt N V curve t) := by
    intro t
    rw [hWrepr t, hMaskrepr t]
    exact congrArg (fun Y => mkArgC (complexify (N.factor.ordinary p)) Y 0)
      (hXmask t).symm
  have hWbox : W s ∈ baseBoxC (complexify ω₀) ρ₁ := by
    rw [hW_eq s]
    exact pureMask_mem_baseBox β (h.box s hs)
  have hρpos : 0 < ρ₁ := lt_of_le_of_lt (norm_nonneg _) hWbox.1
  have hprof : argProfC (W s) = complexify (X s) := by
    funext j
    simp [W, xPath, argProfC, mkArg, complexify]
  have hWpath : HasDerivAt (fun t => complexify (mkArg (N.factor.ordinary p) (X t) 0))
      (complexify (mkArg 0 X' 0)) s := by
    simpa [W, xPath] using hWderiv
  let H0c : ℂ := Rd.pot (zeroProfA (W s))
  let H0 : ℝ := H0c.re
  let Sc : ℂ := Rd.shift (W s)
  let q : ℝ := Sc.re
  let Rc : ℂ := Rd.rest (W s)
  let R : ℝ := Rc.re
  let F0c : ℂ := diagInput N.factor.field.value N.profiles.statePower (W s)
  let F0 : ℝ := F0c.re
  let hp : ℝ := ((ell : ℂ) * Hilbert16.BoxKernels.rateEuler rt Rd.shift (W s)).re
  have hH0im : H0c.im = 0 := by
    let x0 : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
      mkArg (N.factor.ordinary p) 0 0
    have hz : zeroProfA (W s) = complexify x0 := by
      rw [hWrepr s]
      calc
        zeroProfA (mkArgC (complexify (N.factor.ordinary p))
            (complexify (X s)) 0) = mkArgC (complexify (N.factor.ordinary p)) 0 0 := by
          simp [zeroProfA, ordA_mkArgC, lastA_mkArgC]
        _ = complexify x0 := by
          symm
          rw [complexify_mkArg_local]
          congr 1
    have hzbox : complexify x0 ∈ baseBoxC (complexify ω₀) ρ₁ := by
      rw [← hz]
      exact zeroProfA_mem hρpos hWbox
    dsimp [H0c]
    rw [hz]
    exact Rd.pot_real x0 hzbox
  have hScim : Sc.im = 0 := by
    dsimp [Sc]
    exact Rd.shift_real (xPath s) (by simpa [W] using hWbox)
  have hRcim : Rc.im = 0 := by
    dsimp [Rc]
    exact Rd.rest_real (xPath s) (by simpa [W] using hWbox)
  have hH0real : H0c = (H0 : ℂ) := by
    exact complex_eq_ofReal_re hH0im
  have hScreal : Sc = (q : ℂ) := by
    exact complex_eq_ofReal_re hScim
  have hRcreal : Rc = (R : ℂ) := by
    exact complex_eq_ofReal_re hRcim
  have hzero_path : ∀ t, zeroProfA (W t) = zeroProfA (W s) := by
    intro t
    rw [hWrepr t, hWrepr s]
    simp [zeroProfA, ordA_mkArgC, lastA_mkArgC]
  have hzero_actual : ∀ t,
      zeroProfA (argAt N V curve t) = zeroProfA (W t) := by
    intro t
    rw [hW_eq t]
    unfold zeroProfA
    simp [ordA_pureMask, lastA_pureMask]
  have hH0actualAll : ∀ t,
      Rd.pot (zeroProfA (argAt N V curve t)) = H0c := by
    intro t
    rw [hzero_actual t, hzero_path t]
  have hShiftActual : ∀ t,
      Rd.shift (argAt N V curve t) = Rd.shift (W t) := by
    intro t
    rw [hW_eq t]
    exact Rd.shift_pure (argAt N V curve t)
  have hnear_eventually : ∀ᶠ t in 𝓝 s,
      W t ∈ baseBoxC (complexify ω₀) ρ₁ := by
    have hboxnhds : baseBoxC (complexify ω₀) ρ₁ ∈ 𝓝 (W s) :=
      (baseBoxC_open (complexify ω₀) ρ₁).mem_nhds hWbox
    exact hWderiv.continuousAt.eventually hboxnhds
  have hzero_box : zeroProfA (W s) ∈ baseBoxC (complexify ω₀) ρ₁ :=
    zeroProfA_mem hρpos hWbox
  have hH0base : H0c = diagInput N.factor.field.value N.profiles.statePower
      (zeroProfA (W s)) := by
    simpa [H0c] using Rd.base_eq (W s) hWbox
  have hF0near := Rd.diag_near (zeroProfA (W s)) hzero_box
  have hF0rebound : |(diagInput N.factor.field.value N.profiles.statePower
      (zeroProfA (W s))).re - 1| ≤ 1 / 2 := by
    calc
      |(diagInput N.factor.field.value N.profiles.statePower
          (zeroProfA (W s))).re - 1| =
          |(diagInput N.factor.field.value N.profiles.statePower
            (zeroProfA (W s)) - 1).re| := by simp
      _ ≤ ‖diagInput N.factor.field.value N.profiles.statePower
            (zeroProfA (W s)) - 1‖ := Complex.abs_re_le_norm _
      _ ≤ 1 / 2 := hF0near
  have hH0pos : 0 < H0 := by
    change 0 < H0c.re
    rw [hH0base]
    have h := abs_le.mp hF0rebound
    linarith
  have hScnear := Rd.shift_near (W s) hWbox
  have hqbound : |Sc.re - 1| ≤ 1 / 2 := by
    have h := (Complex.abs_re_le_norm (Rd.shift (W s) - 1)).trans hScnear
    simpa [Sc] using h
  have hqpos : 0 < q := by
    have h := abs_le.mp hqbound
    linarith
  have hqne : q ≠ 0 := hqpos.ne'
  have hH0ne : H0 ≠ 0 := hH0pos.ne'
  have hslit : Sc ∈ Complex.slitPlane := by
    have hlt : ‖Sc - 1‖ < 1 := by
      exact hScnear.trans_lt (by norm_num)
    have hmem := Complex.mem_slitPlane_of_norm_lt_one (by simpa using hlt)
    have hrewrite : 1 + (Sc - 1) = Sc := by ring
    rw [hrewrite] at hmem
    exact hmem
  have hprofRate : X' = fun j => (rt j : ℝ) * X s j * ell := hXrate
  have hPotComp : HasDerivAt (fun t => Rd.pot (W t))
      ((ell : ℂ) * Hilbert16.BoxKernels.rateEuler rt Rd.pot (W s)) s := by
    apply hasDerivAt_comp_mkArg_rateEuler rt
      ((Rd.pot_analytic (W s) hWbox).differentiableAt) hprof hWpath hprofRate
  have hRestComp : HasDerivAt (fun t => Rd.rest (W t))
      ((ell : ℂ) * Hilbert16.BoxKernels.rateEuler rt Rd.rest (W s)) s := by
    apply hasDerivAt_comp_mkArg_rateEuler rt
      ((Rd.rest_analytic (W s) hWbox).differentiableAt) hprof hWpath hprofRate
  have hShiftComp : HasDerivAt (fun t => Rd.shift (W t))
      ((ell : ℂ) * Hilbert16.BoxKernels.rateEuler rt Rd.shift (W s)) s := by
    apply hasDerivAt_comp_mkArg_rateEuler rt
      ((Rd.shift_analytic (W s) hWbox).differentiableAt) hprof hWpath hprofRate
  let Hp' : ℂ := (ell : ℂ) * Hilbert16.BoxKernels.rateEuler rt Rd.pot (W s)
  let Hr' : ℂ := (ell : ℂ) * Hilbert16.BoxKernels.rateEuler rt Rd.rest (W s)
  let Hs' : ℂ := (ell : ℂ) * Hilbert16.BoxKernels.rateEuler rt Rd.shift (W s)
  have hPotHas : HasDerivAt (fun t => Rd.pot (W t)) Hp' s := by simpa [Hp'] using hPotComp
  have hRestHas : HasDerivAt (fun t => Rd.rest (W t)) Hr' s := by simpa [Hr'] using hRestComp
  have hShiftHas : HasDerivAt (fun t => Rd.shift (W t)) Hs' s := by simpa [Hs'] using hShiftComp
  have hLogHas : HasDerivAt (fun t => Complex.log (Rd.shift (W t))) (Sc⁻¹ * Hs') s := by
    have hlogF : HasFDerivAt Complex.log
        (ContinuousLinearMap.toSpanSingleton ℂ Sc⁻¹) Sc :=
      (Complex.hasDerivAt_log hslit).hasFDerivAt
    have h := (hlogF.restrictScalars ℝ).comp_hasDerivAt s hShiftHas
    simpa [Function.comp_def, mul_comm] using h
  let rhs : ℝ → ℂ := fun t =>
    H0c * Rd.shift (W t) + Rd.rest (W t) * Complex.log (Rd.shift (W t))
  have hRhsHas : HasDerivAt rhs
      (H0c * Hs' + Hr' * Complex.log Sc + Rd.rest (W s) * (Sc⁻¹ * Hs')) s := by
    have h := (hShiftHas.const_mul H0c).add (hRestHas.mul hLogHas)
    convert h using 1 <;> simp [rhs, Sc, Hs', Hr'] <;> ring
  have hShiftEqEventually : (fun t => Rd.pot (W t)) =ᶠ[𝓝 s] rhs := by
    filter_upwards [hnear_eventually] with t hbox
    have hEq := Rd.shift_eq (W t) hbox
    rw [hzero_path t] at hEq
    simpa [rhs] using hEq
  have hDerivEq := (hPotHas.congr_of_eventuallyEq hShiftEqEventually.symm).unique hRhsHas
  have hPotEuler : Hilbert16.BoxKernels.rateEuler rt Rd.pot (W s) =
      F0c - Rd.pot (W s) - Rd.rest (W s) := by
    calc
      Hilbert16.BoxKernels.rateEuler rt Rd.pot (W s) =
          (Rd.pot (W s) + Hilbert16.BoxKernels.rateEuler rt Rd.pot (W s) +
            Rd.rest (W s)) -
            Rd.pot (W s) - Rd.rest (W s) := by ring
      _ = F0c - Rd.pot (W s) - Rd.rest (W s) := by
        rw [Rd.pot_eq (W s) hWbox]
  have hRestEuler : Hilbert16.BoxKernels.rateEuler rt Rd.rest (W s) = -Rd.rest (W s) :=
    Rd.rest_euler (W s) hWbox
  have hDiffEq : (ell : ℂ) * (F0c - Rd.pot (W s) - Rd.rest (W s)) =
      H0c * Hs' + (ell : ℂ) * (-Rd.rest (W s)) * Complex.log Sc +
        Rd.rest (W s) * (Sc⁻¹ * Hs') := by
    calc
      (ell : ℂ) * (F0c - Rd.pot (W s) - Rd.rest (W s)) = Hp' := by
        simp [Hp', hPotEuler]
      _ = H0c * Hs' + Hr' * Complex.log Sc +
          Rd.rest (W s) * (Sc⁻¹ * Hs') := hDerivEq
      _ = H0c * Hs' + (ell : ℂ) * (-Rd.rest (W s)) * Complex.log Sc +
          Rd.rest (W s) * (Sc⁻¹ * Hs') := by
        simp [Hr', Hs', hRestEuler]
  have hShiftEqAt := Rd.shift_eq (W s) hWbox
  have hShiftEqAtH0 : Rd.pot (W s) = H0c * Sc +
      Rd.rest (W s) * Complex.log Sc := by
    simpa [H0c, Sc] using hShiftEqAt
  have hMainComplex : (ell : ℂ) * (F0c - H0c * Sc - Rd.rest (W s)) =
      H0c * Hs' + Rd.rest (W s) * (Sc⁻¹ * Hs') := by
    calc
      (ell : ℂ) * (F0c - H0c * Sc - Rd.rest (W s)) =
          (ell : ℂ) * (F0c - Rd.pot (W s) - Rd.rest (W s)) +
            (ell : ℂ) * (Rd.pot (W s) - H0c * Sc) := by ring
      _ = H0c * Hs' + (ell : ℂ) * (-Rd.rest (W s)) * Complex.log Sc +
            Rd.rest (W s) * (Sc⁻¹ * Hs') +
            (ell : ℂ) * (Rd.rest (W s) * Complex.log Sc) := by
        rw [hDiffEq, hShiftEqAtH0]
        <;> ring
      _ = H0c * Hs' + Rd.rest (W s) * (Sc⁻¹ * Hs') := by ring
  have hScInv : Sc⁻¹ = ((q⁻¹ : ℝ) : ℂ) := by
    rw [hScreal]
    simp
  have hMainReal : ell * (F0 - H0 * q - R) = H0 * hp + R * (q⁻¹ * hp) := by
    have h := congrArg Complex.re hMainComplex
    have hRestAtReal : Rd.rest (W s) = (R : ℂ) := by simpa [Rc] using hRcreal
    rw [hScInv, hH0real, hScreal, hRestAtReal] at h
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at h
    simpa [F0, H0, q, R, hp, Hs'] using h
  have hShiftRelation : ell * q * (F0 - H0 * q - R) = (H0 * q + R) * hp := by
    calc
      ell * q * (F0 - H0 * q - R) =
          (ell * (F0 - H0 * q - R)) * q := by ring
      _ = (H0 * hp + R * (q⁻¹ * hp)) * q := by rw [hMainReal]
      _ = (H0 * q + R) * hp := by field_simp [hqne] <;> ring
  have hH0actualAt : Rd.pot (zeroProfA (argAt N V curve s)) = H0c := hH0actualAll s
  have hRestActual : Rd.rest (argAt N V curve s) = Rc := by
    calc
      Rd.rest (argAt N V curve s) = Rd.rest (pureMask β (argAt N V curve s)) :=
        Rd.rest_pure (argAt N V curve s)
      _ = Rc := by simpa [Rc] using congrArg Rd.rest (hW_eq s).symm
  have hShiftActualAt : Rd.shift (argAt N V curve s) = Sc := hShiftActual s
  have hRatio : ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s) =
      ((R / (H0 * q) : ℝ) : ℂ) := by
    unfold ratioA
    rw [hRestActual, hH0actualAt, hShiftActualAt, hRcreal, hH0real, hScreal]
    simp [Complex.ofReal_div]
  have hRatioRe : (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re =
      R / (H0 * q) := by
    rw [hRatio]
    exact Complex.ofReal_re _
  have hF0actual : diagInput N.factor.field.value N.profiles.statePower (W s) =
      diagInput N.factor.field.value N.profiles.statePower (argAt N V curve s) := by
    calc
      diagInput N.factor.field.value N.profiles.statePower (W s) =
          diagInput N.factor.field.value N.profiles.statePower
            (pureMask β (argAt N V curve s)) := by rw [hW_eq s]
      _ = diagInput N.factor.field.value N.profiles.statePower (argAt N V curve s) :=
        diagInput_pureMask _ _ _
  have hF0actualRe : F0 = diagRe N V curve s := by
    dsimp [F0, F0c, diagRe]
    exact congrArg Complex.re hF0actual
  have hTmul : T s * ell = c := by
    dsimp [ell]
    field_simp [hTpos.ne']
  let wder : ℝ := |N.amplitude (A.parameter V)| * c * H0 * q +
    |N.amplitude (A.parameter V)| * T s * H0 * hp
  have hSre : HasDerivAt (fun t => (Rd.shift (W t)).re) hp s := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hShiftHas
    simpa [Function.comp_def, Complex.reCLM_apply, hp, Hs'] using h
  have hActionHas : HasDerivAt (Rd.wAt V curve) wder s := by
    have hprod₁ : HasDerivAt (fun t => |N.amplitude (A.parameter V)| * T t)
        (|N.amplitude (A.parameter V)| * c) s := hTderiv.const_mul _
    have hprod₂ : HasDerivAt
        (fun t => |N.amplitude (A.parameter V)| * T t * H0)
        (|N.amplitude (A.parameter V)| * c * H0) s := hprod₁.mul_const _
    have hprod₃ := hprod₂.mul hSre
    have hfun : (fun t => |N.amplitude (A.parameter V)| * T t * H0) *
        (fun t => (Rd.shift (W t)).re) = Rd.wAt V curve := by
      funext t
      change |N.amplitude (A.parameter V)| * T t * H0 * (Rd.shift (W t)).re = _
      dsimp [AnnularResidual.wAt, T, H0]
      rw [hH0actualAll t, hShiftActual t]
    have hfunEv : (fun t => |N.amplitude (A.parameter V)| * T t * H0) *
        (fun t => (Rd.shift (W t)).re) =ᶠ[𝓝 s] Rd.wAt V curve :=
      Filter.Eventually.of_forall fun t => congrFun hfun t
    have hfinal := hprod₃.congr_of_eventuallyEq hfunEv.symm
    convert hfinal using 1 <;> simp [wder] <;> ring
  have hden_ratio : den = 1 + R / (H0 * q) := by
    dsimp [den]
    rw [hRatioRe]
  have hExpand : (ell * q + hp) * (H0 * q + R) = ell * q * F0 := by
    have hRel' : hp * (H0 * q + R) = ell * q * (F0 - H0 * q - R) := by
      calc
        hp * (H0 * q + R) = (H0 * q + R) * hp := by ring
        _ = ell * q * (F0 - H0 * q - R) := hShiftRelation.symm
    calc
      (ell * q + hp) * (H0 * q + R) =
          ell * q * (H0 * q + R) + hp * (H0 * q + R) := by ring
      _ = ell * q * (H0 * q + R) + ell * q * (F0 - H0 * q - R) := by rw [hRel']
      _ = ell * q * F0 := by ring
  have hformula : wder * den = num := by
    have hcalc :
        (|N.amplitude (A.parameter V)| * c * H0 * q +
          |N.amplitude (A.parameter V)| * T s * H0 * hp) *
            (1 + R / (H0 * q)) = |N.amplitude (A.parameter V)| * c * F0 := by
      calc
        _ = |N.amplitude (A.parameter V)| * T s * H0 *
              (ell * q + hp) * ((H0 * q + R) / (H0 * q)) := by
          rw [← hTmul]
          field_simp [hH0ne, hqne] <;> ring
        _ = |N.amplitude (A.parameter V)| * T s * H0 *
              ((ell * q + hp) * (H0 * q + R) / (H0 * q)) := by ring
        _ = |N.amplitude (A.parameter V)| * T s * H0 *
              (ell * q * F0 / (H0 * q)) := by rw [hExpand]
        _ = |N.amplitude (A.parameter V)| * c * F0 := by
          field_simp [hH0ne, hqne]
          rw [hTmul]
          ring
    rw [hden_ratio]
    change (|N.amplitude (A.parameter V)| * c * H0 * q +
      |N.amplitude (A.parameter V)| * T s * H0 * hp) *
        (1 + R / (H0 * q)) =
      |N.amplitude (A.parameter V)| * c * diagRe N V curve s
    rw [← hF0actualRe]
    exact hcalc
  have hwder_ne : wder ≠ 0 := by
    intro hwder0
    apply hnum_ne
    calc
      num = wder * den := hformula.symm
      _ = 0 := by simp [hwder0]
  exact ⟨wder, hActionHas, hwder_ne, hformula⟩

end Hilbert16.PowerAnnuli
