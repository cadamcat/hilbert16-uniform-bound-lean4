import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.Pending.ActionDeriv
import Hilbert16.PowerAnnuli.Additive.Pending.ResidualDeriv
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Residual path: the residual flow in the action clock
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC mkArg mkArgC)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
variable (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)

/-- A complex number with vanishing imaginary part is the coercion of its real
part. -/
private theorem eq_ofReal_re_of_im {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) := by
  apply Complex.ext <;> simp [h]

/-- The factor with zero state slot equals the factor itself at a point whose
state slot is zero. -/
private theorem factorAt_of_last_zero {k r : ℕ} {f : ComplexSpace (k + r + 1) → ℂ}
    {w : ComplexSpace (k + r + 1)} (h : w (Fin.last _) = 0) : factorAt f w = f w := by
  unfold factorAt
  rw [← h, mkArgC_eta]

/-- The ordinary block of a complexified real point. -/
private theorem argOrdC_complexify {k r : ℕ} (x : Space (k + r + 1)) :
    argOrdC (complexify x) = complexify (fun i => x (Fin.castAdd 1 (Fin.castAdd r i))) := by
  funext i; rfl

/-- The profile block of a complexified real point. -/
private theorem argProfC_complexify {k r : ℕ} (x : Space (k + r + 1)) :
    argProfC (complexify x) = complexify (fun j => x (Fin.castAdd 1 (Fin.natAdd k j))) := by
  funext j; rfl

/-- Along a residual path, the residual from a reference time moves with the action clock
`w` at the rate `κ Re G` of the residual field at the residual argument.
Source: 10-terminal.tex:486-517. -/
theorem AnnularResidual.resid_flow (hc : N.clockPower = 1) (hm : N.statePower = 1)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {tr s : ℝ} (htr : tr ∈ Icc start finish)
    (hs : s ∈ Icc start finish) (hz : |Rd.zAt V curve tr s| < residStateR ρ₁ ρ₃)
    {w' : ℝ} (hw' : HasDerivAt (Rd.wAt V curve) w' s) :
    HasDerivAt (Rd.zAt V curve tr)
      (ampSign N V * (Rd.resid.value (residArg N.profiles.clockPower N.profiles.statePower
        Rd.pot Rd.rest Rd.shift (argAt N V curve s) (Rd.zAt V curve tr s : ℂ))).re * w') s := by
  -- the radii and the size constant are positive
  have hstatePos : 0 < residStateR ρ₁ ρ₃ := lt_of_le_of_lt (abs_nonneg _) hz
  have hmin : 0 < min ρ₁ ρ₃ := by
    unfold residStateR at hstatePos
    linarith
  have hρ₁ : 0 < ρ₁ := lt_of_lt_of_le hmin (min_le_left _ _)
  have hρ₃ : 0 < ρ₃ := lt_of_lt_of_le hmin (min_le_right _ _)
  have hCpos : 0 < C := by
    by_contra hC
    have hminhalf : 0 < min ρ₃ (1 / 2) := lt_min hρ₃ (by norm_num)
    have hle : min ρ₃ (1 / 2) / C ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hminhalf.le (le_of_not_gt hC)
    linarith [norm_nonneg (argProfC (argAt N V curve s)), h.small s hs]
  have hprof : ‖argProfC (argAt N V curve s)‖ < ρ₃ / C :=
    lt_of_lt_of_le (h.small s hs)
      (div_le_div_of_nonneg_right (min_le_left ρ₃ (1 / 2)) hCpos.le)
  have hstate : ‖((Rd.zAt V curve tr s : ℝ) : ℂ)‖ < ρ₃ := by
    rw [Complex.norm_real]
    exact lt_trans hz (by unfold residStateR; linarith [min_le_right ρ₁ ρ₃])
  have hresidEq := Rd.resid_eq (argAt N V curve s) (h.box s hs)
    ((Rd.zAt V curve tr s : ℝ) : ℂ) hprof hstate
  -- the realized argument is a complexified real point
  let p : Space a := A.parameter V
  let T : ℝ := (chartAlong P V curve s).1
  let U : ℝ := (chartAlong P V curve s).2
  let prof : Space N.profiles.count := N.profiles.value p T U
  let argR : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
    N.factor.arguments p prof 0
  have hargR : argAt N V curve s = complexify argR := rfl
  have hphys : Fin.append p (planeCoordinates (curve s)) ∈ P.region := h.region s hs
  have hlast : argAt N V curve s (Fin.last _) = 0 := by
    rw [hargR]
    change (((Fin.append (Fin.append (N.factor.ordinary p) prof) (fun _ : Fin 1 => (0 : ℝ)))
      (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) : ℝ) : ℂ) = 0
    simp only [Fin.append_right]
    simp
  have hbox : argAt N V curve s ∈ baseBoxC (complexify ω₀) ρ₁ := h.box s hs
  have hboxR : complexify argR ∈ baseBoxC (complexify ω₀) ρ₁ := by
    rw [← hargR]
    exact hbox
  -- the factor and its pure part at the realized argument are real
  have hphysBall : complexify argR ∈ Metric.ball
      (cellCenter (r := N.profiles.count) (N.factor.ordinary p)) N.factor.radius := by
    have hb := (N.bounds (Fin.append p (planeCoordinates (curve s))) hphys).2.1
    simpa [argR, prof, p, T, U, chartAlong, WeakFactor.arguments, append_castAdd_param] using hb
  have hphysBall2 : complexify argR ∈ Metric.ball
      (cellCenter (r := N.profiles.count) (N.factor.ordinary p)) (2 * N.factor.radius) :=
    ball_subset_ball (by linarith [N.factor.radius_positive]) hphysBall
  have hphysDomain : complexify argR ∈ N.factor.field.domain :=
    N.room (Fin.append p (planeCoordinates (curve s))) hphys
      (by simpa [append_castAdd_param, argR] using hphysBall2)
  have hfactorIm : (factorAt N.factor.field.value (argAt N V curve s)).im = 0 := by
    have hreal := N.factor.field.real_values argR hphysDomain
    rw [factorAt_of_last_zero (f := N.factor.field.value) hlast, hargR]
    exact hreal
  have hordR : argOrdC (complexify argR) = complexify (N.factor.ordinary p) := by
    rw [argOrdC_complexify]
    congr 1
    funext i
    simp [WeakFactor.arguments, argR, Fin.append_left]
  have hprofR : argProfC (complexify argR) = complexify prof := by
    rw [argProfC_complexify]
    congr 1
    funext j
    simp [WeakFactor.arguments, argR, Fin.append_left, Fin.append_right]
  have hlastR : (complexify argR) (Fin.last _) = 0 := by
    rw [← hargR]
    exact hlast
  let profMask : Space N.profiles.count :=
    fun j => if N.profiles.statePower j = 0 then prof j else 0
  have hargsDiff (Y : Space N.profiles.count) :
      complexify (N.factor.arguments p Y 0) -
          cellCenter (r := N.profiles.count) (N.factor.ordinary p) =
        complexify (Fin.append (Fin.append (0 : Space N.factor.ordinaryCount) Y)
          (fun _ : Fin 1 => (0 : ℝ))) := by
    funext i
    refine Fin.addCases (m := N.factor.ordinaryCount + N.profiles.count) (n := 1)
      (fun m => ?_) (fun k => ?_) i
    · refine Fin.addCases (m := N.factor.ordinaryCount) (n := N.profiles.count)
        (fun k => ?_) (fun j => ?_) m
      · simp [WeakFactor.arguments, cellCenter, complexify, Fin.append_left]
      · simp [WeakFactor.arguments, cellCenter, complexify, Fin.append_left, Fin.append_right]
    · simp [WeakFactor.arguments, cellCenter, complexify, Fin.append_right]
  have hactualNorm :
      ‖Fin.append (Fin.append (0 : Space N.factor.ordinaryCount) prof)
        (fun _ : Fin 1 => (0 : ℝ))‖ < N.factor.radius := by
    have hb := hphysBall
    rw [Metric.mem_ball, dist_eq_norm] at hb
    rw [hargsDiff prof, norm_complexify] at hb
    exact hb
  have hmaskedNorm :
      ‖Fin.append (Fin.append (0 : Space N.factor.ordinaryCount) profMask)
        (fun _ : Fin 1 => (0 : ℝ))‖ ≤
      ‖Fin.append (Fin.append (0 : Space N.factor.ordinaryCount) prof)
        (fun _ : Fin 1 => (0 : ℝ))‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    refine Fin.addCases (m := N.factor.ordinaryCount + N.profiles.count) (n := 1)
      (fun m => ?_) (fun k => ?_) i
    · refine Fin.addCases (m := N.factor.ordinaryCount) (n := N.profiles.count)
        (fun k => ?_) (fun j => ?_) m
      · simp [Fin.append_left]
      · by_cases hb : N.profiles.statePower j = 0
        · have hcoord := norm_le_pi_norm
            (Fin.append (Fin.append (0 : Space N.factor.ordinaryCount) prof)
              (fun _ : Fin 1 => (0 : ℝ)))
            (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j))
          simpa [profMask, hb, Fin.append_left, Fin.append_right] using hcoord
        · simp [profMask, hb, Fin.append_left, Fin.append_right]
    · simp [Fin.append_right]
  have hmaskedBall : complexify (N.factor.arguments p profMask 0) ∈ Metric.ball
      (cellCenter (r := N.profiles.count) (N.factor.ordinary p)) N.factor.radius := by
    rw [Metric.mem_ball, dist_eq_norm, hargsDiff profMask, norm_complexify]
    exact hmaskedNorm.trans_lt hactualNorm
  have hmaskedBall2 : complexify (N.factor.arguments p profMask 0) ∈ Metric.ball
      (cellCenter (r := N.profiles.count) (N.factor.ordinary p)) (2 * N.factor.radius) :=
    ball_subset_ball (by linarith [N.factor.radius_positive]) hmaskedBall
  have hmaskedDomain : complexify (N.factor.arguments p profMask 0) ∈ N.factor.field.domain :=
    N.room (Fin.append p (planeCoordinates (curve s))) hphys
      (by simpa [append_castAdd_param] using hmaskedBall2)
  have hmaskProf : maskProf N.profiles.statePower (complexify prof) = complexify profMask := by
    funext j
    by_cases hb : N.profiles.statePower j = 0
    · simp [maskProf, profMask, complexify, hb]
    · simp [maskProf, profMask, complexify, hb]
  have hmaskedArg : pureMask N.profiles.statePower (argAt N V curve s) =
      complexify (N.factor.arguments p profMask 0) := by
    have hlastMask : (pureMask N.profiles.statePower (argAt N V curve s)) (Fin.last _) = 0 := by
      rw [lastA_pureMask]
      exact hlast
    have hlastMaskR : (complexify (N.factor.arguments p profMask 0)) (Fin.last _) = 0 := by
      change (((Fin.append (Fin.append (N.factor.ordinary p) profMask) (fun _ : Fin 1 => (0 : ℝ)))
        (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) : ℝ) : ℂ) = 0
      simp only [Fin.append_right]
      simp
    have hord : argOrdC (pureMask N.profiles.statePower (argAt N V curve s)) =
        argOrdC (complexify (N.factor.arguments p profMask 0)) := by
      rw [ordA_pureMask, hargR, hordR, argOrdC_complexify]
      congr 1
      funext i
      simp [WeakFactor.arguments, Fin.append_left]
    have hprofEq' : argProfC (pureMask N.profiles.statePower (argAt N V curve s)) =
        argProfC (complexify (N.factor.arguments p profMask 0)) := by
      rw [profA_pureMask, hargR, hprofR, hmaskProf, argProfC_complexify]
      congr 1
      funext j
      simp [WeakFactor.arguments, Fin.append_left, Fin.append_right]
    calc pureMask N.profiles.statePower (argAt N V curve s)
        = mkArgC (argOrdC (pureMask N.profiles.statePower (argAt N V curve s)))
            (argProfC (pureMask N.profiles.statePower (argAt N V curve s)))
            ((pureMask N.profiles.statePower (argAt N V curve s)) (Fin.last _)) :=
          (mkArgC_eta _).symm
      _ = mkArgC (argOrdC (complexify (N.factor.arguments p profMask 0)))
            (argProfC (complexify (N.factor.arguments p profMask 0)))
            ((complexify (N.factor.arguments p profMask 0)) (Fin.last _)) := by
          rw [hord, hprofEq', hlastMask, hlastMaskR]
      _ = complexify (N.factor.arguments p profMask 0) := mkArgC_eta _
  have hdiagIm : (diagInput N.factor.field.value N.profiles.statePower
      (argAt N V curve s)).im = 0 := by
    have hlastMask : (pureMask N.profiles.statePower (argAt N V curve s)) (Fin.last _) = 0 := by
      rw [lastA_pureMask]
      exact hlast
    have hstep : diagInput N.factor.field.value N.profiles.statePower (argAt N V curve s) =
        N.factor.field.value (pureMask N.profiles.statePower (argAt N V curve s)) :=
      factorAt_of_last_zero hlastMask
    rw [hstep, hmaskedArg]
    exact N.factor.field.real_values _ hmaskedDomain
  -- the potential, the resonant part and the shift are real at the realized argument
  have hrestIm : (Rd.rest (argAt N V curve s)).im = 0 := by
    rw [hargR]
    exact Rd.rest_real argR hboxR
  have hshiftIm : (Rd.shift (argAt N V curve s)).im = 0 := by
    rw [hargR]
    exact Rd.shift_real argR hboxR
  have hzeroEq : zeroProfA (argAt N V curve s) =
      complexify (mkArg (N.factor.ordinary p) (0 : Space N.profiles.count) (0 : ℝ)) := by
    unfold zeroProfA
    rw [hargR, hordR, hlastR]
    funext i
    refine Fin.addCases (m := N.factor.ordinaryCount + N.profiles.count) (n := 1)
      (fun m => ?_) (fun j => ?_) i
    · refine Fin.addCases (m := N.factor.ordinaryCount) (n := N.profiles.count)
        (fun k => ?_) (fun j => ?_) m
      · simp [mkArgC, mkArg, complexify, Fin.append_left]
      · simp [mkArgC, mkArg, complexify, Fin.append_left, Fin.append_right]
    · have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst hj
      simp [mkArgC, mkArg, complexify, Fin.append_right]
  have hzeroBox : complexify (mkArg (N.factor.ordinary p) (0 : Space N.profiles.count) (0 : ℝ)) ∈
      baseBoxC (complexify ω₀) ρ₁ := by
    rw [← hzeroEq]
    exact zeroProfA_mem hρ₁ hbox
  have hpotIm : (Rd.pot (zeroProfA (argAt N V curve s))).im = 0 := by
    rw [hzeroEq]
    exact Rd.pot_real _ hzeroBox
  have hratioIm : (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).im = 0 := by
    unfold ratioA
    rw [eq_ofReal_re_of_im hrestIm, eq_ofReal_re_of_im hpotIm, eq_ofReal_re_of_im hshiftIm]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
    exact Complex.ofReal_im _
  -- the residual field at the residual argument is the real part of the quotient form
  have hratioEq : ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s) =
      ((ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re : ℂ) :=
    eq_ofReal_re_of_im hratioIm
  have hfactorEq : factorAt N.factor.field.value (argAt N V curve s) =
      ((factorRe N V curve s : ℝ) : ℂ) := eq_ofReal_re_of_im hfactorIm
  have hdiagEq : diagInput N.factor.field.value N.profiles.statePower (argAt N V curve s) =
      ((diagRe N V curve s : ℝ) : ℂ) := eq_ofReal_re_of_im hdiagIm
  have hvalueEq : Rd.resid.value (residArg N.profiles.clockPower N.profiles.statePower
      Rd.pot Rd.rest Rd.shift (argAt N V curve s) ((Rd.zAt V curve tr s : ℝ) : ℂ)) =
      (((1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re) *
        (factorRe N V curve s / diagRe N V curve s - 1) : ℝ) : ℂ) := by
    rw [hresidEq, hratioEq, hfactorEq, hdiagEq]
    push_cast
    simp only [Complex.ofReal_re]
  -- the pure part of the factor does not vanish
  have hF0ne : diagRe N V curve s ≠ 0 := by
    have hd := Rd.diag_near (argAt N V curve s) hbox
    have hre : |(diagInput N.factor.field.value N.profiles.statePower
        (argAt N V curve s)).re - 1| ≤ 1 / 2 := by
      calc |(diagInput N.factor.field.value N.profiles.statePower
              (argAt N V curve s)).re - 1|
          = |(diagInput N.factor.field.value N.profiles.statePower
              (argAt N V curve s) - 1).re| := by simp
        _ ≤ ‖diagInput N.factor.field.value N.profiles.statePower
              (argAt N V curve s) - 1‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / 2 := hd
    have hpos : (1 / 2 : ℝ) ≤ (diagInput N.factor.field.value N.profiles.statePower
        (argAt N V curve s)).re := by
      have := (abs_le.mp hre).1
      linarith
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hpos)
  -- the action relation at the given derivative
  obtain ⟨w₀', hw₀'d, -, haction⟩ := Rd.action_deriv hc hm h s hs
  have hweq : w' = w₀' := hw'.unique hw₀'d
  have hA : w' * (1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re) =
      |N.amplitude (A.parameter V)| *
        P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) *
        diagRe N V curve s := by
    rw [hweq]
    exact haction
  have hG : (Rd.resid.value (residArg N.profiles.clockPower N.profiles.statePower
      Rd.pot Rd.rest Rd.shift (argAt N V curve s) ((Rd.zAt V curve tr s : ℝ) : ℂ))).re
      = (1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re) *
        (factorRe N V curve s / diagRe N V curve s - 1) := by
    rw [hvalueEq, Complex.ofReal_re]
  refine (Rd.residual_deriv hc hm h htr s hs).congr_deriv ?_
  rw [hG]
  symm
  calc
    ampSign N V * ((1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re) *
        (factorRe N V curve s / diagRe N V curve s - 1)) * w'
        = ampSign N V * (factorRe N V curve s / diagRe N V curve s - 1) *
            (w' * (1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve s)).re)) := by ring
    _ = ampSign N V * (factorRe N V curve s / diagRe N V curve s - 1) *
          (|N.amplitude (A.parameter V)| *
            P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) *
            diagRe N V curve s) := by rw [hA]
    _ = ampSign N V * |N.amplitude (A.parameter V)| *
          P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) *
          (factorRe N V curve s - diagRe N V curve s) := by
        field_simp [hF0ne]

end Hilbert16.PowerAnnuli
