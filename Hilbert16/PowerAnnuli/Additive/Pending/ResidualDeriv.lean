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
import Hilbert16.PowerAnnuli.Additive.Pending.ActionDeriv
import Hilbert16.PowerAnnuli.Additive.Pending.GammaConst
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Pending.LogPowerDynamics
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Residual path: `residual_deriv`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC mkArg mkArgC)

private theorem eq_ofReal_re_of_im {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [h]

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
variable (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)

/- Proof sketch. `zAt s₀` is `log u - κ (w + γ₀ log w) + const` with `γ₀ = γ(s₀) = γ(s)`
(`gamma_const`). `(log u)' = A F τ' = κ |A| F τ'` (`log_power_dynamics`, `F` the real factor
value `= factorRe`, since `annArgC` has state slot `0` and `factorAt` reads it). The derivative of
`w + γ₀ log (w / w₀)` is `w' (1 + γ₀ / w) = w' (1 + ratioA) = |A| τ' F⁰` (`action_deriv`;
`γ / w = R / (H₀ h)` is the real part of `ratioA` since `w = |A| T H₀ h`, `γ = |A| T R`;
`w > 0` because `H₀ h` is within `1/4`·… of `1`). -/
/-- The residual has derivative `κ |A| τ' (F - F⁰)`. Source: 10-terminal.tex:486-490. -/
theorem AnnularResidual.residual_deriv (hc : N.clockPower = 1) (hm : N.statePower = 1)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc start finish) :
    ∀ s ∈ Icc start finish, HasDerivAt (Rd.zAt V curve s₀)
      (ampSign N V * |N.amplitude (A.parameter V)| *
        P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) *
        (factorRe N V curve s - diagRe N V curve s)) s := by
  intro s hs
  let x := argAt N V curve s
  let τ' := P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))
  let u' := N.factor.value (A.parameter V)
    (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
      (chartAlong P V curve s).2) 0
  let w := Rd.wAt V curve
  let w₀ := Rd.wAt V curve s₀
  let γ₀ := Rd.gammaAt V curve s₀
  let κ := ampSign N V
  have hs₀' : s₀ ∈ Icc start finish := hs₀
  have hlog : HasDerivAt (fun t => Real.log (chartAlong P V curve t).2)
      (N.amplitude (A.parameter V) * u' * τ') s := by
    have hd := log_power_dynamics N hc hm V h.degree curve s (h.solution s hs)
      (h.region s hs)
    simpa [stateAt, clockAt, chartAlong, u', τ'] using hd.2
  obtain ⟨w', hwd, hw'ne, haction⟩ := Rd.action_deriv hc hm h s hs
  have hγ := Rd.gamma_const hc hm h s₀ hs₀' s hs
  have hAne : N.amplitude (A.parameter V) ≠ 0 := by
    have h := N.amplitude_nonzero
      (Fin.append (A.parameter V) (planeCoordinates (curve s))) (h.region s hs)
    simpa [append_castAdd_param] using h
  have hsign : κ * |N.amplitude (A.parameter V)| = N.amplitude (A.parameter V) := by
    by_cases hp : 0 < N.amplitude (A.parameter V)
    · simp [κ, ampSign, hp, abs_of_pos hp]
    · have hn : N.amplitude (A.parameter V) < 0 :=
        lt_of_le_of_ne (le_of_not_gt hp) hAne
      simp [κ, ampSign, hp, abs_of_neg hn]
  have hbox : x ∈ baseBoxC (complexify ω₀) ρ₁ := by
    simpa [x, argAt] using h.box s hs
  have hρ₁ : 0 < ρ₁ := by
    have hp := hbox.2
    exact lt_of_le_of_lt (norm_nonneg _) hp
  have hzeroBox : zeroProfA x ∈ baseBoxC (complexify ω₀) ρ₁ :=
    zeroProfA_mem hρ₁ hbox
  let xR : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
    N.factor.arguments (A.parameter V)
      (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
        (chartAlong P V curve s).2) 0
  have hxR : x = complexify xR := by
    dsimp [x, argAt, annArgC, chartAlong]
    congr 1
  let xR0 : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
    N.factor.arguments (A.parameter V) 0 0
  have hxRlast : xR (Fin.last _) = 0 := by
    change (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
      (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
        (chartAlong P V curve s).2)) (fun _ : Fin 1 => (0 : ℝ)))
      (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) = 0
    simp
  have hxR0 : complexify xR0 = zeroProfA x := by
    rw [hxR]
    unfold zeroProfA
    funext i
    refine Fin.addCases (fun m => ?_) (fun m => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) m
      · change (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
          (0 : Space N.profiles.count)) (fun _ : Fin 1 => (0 : ℝ)))
          (Fin.castAdd 1 (Fin.castAdd N.profiles.count j)) =
          (Fin.append (Fin.append (argOrdC (complexify xR))
            (0 : ComplexSpace N.profiles.count))
            (fun _ : Fin 1 => (complexify xR) (Fin.last _)))
          (Fin.castAdd 1 (Fin.castAdd N.profiles.count j))
        simp only [Fin.append_left]
        simp [argOrdC, xR, WeakFactor.arguments, complexify, hxRlast]
      · change (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
          (0 : Space N.profiles.count)) (fun _ : Fin 1 => (0 : ℝ)))
          (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j)) =
          (Fin.append (Fin.append (argOrdC (complexify xR))
            (0 : ComplexSpace N.profiles.count))
            (fun _ : Fin 1 => (complexify xR) (Fin.last _)))
          (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j))
        simp [argOrdC, xR, WeakFactor.arguments, complexify, hxRlast]
    · change (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
        (0 : Space N.profiles.count)) (fun _ : Fin 1 => (0 : ℝ)))
        (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) m) =
        (Fin.append (Fin.append (argOrdC (complexify xR))
          (0 : ComplexSpace N.profiles.count))
          (fun _ : Fin 1 => (complexify xR) (Fin.last _)))
        (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) m)
      have hm : m = 0 := Subsingleton.elim _ _
      subst hm
      rw [show (Fin.last (N.factor.ordinaryCount + N.profiles.count) :
          Fin (N.factor.ordinaryCount + N.profiles.count + 1)) =
            Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1) by rfl]
      simp [xR, WeakFactor.arguments, complexify, Fin.append_right, hxRlast]
  have hrestIm : (Rd.rest x).im = 0 := by
    simpa [hxR] using Rd.rest_real xR hbox
  have hshiftIm : (Rd.shift x).im = 0 := by
    simpa [hxR] using Rd.shift_real xR hbox
  have hpotIm : (Rd.pot (zeroProfA x)).im = 0 := by
    have hp := Rd.pot_real xR0 (by simpa [hxR0] using hzeroBox)
    simpa [hxR0] using hp
  have hrestOf : Rd.rest x = (Rd.rest x).re := eq_ofReal_re_of_im hrestIm
  have hshiftOf : Rd.shift x = (Rd.shift x).re := eq_ofReal_re_of_im hshiftIm
  have hpotOf : Rd.pot (zeroProfA x) = (Rd.pot (zeroProfA x)).re :=
    eq_ofReal_re_of_im hpotIm
  have hdiagBound := Rd.diag_near (zeroProfA x) hzeroBox
  have hpotReBound : |(Rd.pot (zeroProfA x)).re - 1| ≤ 1 / 2 := by
    rw [Rd.base_eq x hbox]
    calc
      |(diagInput N.factor.field.value N.profiles.statePower (zeroProfA x)).re - 1|
          = |((diagInput N.factor.field.value N.profiles.statePower (zeroProfA x) - 1)).re| := by
              simp
      _ ≤ ‖diagInput N.factor.field.value N.profiles.statePower (zeroProfA x) - 1‖ :=
            Complex.abs_re_le_norm _
      _ ≤ 1 / 2 := hdiagBound
  have hpotPos : 0 < (Rd.pot (zeroProfA x)).re := by
    rcases abs_le.mp hpotReBound with ⟨hl, _⟩
    linarith
  have hshiftBound := Rd.shift_near x hbox
  have hshiftReBound : |(Rd.shift x).re - 1| ≤ 1 / 2 := by
    calc
      |(Rd.shift x).re - 1| = |(Rd.shift x - 1).re| := by simp
      _ ≤ ‖Rd.shift x - 1‖ := Complex.abs_re_le_norm _
      _ ≤ 1 / 2 := hshiftBound
  have hshiftPos : 0 < (Rd.shift x).re := by
    rcases abs_le.mp hshiftReBound with ⟨hl, _⟩
    linarith
  have hTpos : 0 < (chartAlong P V curve s).1 :=
    P.positive_clock _ (h.region s hs)
  have hAabs : 0 < |N.amplitude (A.parameter V)| := abs_pos.mpr hAne
  have hwpos : 0 < w s := by
    dsimp [w, AnnularResidual.wAt]
    exact mul_pos (mul_pos (mul_pos hAabs hTpos) hpotPos) hshiftPos
  have hw₀pos : 0 < w₀ := by
    dsimp [w₀, AnnularResidual.wAt]
    have hbox₀ : argAt N V curve s₀ ∈ baseBoxC (complexify ω₀) ρ₁ := by
      simpa [argAt] using h.box s₀ hs₀'
    have hzeroBox₀ := zeroProfA_mem hρ₁ hbox₀
    have hreal₀ : argAt N V curve s₀ = complexify
        (N.factor.arguments (A.parameter V)
          (N.profiles.value (A.parameter V) (chartAlong P V curve s₀).1
            (chartAlong P V curve s₀).2) 0) := by
      dsimp [argAt, annArgC, chartAlong]
      congr 1
    have hpot₀bound := Rd.diag_near (zeroProfA (argAt N V curve s₀)) hzeroBox₀
    have hpot₀re : 0 < (Rd.pot (zeroProfA (argAt N V curve s₀))).re := by
      have hbase₀ := Rd.base_eq (argAt N V curve s₀) hbox₀
      have hb : |(Rd.pot (zeroProfA (argAt N V curve s₀))).re - 1| ≤ 1 / 2 := by
        rw [hbase₀]
        calc
          |(diagInput N.factor.field.value N.profiles.statePower
              (zeroProfA (argAt N V curve s₀))).re - 1|
              = |((diagInput N.factor.field.value N.profiles.statePower
                  (zeroProfA (argAt N V curve s₀)) - 1)).re| := by simp
          _ ≤ ‖diagInput N.factor.field.value N.profiles.statePower
                (zeroProfA (argAt N V curve s₀)) - 1‖ := Complex.abs_re_le_norm _
          _ ≤ 1 / 2 := hpot₀bound
      rcases abs_le.mp hb with ⟨hl, _⟩
      linarith
    have hshift₀bound := Rd.shift_near (argAt N V curve s₀) hbox₀
    have hshift₀re : 0 < (Rd.shift (argAt N V curve s₀)).re := by
      have hb : |(Rd.shift (argAt N V curve s₀)).re - 1| ≤ 1 / 2 := by
        calc
          |(Rd.shift (argAt N V curve s₀)).re - 1|
              = |(Rd.shift (argAt N V curve s₀) - 1).re| := by simp
          _ ≤ ‖Rd.shift (argAt N V curve s₀) - 1‖ := Complex.abs_re_le_norm _
          _ ≤ 1 / 2 := hshift₀bound
      rcases abs_le.mp hb with ⟨hl, _⟩
      linarith
    have hT₀pos : 0 < (chartAlong P V curve s₀).1 :=
      P.positive_clock _ (h.region s₀ hs₀')
    exact mul_pos (mul_pos (mul_pos hAabs hT₀pos) hpot₀re) hshift₀re
  have hratioNow : (ratioA Rd.pot Rd.rest Rd.shift x).re =
      Rd.gammaAt V curve s / Rd.wAt V curve s := by
    have hratioValue : (ratioA Rd.pot Rd.rest Rd.shift x).re =
        (Rd.rest x).re / ((Rd.pot (zeroProfA x)).re * (Rd.shift x).re) := by
      unfold ratioA
      rw [hrestOf, hpotOf, hshiftOf]
      rw [← Complex.ofReal_mul, Complex.div_ofReal_re, Complex.ofReal_re]
      simp
    rw [hratioValue]
    dsimp [AnnularResidual.gammaAt, AnnularResidual.wAt]
    rw [hrestOf, hpotOf, hshiftOf]
    simp only [Complex.ofReal_re]
    field_simp [hAne, hTpos.ne', hpotPos.ne', hshiftPos.ne']
    <;> ring
  have hratio : (ratioA Rd.pot Rd.rest Rd.shift x).re = γ₀ / w s := by
    have hratio' := hratioNow
    dsimp [γ₀, w]
    rw [← hγ] at hratio'
    exact hratio'
  have hactionSlope : w' + γ₀ * (w' / w s) =
      |N.amplitude (A.parameter V)| * τ' * diagRe N V curve s := by
    calc
      w' + γ₀ * (w' / w s) = w' * (1 + γ₀ / w s) := by ring
      _ = w' * (1 + (ratioA Rd.pot Rd.rest Rd.shift x).re) := by rw [hratio]
      _ = |N.amplitude (A.parameter V)| * τ' * diagRe N V curve s := by
        simpa [x, τ'] using haction
  have hlogquot : HasDerivAt (fun t => w t / w₀) (w' / w₀) s := by
    simpa [w, w₀] using hwd.div_const (Rd.wAt V curve s₀)
  have hlogquot' : HasDerivAt (fun t => Real.log (w t / w₀)) (w' / w s) s := by
    have h := hlogquot.log (div_pos hwpos hw₀pos).ne'
    convert h using 1 <;> field_simp [hwpos.ne', hw₀pos.ne'] <;> ring
  have hactionFun : HasDerivAt
      (fun t => w t + γ₀ * Real.log (w t / w₀))
      (w' + γ₀ * (w' / w s)) s := by
    convert hwd.add (hlogquot'.const_mul γ₀) using 1
  have hresidual : HasDerivAt (Rd.zAt V curve s₀)
      (N.amplitude (A.parameter V) * u' * τ' -
        κ * (w' + γ₀ * (w' / w s))) s := by
    have hlogdiff := hlog.sub_const (Real.log (chartAlong P V curve s₀).2)
    have hsub := (hactionFun.sub_const (Rd.wAt V curve s₀)).const_mul κ
    have hz := hlogdiff.sub hsub
    change HasDerivAt
      (fun t => Real.log (chartAlong P V curve t).2 -
        Real.log (chartAlong P V curve s₀).2 -
        κ * (w t + γ₀ * Real.log (w t / w₀) - w₀)) _ s
    convert hz using 1 <;> simp [w, w₀, γ₀, κ, Pi.sub_apply]
  have hfactor : factorRe N V curve s = u' := by
    have hlast : x (Fin.last _) = 0 := by
      rw [hxR]
      simpa [complexify] using hxRlast
    have hfactorArg : mkArgC (argOrdC x) (argProfC x) 0 = x := by
      have hη := mkArgC_eta x
      rw [hlast] at hη
      exact hη
    change (N.factor.field.value (mkArgC (argOrdC x) (argProfC x) 0)).re =
      N.factor.field.realValue xR
    rw [hfactorArg, hxR]
    rfl
  refine hresidual.congr_deriv ?_
  rw [hactionSlope]
  calc
    N.amplitude (A.parameter V) * u' * τ' -
        κ * (|N.amplitude (A.parameter V)| * τ' * diagRe N V curve s) =
        κ * |N.amplitude (A.parameter V)| * u' * τ' -
          κ * (|N.amplitude (A.parameter V)| * τ' * diagRe N V curve s) := by
            exact (congrArg (fun a : ℝ => a * u' * τ' -
              κ * (|N.amplitude (A.parameter V)| * τ' * diagRe N V curve s)) hsign).symm
    _ = κ * |N.amplitude (A.parameter V)| * τ' *
        (factorRe N V curve s - diagRe N V curve s) := by
          rw [hfactor]
          ring

end Hilbert16.PowerAnnuli
