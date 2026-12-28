import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Raw
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.TerminalModels.AdditiveActionCoordinate
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionPhysicalTies
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableRealField
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/- Proof sketch. Write `q, p, w` for the actions at `tq, tp, s`, `γ = gammaAt tq`, `Q = outerAt tq tp`,
`S = Q - q > 0`, `ω` the ordinary block. All three points lie on the branch, so the actions are
positive (`SimpleNonzeroForm.actionAt_pos`). Unfold `slowRealActionForcing`,
`slowRealSourceArgument`, `slowRealActionProfiles`, and use `slowRealActionArgument_product`
(TerminalModels/BoundedActionStableKernel.lean): the action argument is `((γ/q, S/q), actionClock rev u)`;
rewrite with `hu`. By `boundedActionTime_physical q γ w S` (`hqs`, `hδ`, `S ≠ 0`; note
`additiveAction q γ w = w + γ log (w/q)`), the time is `w/q`, so the coefficient
`boundedActionForcingCoefficient = (S/q) / (w/q + γ/q) = S / (w + γ)` (`w + γ > 0` as `|γ| < q/4 ≤ w/4`).
The ordinary block and the state of the source argument are `ω` and `v` (`slowActionOrdinary`,
`slowActionState`, `stableSlowArgument`, `slowActionParameter`, `Fin.append_left/right`). Profiles,
by `Fin.lastCases` on `Fin (N.profiles.count + 1)` (compare with `mkArg` and `Fin.snoc`): the last
exponent is `-1 ≤ 0`, the amplitude `γ/q`, and `boundedActionStartProfile_physical` gives
`(γ/q) (w/q)^(-1) = γ/w` (`Real.rpow_neg_one`). For `j = castSucc jj` the exponent
`e = r_jj/λ` is nonzero (`nonzeroSlow`), so `e ≤ 0 ↔ (e : ℚ) < 0` and the branch of `ampAt` matches:
if `e < 0`, `yAt tq jj * (w/q)^e = yAt s jj` (`SimpleNonzeroForm.yAt_ratio … hs hq`); otherwise
`boundedActionEndProfile_physical` gives `(w/(q+S))^e = (w/Q)^e` and
`yAt tp jj * (Q/p)^e * (w/Q)^e = yAt tp jj * (w/p)^e = yAt s jj` (`Real.mul_rpow`, positivity of
`Q, p, w`; `yAt_ratio … hs hp`). -/
/-- Along a bounded-ratio passage of a branch, the real stable forcing of the
parameters of the passage at the stable time of a point is the oriented
coefficient `S / (w + γ)` times the additive remainder at that point. -/
theorem st_forcing_actual (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (rev : Bool)
    (V : PolynomialVectorField) (curve : ℝ → Plane) {tq tp s u v : ℝ}
    (hq : Fin.append (A.parameter V) (planeCoordinates (curve tq)) ∈ Fm.supp)
    (hp : Fin.append (A.parameter V) (planeCoordinates (curve tp)) ∈ Fm.supp)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ Fm.supp)
    (hlt : Fm.actionAt V curve tq < Fm.actionAt V curve tp)
    (hqs : Fm.actionAt V curve tq ≤ Fm.actionAt V curve s)
    (hδ : |Fm.gammaAt V curve tq / Fm.actionAt V curve tq| < 1 / 4)
    (hS : Fm.actionAt V curve tq < Fm.outerAt V curve tq tp)
    (hu : actionClock rev u =
      (additiveAction (Fm.actionAt V curve tq) (Fm.gammaAt V curve tq) (Fm.actionAt V curve s) -
        Fm.actionAt V curve tq) / (Fm.outerAt V curve tq tp - Fm.actionAt V curve tq)) :
    slowRealActionForcing rev (nzExp N hlam) Fm.remA
      (stableSlowArgument (slowActionParameter (N.factor.ordinary (A.parameter V))
        (Fm.ampAt V curve tq tp) (Fm.gammaAt V curve tq / Fm.actionAt V curve tq)
        ((Fm.outerAt V curve tq tp - Fm.actionAt V curve tq) / Fm.actionAt V curve tq)) u v) =
      actionOrientation rev * ((Fm.outerAt V curve tq tp - Fm.actionAt V curve tq) /
        (Fm.actionAt V curve s + Fm.gammaAt V curve tq)) *
      Fm.remA.realValue (mkArg (N.factor.ordinary (A.parameter V))
        (Fin.snoc (Fm.yAt V curve s) (Fm.gammaAt V curve tq / Fm.actionAt V curve s)) v) := by
  have _ := hlt
  set q := Fm.actionAt V curve tq with hqdef
  set w := Fm.actionAt V curve s with hwdef
  set gamma := Fm.gammaAt V curve tq with hgamdef
  set Q := Fm.outerAt V curve tq tp with hQdef
  set S := Q - q with hSdef
  set omega := N.factor.ordinary (A.parameter V) with homegadef
  set chi := Fm.ampAt V curve tq tp with hchidef
  have hq0 : 0 < q := by
    rw [hqdef]
    exact Fm.actionAt_pos V curve hq
  have hw0 : 0 < w := by
    rw [hwdef]
    exact Fm.actionAt_pos V curve hs
  have hS0 : 0 < S := by
    rw [hSdef]
    exact sub_pos.mpr hS
  have hQ0 : 0 < Q := hq0.trans hS
  have hsum : 0 < w + gamma := by
    have hd' : |gamma| / q < 1 / 4 := by
      simpa only [abs_div, abs_of_pos hq0] using hδ
    have hgabs : |gamma| < (1 / 4) * q := (div_lt_iff₀ hq0).mp hd'
    have hle : (1 / 4) * q ≤ (1 / 4) * w :=
      mul_le_mul_of_nonneg_left hqs (by norm_num)
    linarith [neg_abs_le gamma, hgabs, hle, hw0]
  set x := stableSlowArgument (slowActionParameter omega chi (gamma / q) (S / q)) u v with hx
  have harg0 : slowRealActionArgument rev x = ((gamma / q, S / q), actionClock rev u) := by
    simp [hx, slowRealActionArgument, stableSlowArgument, slowActionParameter,
      slowActionControl, slowActionTime]
  have harg : slowRealActionArgument rev x =
      ((gamma / q, S / q), (additiveAction q gamma w - q) / S) := by
    rw [harg0, hu]
  have hord : slowActionOrdinary x = omega := by
    ext j
    simp [hx, slowActionOrdinary, stableSlowArgument, slowActionParameter]
  have hstate : slowActionState x = v := by
    simp [hx, slowActionState, stableSlowArgument]
  have hamp : slowActionAmplitude x = chi := by
    ext j
    simp [hx, slowActionAmplitude, stableSlowArgument, slowActionParameter]
  have hstart (e : ℝ) : boundedActionStartProfile e (slowRealActionArgument rev x) =
      (w / q) ^ e := by
    rw [harg]
    exact boundedActionStartProfile_physical q gamma w S e hq0 hqs hδ hS0.ne'
  have hend (e : ℝ) : boundedActionEndProfile e (slowRealActionArgument rev x) =
      (w / (q + S)) ^ e := by
    rw [harg]
    exact boundedActionEndProfile_physical q gamma w S e hq0 hqs hδ hS0
  have hQS : q + S = Q := by
    rw [hSdef]
    ring
  have hprof : slowRealActionProfiles rev (nzExp N hlam) x =
      slowProfiles (nonzeroSlow N hlam) q Q w chi := by
    ext j
    have hampj : slowActionAmplitude x j = chi j := congr_fun hamp j
    have hnz : (nonzeroSlow N hlam).exponent j ≠ 0 := (nonzeroSlow N hlam).nonzero j
    unfold slowRealActionProfiles slowProfiles nzExp
    rw [hampj]
    by_cases hsign : ((nonzeroSlow N hlam).exponent j : ℝ) ≤ 0
    · rw [ite_eq_left hsign]
      have hrat : (nonzeroSlow N hlam).exponent j < 0 := by
        by_contra hge
        have hge' : 0 ≤ (nonzeroSlow N hlam).exponent j := not_lt.mp hge
        have hpos : 0 < (nonzeroSlow N hlam).exponent j := lt_of_le_of_ne hge' (Ne.symm hnz)
        have hposR : (0 : ℝ) < ((nonzeroSlow N hlam).exponent j : ℝ) := by exact_mod_cast hpos
        exact not_le.mpr hposR hsign
      rw [ite_eq_left hrat, hstart ((nonzeroSlow N hlam).exponent j : ℝ)]
      rfl
    · rw [ite_eq_right hsign]
      have hrat : ¬ (nonzeroSlow N hlam).exponent j < 0 := by
        intro hlt
        have hltR : ((nonzeroSlow N hlam).exponent j : ℝ) < 0 := by exact_mod_cast hlt
        exact hsign hltR.le
      rw [ite_eq_right hrat, hend ((nonzeroSlow N hlam).exponent j : ℝ), hQS]
      rfl
  have hslow : slowProfiles (nonzeroSlow N hlam) q Q w chi =
      Fin.snoc (Fm.yAt V curve s) (gamma / w) := by
    have hQpos : 0 < Fm.outerAt V curve tq tp := by
      rw [← hQdef]
      exact hQ0
    have h := Fm.slowProfiles_at hlam V curve hq hp hs hQpos
    rw [← hqdef, ← hQdef, ← hwdef, ← hchidef, ← hgamdef] at h
    exact h
  have hprofiles : slowRealActionProfiles rev (nzExp N hlam) x =
      Fin.snoc (Fm.yAt V curve s) (gamma / w) := hprof.trans hslow
  have hsrc : slowRealSourceArgument rev (nzExp N hlam) x =
      mkArg omega (Fin.snoc (Fm.yAt V curve s) (gamma / w)) v := by
    ext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun t => ?_) (fun t => ?_) k
      · simp only [slowRealSourceArgument, mkArg, Fin.append_left]
        exact congr_fun hord t
      · simp only [slowRealSourceArgument, mkArg, Fin.append_left, Fin.append_right]
        exact congr_fun hprofiles t
    · simp only [slowRealSourceArgument, mkArg, Fin.append_right]
      exact hstate
  have hcoeff : boundedActionForcingCoefficient (slowRealActionArgument rev x) =
      S / (w + gamma) := by
    rw [harg]
    unfold boundedActionForcingCoefficient
    rw [boundedActionTime_physical q gamma w S hq0 hqs hδ hS0.ne']
    have hden : w / q + gamma / q = (w + gamma) / q := by ring
    rw [hden]
    field_simp [hq0.ne', hsum.ne']
  unfold slowRealActionForcing
  rw [hcoeff, hsrc]

end Hilbert16.BoxKernels
