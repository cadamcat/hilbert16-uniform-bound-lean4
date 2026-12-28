import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlFunctions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.CutCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Signed original profiles at the fixed action cuts

Every physical power is exact. Fast factors are affine exponentials of the
old clocks; positive slow powers keep the original outer action clock.
Source: 10-terminal.tex:530–555,890–945; 11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem cut_action_identity {x : Space a} (hx : x ∈ K.domain) (T : ℝ) (i : Fin 4)
    (hT : 0 ≤ T) (hL : 2 * T ≤ additiveBActionLength C x) :
    action (C.layout x).1 (C.layout x).2.2.1
        (additiveBActionPoint C x (cutAction i (additiveBActionLength C x) T)) =
      (C.layout x).1 + cutAction i (additiveBActionLength C x) T := by
  have hm := additiveB_admitted_action_ratio C hx
  exact (additiveB_action_point_spec _ _ _ hm.1 hm.2.1 (cutAction_nonneg i _ T hT hL)).2

theorem cut_left_profile {x : Space a} (hx : x ∈ K.domain) (T : ℝ) (i : Fin 4)
    (hT : 0 ≤ T) (hL : 2 * T ≤ additiveBActionLength C x) (j : Fin S.left.count) :
    additiveLeftProfiles S.left S.leftPower (C.layout x).1 (C.layout x).2.2.1
        (additiveBActionPoint C x (cutAction i (additiveBActionLength C x) T)) (C.layout x).2.2.2.2.1 j =
      (C.layout x).2.2.2.2.1 j *
        Real.rpow (controlBase i.castSucc (controlArguments C x T)) (S.leftPower j : ℝ) *
          Real.exp (-(S.left.weight j : ℝ) * cutAction i (additiveBActionLength C x) T) := by
  unfold additiveLeftProfiles
  rw [cut_action_identity C hx T i hT hL, add_sub_cancel_left, cut_height_identity C hx T i]

theorem cut_right_profile {x : Space a} (hx : x ∈ K.domain) (T : ℝ) (i : Fin 4)
    (hT : 0 ≤ T) (hL : 2 * T ≤ additiveBActionLength C x) (j : Fin S.right.count) :
    additiveRightProfiles S.right S.rightPower (C.layout x).1 (C.layout x).2.1
        (C.layout x).2.2.1 (additiveBActionPoint C x (cutAction i (additiveBActionLength C x) T))
        (C.layout x).2.2.2.2.2.1 j =
      (C.layout x).2.2.2.2.2.1 j * Real.rpow
        (controlBase i.castSucc (controlArguments C x T) / controlBase 4 (controlArguments C x T))
        (S.rightPower j : ℝ) * Real.exp (-(S.right.weight j : ℝ) *
          (additiveBActionLength C x - cutAction i (additiveBActionLength C x) T)) := by
  unfold additiveRightProfiles
  rw [cut_action_identity C hx T i hT hL, cut_outer_ratio_identity C hx T i]
  congr 2
  congr 1
  unfold additiveBActionLength
  ring

theorem cut_slow_profile {x : Space a} (hx : x ∈ K.domain) (T : ℝ) (i : Fin 4)
    (j : Fin S.slow.count) :
    slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
        (additiveBActionPoint C x (cutAction i (additiveBActionLength C x) T)) (C.layout x).2.2.2.1 j =
      (C.layout x).2.2.2.1 j * Real.rpow
        (controlBase i.castSucc (controlArguments C x T) /
          controlBase (if S.slow.exponent j < 0 then 0 else 4) (controlArguments C x T))
        (S.slow.exponent j : ℝ) := by
  unfold slowProfiles
  apply congrArg (fun v : ℝ => (C.layout x).2.2.2.1 j * Real.rpow v (S.slow.exponent j : ℝ))
  split_ifs
  · change _ = controlBase i.castSucc (controlArguments C x T) / 1
    rw [div_one]
    rw [cut_height_identity C hx T i]
  · rw [cut_outer_ratio_identity C hx T i]

end Hilbert16.RawPackets.AdditiveBActionNormalization
