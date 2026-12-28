import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActionLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlFunctions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Exact physical heights of fixed additive cuts

The outer action clock and the final physical height remain distinct.
Source: 10-terminal.tex:530–555; 11-counting.tex:734–750.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def cutAction (i : Fin 4) (L T : ℝ) : ℝ := ![0, T, L - T, L] i

theorem cutAction_nonneg (i : Fin 4) (L T : ℝ) (hT : 0 ≤ T) (hL : 2 * T ≤ L) :
    0 ≤ cutAction i L T := by
  fin_cases i <;> simp [cutAction] <;> linarith only [hT, hL]

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem cut_height_identity {x : Space a} (hx : x ∈ K.domain) (T : ℝ) (i : Fin 4) :
    controlBase i.castSucc (controlArguments C x T) =
      additiveBActionPoint C x (cutAction i (additiveBActionLength C x) T) / (C.layout x).1 := by
  have hq := (additiveB_admitted_action_ratio C hx).1
  fin_cases i
  · change 1 = additiveBActionPoint C x 0 / (C.layout x).1
    rw [action_point_zero C hx, div_self hq.ne']
  · exact (action_point_div_inner C hx T).symm
  · change boundedActionTime ((C.layout x).2.2.1,
      additiveBActionLength C x / (C.layout x).1 - T / (C.layout x).1) 1 = _
    rw [← sub_div]
    exact (action_point_div_inner C hx (additiveBActionLength C x - T)).symm
  · exact (action_point_div_inner C hx (additiveBActionLength C x)).symm

theorem outer_ratio_identity {x : Space a} (hx : x ∈ K.domain) (T : ℝ) :
    controlBase 4 (controlArguments C x T) = (C.layout x).2.1 / (C.layout x).1 := by
  have hq := (additiveB_admitted_action_ratio C hx).1
  change 1 + ((C.layout x).2.1 - (C.layout x).1) / (C.layout x).1 = _
  field_simp [hq.ne']
  ring

theorem cut_outer_ratio_identity {x : Space a} (hx : x ∈ K.domain) (T : ℝ) (i : Fin 4) :
    controlBase i.castSucc (controlArguments C x T) / controlBase 4 (controlArguments C x T) =
      additiveBActionPoint C x (cutAction i (additiveBActionLength C x) T) / (C.layout x).2.1 := by
  rw [cut_height_identity C hx, outer_ratio_identity C hx]
  exact div_div_div_cancel_right₀ (additiveB_admitted_action_ratio C hx).1.ne' _ _

end Hilbert16.RawPackets.AdditiveBActionNormalization
