import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogClockValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogScalarExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Exact signed profiles as finite expressions at every fixed cut

Both signs of the slow and fast rational powers retain their original
denominators. All old coefficients remain independent multipliers.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem original_action_point_value {x : Space a} (hx : x ∈ K.domain) {u : ℝ} (hu : 0 ≤ u) :
    action (C.layout x).1 (C.layout x).2.2.1 (additiveBActionPoint C x u) = (C.layout x).1 + u :=
  (additiveB_action_point_spec _ _ u (additiveB_admitted_action_ratio C hx).1
    (additiveB_admitted_action_ratio C hx).2.1 hu).2

def subdivisionLeftExpression (k : ℕ) (T : ℝ) (j : Fin 5) (i : Fin S.left.count) :
    CallFreeTerminalExpression (a + 7) :=
  .mul (.mul (cutLogOldCoordinate (leftMap C) i)
    (cutLogPowerExpression (subdivisionClock j) 0 (S.leftPower i)))
    (subdivisionDecayExpression C k T j (-(S.left.weight i : ℝ)))

def subdivisionRightExpression (k : ℕ) (T : ℝ) (j : Fin 5) (i : Fin S.right.count) :
    CallFreeTerminalExpression (a + 7) :=
  .mul (.mul (cutLogOldCoordinate (rightMap C) i)
    (cutLogPowerExpression (subdivisionClock j) 1 (S.rightPower i)))
    (subdivisionTailExpression C k T j (-(S.right.weight i : ℝ)))

def subdivisionSlowExpression (k : ℕ) (T : ℝ) (j : Fin 4) (i : Fin S.slow.count) :
    CallFreeTerminalExpression (a + 7) :=
  .mul (cutLogOldCoordinate (slowMap C) i)
    (cutLogPowerExpression
      (subdivisionClock (if S.slow.exponent i < 0 then j.castSucc else j.succ))
      (if S.slow.exponent i < 0 then 0 else 1) (S.slow.exponent i))

theorem subdivisionLeftExpression_regular (k : ℕ) (T : ℝ) (j : Fin 5) (i : Fin S.left.count)
    (z : Space (a + 7)) : (subdivisionLeftExpression C k T j i).RegularAt z :=
  ⟨⟨cutLogOldCoordinate_regular _ _ _, trivial⟩, trivial⟩

theorem subdivisionRightExpression_regular (k : ℕ) (T : ℝ) (j : Fin 5) (i : Fin S.right.count)
    (z : Space (a + 7)) : (subdivisionRightExpression C k T j i).RegularAt z :=
  ⟨⟨cutLogOldCoordinate_regular _ _ _, trivial⟩, trivial⟩

theorem subdivisionSlowExpression_regular (k : ℕ) (T : ℝ) (j : Fin 4) (i : Fin S.slow.count)
    (z : Space (a + 7)) : (subdivisionSlowExpression C k T j i).RegularAt z :=
  ⟨cutLogOldCoordinate_regular _ _ _, trivial⟩

theorem subdivisionLeftExpression_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (j : Fin 5) (i : Fin S.left.count) :
    (subdivisionLeftExpression C k T j i).eval (cutLogLift C k T x) =
      additiveLeftProfiles S.left S.leftPower (C.layout x).1 (C.layout x).2.2.1
        (additiveBActionPoint C x (subdivisionAction k T (additiveBActionLength C x) j))
        (C.layout x).2.2.2.2.1 i := by
  simp only [subdivisionLeftExpression, TerminalExpression.eval, cutLogOldCoordinate_eval,
    cutLogLift_first, cutLogPowerExpression_value C hT hx, subdivisionDecayExpression_value,
    subdivisionClock_value C hx.1]
  unfold additiveLeftProfiles
  rw [original_action_point_value C hx.1 (subdivisionAction_nonneg C hT hx j)]
  change _ * Real.rpow (_ / (C.layout x).1) _ * _ = _
  simp only [add_sub_cancel_left]
  rfl

theorem subdivisionRightExpression_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (j : Fin 5) (i : Fin S.right.count) :
    (subdivisionRightExpression C k T j i).eval (cutLogLift C k T x) =
      additiveRightProfiles S.right S.rightPower (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1
        (additiveBActionPoint C x (subdivisionAction k T (additiveBActionLength C x) j))
        (C.layout x).2.2.2.2.2.1 i := by
  simp only [subdivisionRightExpression, TerminalExpression.eval, cutLogOldCoordinate_eval,
    cutLogLift_first, cutLogPowerExpression_value C hT hx, subdivisionTailExpression_value,
    subdivisionClock_value C hx.1]
  unfold additiveRightProfiles
  rw [original_action_point_value C hx.1 (subdivisionAction_nonneg C hT hx j)]
  change _ * Real.rpow (_ / (C.layout x).2.1) _ * Real.exp (_ * (additiveBActionLength C x - _)) = _
  have he : additiveBActionLength C x - subdivisionAction k T (additiveBActionLength C x) j =
      (C.layout x).2.1 - ((C.layout x).1 + subdivisionAction k T (additiveBActionLength C x) j) := by
    unfold additiveBActionLength
    ring
  rw [he]
  rfl

theorem subdivisionSlowExpression_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (j : Fin 4) (i : Fin S.slow.count) :
    (subdivisionSlowExpression C k T j i).eval (cutLogLift C k T x) =
      if S.slow.exponent i < 0 then
        slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
          (additiveBActionPoint C x (subdivisionAction k T (additiveBActionLength C x) j.castSucc))
          (C.layout x).2.2.2.1 i
      else slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
          (additiveBActionPoint C x (subdivisionAction k T (additiveBActionLength C x) j.succ))
          (C.layout x).2.2.2.1 i := by
  simp only [subdivisionSlowExpression, TerminalExpression.eval, cutLogOldCoordinate_eval,
    cutLogLift_first, cutLogPowerExpression_value C hT hx]
  by_cases hi : S.slow.exponent i < 0
  · simp only [if_pos hi, slowProfiles, subdivisionClock_value C hx.1]
    rfl
  · simp only [if_neg hi, slowProfiles, subdivisionClock_value C hx.1]
    rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
