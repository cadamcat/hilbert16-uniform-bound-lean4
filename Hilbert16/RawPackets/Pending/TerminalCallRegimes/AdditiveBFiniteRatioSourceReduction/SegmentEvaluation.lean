import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlFunctions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.CutCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.CutExponentials
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.CutProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ScalarExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.TerminalAnnuli.LayerCoordinates
/-! # Exact evaluation of the independent segment argument expressions

The identities hold on the original admitted open domain, with each
internal input identified as the original state before differentiation.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M)

theorem segmentLeftExpression_eval (T : ℝ) (j : Fin 3) (i : Fin S.left.count)
    {x : Space a} (hx : x ∈ K.domain) (hT : 0 ≤ T) (hL : 2 * T ≤ additiveBActionLength C x) :
    (segmentLeftExpression C δ M hδ hM T j i).eval x =
      additiveLeftProfiles S.left S.leftPower (C.layout x).1 (C.layout x).2.2.1
        (additiveBActionPoint C x (cutAction j.castSucc (additiveBActionLength C x) T))
        (C.layout x).2.2.2.2.1 i := by
  rw [cut_left_profile C hx T j.castSucc hT hL i]
  simp only [segmentLeftExpression, TerminalExpression.eval, linearCoordinate_eval,
    powerExpression_eval, leftExponential_eval]
  change _ * Real.rpow (_ / 1) _ * _ = _
  rw [div_one]
  rfl

theorem segmentRightExpression_eval (T : ℝ) (j : Fin 3) (i : Fin S.right.count)
    {x : Space a} (hx : x ∈ K.domain) (hT : 0 ≤ T) (hL : 2 * T ≤ additiveBActionLength C x) :
    (segmentRightExpression C δ M hδ hM T j i).eval x =
      additiveRightProfiles S.right S.rightPower (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1
        (additiveBActionPoint C x (cutAction j.succ (additiveBActionLength C x) T))
        (C.layout x).2.2.2.2.2.1 i := by
  rw [cut_right_profile C hx T j.succ hT hL i]
  simp only [segmentRightExpression, TerminalExpression.eval, linearCoordinate_eval,
    powerExpression_eval, rightExponential_eval]
  rfl

theorem segmentSlowExpression_eval (T : ℝ) (j : Fin 3) (i : Fin S.slow.count)
    {x : Space a} (hx : x ∈ K.domain) :
    (segmentSlowExpression C δ M hδ hM T j i).eval x =
      slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
        (additiveBActionPoint C x (cutAction (if S.slow.exponent i < 0 then j.castSucc else j.succ)
          (additiveBActionLength C x) T)) (C.layout x).2.2.2.1 i := by
  rw [cut_slow_profile C hx]
  simp only [segmentSlowExpression, TerminalExpression.eval, linearCoordinate_eval, powerExpression_eval]
  split_ifs <;> rfl

theorem segment_numerator (T : ℝ) (j : Fin 3) (x : Space a) :
    controlNumerator (if j = 1 then 2 else 1) (controlArguments C x T) =
      segmentLength j (additiveBActionLength C x) T / (C.layout x).1 := by
  fin_cases j <;> simp [controlNumerator, controlArguments, segmentLength, sub_div, mul_div_assoc]

theorem segmentParameterExpressions_eval (T : ℝ) (j : Fin 3)
    {x : Space a} (hx : x ∈ K.domain) (reference : ℝ) :
    (fun k => (segmentParameterExpressions C δ M hδ hM T j k).eval x) =
      (segmentLayout C x reference (cutAction j.castSucc (additiveBActionLength C x) T)
        (segmentLength j (additiveBActionLength C x) T)).2.2.2.2 := by
  let s := cutAction j.castSucc (additiveBActionLength C x) T
  let h := segmentLength j (additiveBActionLength C x) T
  ext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [segmentParameterExpressions, Fin.append_left]
      rw [segmentSlowExpression_eval C δ M hδ hM T j i hx]
      simp only [segmentLayout, normalCenter, Fin.append_left, segment_end]
      split_ifs <;> rfl
    · simp only [segmentParameterExpressions, Fin.append_left, Fin.append_right, linearCoordinate_eval,
        segmentLayout, normalCenter]
      rfl
  · simp only [segmentParameterExpressions, segmentLayout, normalCenter, Fin.append_right]
    fin_cases k
    · change (quotientExpression C δ M hδ hM T 0 j.castSucc.castSucc).eval x = _
      rw [quotientExpression_eval, cut_height_identity C hx]
      rfl
    · change (quotientExpression C δ M hδ hM T (if j = 1 then 2 else 1) j.castSucc.castSucc).eval x = _
      rw [quotientExpression_eval, segment_numerator, cut_height_identity C hx]
      exact div_div_div_cancel_right₀ (additiveB_admitted_action_ratio C hx).1.ne' _ _

theorem expression_append_eval {D calls m n : ℕ} {P : Fin calls → PrimitiveCall D}
    (f : Fin m → TerminalExpression P) (g : Fin n → TerminalExpression P) (x : Space D) :
    (fun j => (Fin.append f g j).eval x) =
      Fin.append (fun j => (f j).eval x) (fun j => (g j).eval x) := by
  ext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

theorem segmentFreeExpressions_eval (T reference : ℝ) (j : Fin 3) (v : CallFreeTerminalExpression a)
    {x : Space a} (hx : x ∈ K.domain) (hT : 0 ≤ T) (hL : 2 * T ≤ additiveBActionLength C x)
    (hv : v.eval x = additiveBActionState C x (cutAction j.castSucc (additiveBActionLength C x) T)) :
    (fun k => (segmentFreeExpressions C δ M hδ hM T reference j v k).eval x) =
      segmentPoint C x reference (cutAction j.castSucc (additiveBActionLength C x) T)
        (segmentLength j (additiveBActionLength C x) T) := by
  simp only [segmentFreeExpressions, expression_append_eval, segmentRateExpression_eval,
    segmentLeftExpression_eval C δ M hδ hM T j _ hx hT hL,
    segmentRightExpression_eval C δ M hδ hM T j _ hx hT hL,
    segmentParameterExpressions_eval C δ M hδ hM T j hx reference,
    TerminalExpression.eval, hv]
  simp only [segmentPoint, segmentLayout, segment_end, sub_eq_add_neg]
  rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
