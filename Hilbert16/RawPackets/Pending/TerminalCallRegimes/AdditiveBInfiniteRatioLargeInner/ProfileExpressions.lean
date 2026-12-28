import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.BoundaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockBranch
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ProfileScalarExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Full signed profiles as finite expressions at the five cuts

Both signs retain their original positive denominators. Every original
coefficient is an independent multiplier of the exact power and decay.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def largeInnerLeftExpression (c T : ℝ) (j : Fin 6) (i : Fin S.left.count) :
    CallFreeTerminalExpression (a + 8) :=
  .mul (.mul (largeInnerOldCoordinate (leftMap C) i) (largeInnerBoundaryPower c j 0 (S.leftPower i)))
    (largeInnerDecayExpression C T j (-(S.left.weight i : ℝ)))

def largeInnerRightExpression (c T : ℝ) (j : Fin 6) (i : Fin S.right.count) :
    CallFreeTerminalExpression (a + 8) :=
  .mul (.mul (largeInnerOldCoordinate (rightMap C) i) (largeInnerBoundaryPower c j 1 (S.rightPower i)))
    (largeInnerTailExpression C T j (-(S.right.weight i : ℝ)))

def largeInnerSlowExpression (c : ℝ) (j : Fin 5) (i : Fin S.slow.count) :
    CallFreeTerminalExpression (a + 8) :=
  .mul (largeInnerOldCoordinate (slowMap C) i)
    (largeInnerBoundaryPower c (if S.slow.exponent i < 0 then j.castSucc else j.succ)
      (if S.slow.exponent i < 0 then 0 else 1) (S.slow.exponent i))

theorem largeInnerBoundaryExpression_regular (T : ℝ) (j : Fin 6) (z : Space (a + 8)) :
    (largeInnerBoundaryExpression C T j).RegularAt z :=
  ⟨trivial, terminalLinearExpression_regular _ _⟩

theorem largeInnerLengthExpression_regular (T : ℝ) (j : Fin 5) (z : Space (a + 8)) :
    (largeInnerLengthExpression C T j).RegularAt z :=
  ⟨largeInnerBoundaryExpression_regular C T _ z, trivial, largeInnerBoundaryExpression_regular C T _ z⟩

theorem largeInnerLeftExpression_regular (c T : ℝ) (j : Fin 6) (i : Fin S.left.count)
    (z : Space (a + 8)) : (largeInnerLeftExpression C c T j i).RegularAt z :=
  ⟨⟨terminalLinearExpression_regular _ _, trivial⟩, trivial⟩

theorem largeInnerRightExpression_regular (c T : ℝ) (j : Fin 6) (i : Fin S.right.count)
    (z : Space (a + 8)) : (largeInnerRightExpression C c T j i).RegularAt z :=
  ⟨⟨terminalLinearExpression_regular _ _, trivial⟩, trivial⟩

theorem largeInnerSlowExpression_regular (c : ℝ) (j : Fin 5) (i : Fin S.slow.count)
    (z : Space (a + 8)) : (largeInnerSlowExpression C c j i).RegularAt z :=
  ⟨terminalLinearExpression_regular _ _, trivial⟩

theorem largeInnerBoundary_action_value {c T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (j : Fin 6) :
    action (C.layout x).1 (C.layout x).2.2.1
      (additiveBActionPoint C x (largeInnerBoundary C c T x j)) =
        (C.layout x).1 + largeInnerBoundary C c T x j :=
  (additiveB_action_point_spec _ _ _ (additiveB_admitted_action_ratio C hx.1).1
    (additiveB_admitted_action_ratio C hx.1).2.1 (largeInnerBoundary_nonneg C hT hx j)).2

theorem largeInnerLeftExpression_value {c T : ℝ} (hc : 1 < c) (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (j : Fin 6) (i : Fin S.left.count) :
    (largeInnerLeftExpression C c T j i).eval (largeInnerGraphLift C c T x) =
      additiveLeftProfiles S.left S.leftPower (C.layout x).1 (C.layout x).2.2.1
        (additiveBActionPoint C x (largeInnerBoundary C c T x j)) (C.layout x).2.2.2.2.1 i := by
  simp only [largeInnerLeftExpression, TerminalExpression.eval, largeInnerOldCoordinate_eval,
    largeInnerGraphLift_first, largeInnerBoundaryPower_value C hc hT hx, largeInnerDecayExpression_value]
  unfold additiveLeftProfiles
  rw [largeInnerBoundary_action_value C hT hx]
  change _ * Real.rpow (_ / (C.layout x).1) _ * _ = _
  simp only [add_sub_cancel_left]
  rfl

theorem largeInnerRightExpression_value {c T : ℝ} (hc : 1 < c) (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (j : Fin 6) (i : Fin S.right.count) :
    (largeInnerRightExpression C c T j i).eval (largeInnerGraphLift C c T x) =
      additiveRightProfiles S.right S.rightPower (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1
        (additiveBActionPoint C x (largeInnerBoundary C c T x j)) (C.layout x).2.2.2.2.2.1 i := by
  simp only [largeInnerRightExpression, TerminalExpression.eval, largeInnerOldCoordinate_eval,
    largeInnerGraphLift_first, largeInnerBoundaryPower_value C hc hT hx, largeInnerTailExpression_value]
  unfold additiveRightProfiles
  rw [largeInnerBoundary_action_value C hT hx]
  change _ * Real.rpow (_ / (C.layout x).2.1) _ * Real.exp (_ * (additiveBActionLength C x - _)) = _
  have he : additiveBActionLength C x - largeInnerBoundary C c T x j =
      (C.layout x).2.1 - ((C.layout x).1 + largeInnerBoundary C c T x j) := by
    unfold additiveBActionLength
    ring
  rw [he]
  rfl

theorem largeInnerSlowExpression_value {c T : ℝ} (hc : 1 < c) (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (j : Fin 5) (i : Fin S.slow.count) :
    (largeInnerSlowExpression C c j i).eval (largeInnerGraphLift C c T x) =
      if S.slow.exponent i < 0 then
        slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
          (additiveBActionPoint C x (largeInnerBoundary C c T x j.castSucc)) (C.layout x).2.2.2.1 i
      else slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
        (additiveBActionPoint C x (largeInnerBoundary C c T x j.succ)) (C.layout x).2.2.2.1 i := by
  simp only [largeInnerSlowExpression, TerminalExpression.eval, largeInnerOldCoordinate_eval,
    largeInnerGraphLift_first, largeInnerBoundaryPower_value C hc hT hx]
  by_cases hi : S.slow.exponent i < 0
  · simp only [if_pos hi, slowProfiles, largeInnerLogValues]
    rfl
  · simp only [if_neg hi, slowProfiles, largeInnerLogValues]
    rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
