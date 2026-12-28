import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentEvaluation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.BoundaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ProfileExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ProfileScalarExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.StateArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.LayerCoordinates
/-! # Independent finite argument arrays for each original piece

The incoming state remains a separate expression in any larger ambient.
All local controls, signed profiles and ordinary parameters are retained.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli

theorem largeInnerExpressionsAppend_regular {D calls m n : ℕ} {P : Fin calls → PrimitiveCall D}
    (f : Fin m → TerminalExpression P) (g : Fin n → TerminalExpression P) (z : Space D)
    (hf : ∀ j, (f j).RegularAt z) (hg : ∀ j, (g j).RegularAt z) :
    ∀ j, (Fin.append f g j).RegularAt z := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left] using hf i
  · simpa only [Fin.append_right] using hg i

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def largeInnerDeltaExpression (c : ℝ) (j : Fin 6) : CallFreeTerminalExpression (a + 8) :=
  .mul (.mul (largeInnerClockOldExpression (deltaMap C)) (largeInnerClockOldExpression (innerMap C)))
    (largeInnerBoundaryReciprocal c j)

def largeInnerRatioExpression (c T : ℝ) (j : Fin 5) : CallFreeTerminalExpression (a + 8) :=
  .mul (largeInnerLengthExpression C T j) (largeInnerBoundaryReciprocal c j.castSucc)

def largeInnerParameterExpressions (c T : ℝ) (j : Fin 5) :
    Fin (parameterCount S) → CallFreeTerminalExpression (a + 8) :=
  Fin.append (Fin.append (largeInnerSlowExpression C c j) (largeInnerOldCoordinate (parameterMap C)))
    ![largeInnerDeltaExpression C c j.castSucc, largeInnerRatioExpression C c T j]

def largeInnerSegmentArguments {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) (c T reference : ℝ) (j : Fin 5)
    (v : TerminalExpression P) : Fin (segmentCount S) → TerminalExpression P :=
  Fin.append (fun _ : Fin 1 => liftCallFreeTerminal P slot (largeInnerLengthExpression C T j))
    (Fin.append (fun i => liftCallFreeTerminal P slot (largeInnerLeftExpression C c T j.castSucc i))
      (Fin.append (fun i => liftCallFreeTerminal P slot (largeInnerRightExpression C c T j.succ i))
        (Fin.append (fun _ : Fin 1 => .add v (.constant (-reference)))
          (fun i => liftCallFreeTerminal P slot (largeInnerParameterExpressions C c T j i)))))

theorem largeInnerDeltaExpression_value {c T : ℝ} (hc : 1 < c) (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (j : Fin 6) :
    (largeInnerDeltaExpression C c j).eval (largeInnerGraphLift C c T x) =
      (C.layout x).2.2.1 / (additiveBActionPoint C x (largeInnerBoundary C c T x j) / (C.layout x).1) := by
  simp only [largeInnerDeltaExpression, TerminalExpression.eval, largeInnerClockOldExpression_eval,
    largeInnerGraphLift_first, largeInnerBoundaryReciprocal_value C hc hT hx]
  change (C.layout x).2.2.1 * (C.layout x).1 * _ = _
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem largeInnerRatioExpression_value {c T : ℝ} (hc : 1 < c) (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (j : Fin 5) :
    (largeInnerRatioExpression C c T j).eval (largeInnerGraphLift C c T x) =
      largeInnerPieceLength C c T x j / additiveBActionPoint C x (largeInnerBoundary C c T x j.castSucc) := by
  simp only [largeInnerRatioExpression, TerminalExpression.eval, largeInnerLengthExpression_value,
    largeInnerBoundaryReciprocal_value C hc hT hx, div_eq_mul_inv]

theorem largeInnerParameterExpressions_regular (c T : ℝ) (j : Fin 5) (z : Space (a + 8)) :
    ∀ i, (largeInnerParameterExpressions C c T j i).RegularAt z := by
  apply largeInnerExpressionsAppend_regular
  · exact largeInnerExpressionsAppend_regular _ _ _ (fun i => largeInnerSlowExpression_regular C c j i z)
      (fun _ => terminalLinearExpression_regular _ _)
  · intro i
    fin_cases i
    · exact ⟨⟨terminalLinearExpression_regular _ _, terminalLinearExpression_regular _ _⟩, trivial⟩
    · exact ⟨largeInnerLengthExpression_regular C T j z, trivial⟩

theorem largeInnerSegmentArguments_regular {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) (c T reference : ℝ) (j : Fin 5) (v : TerminalExpression P)
    (z : Space D) (hv : v.RegularAt z) : ∀ i, (largeInnerSegmentArguments C P slot c T reference j v i).RegularAt z := by
  have hl (e : CallFreeTerminalExpression (a + 8)) (he : ∀ y, e.RegularAt y) :
      (liftCallFreeTerminal P slot e).RegularAt z := (liftCallFreeTerminal_regular _ _ _ _).mpr (he _)
  apply largeInnerExpressionsAppend_regular
  · exact fun _ => hl _ (largeInnerLengthExpression_regular C T j)
  · apply largeInnerExpressionsAppend_regular
    · exact fun i => hl _ (largeInnerLeftExpression_regular C c T j.castSucc i)
    · apply largeInnerExpressionsAppend_regular
      · exact fun i => hl _ (largeInnerRightExpression_regular C c T j.succ i)
      · exact largeInnerExpressionsAppend_regular _ _ _ (fun _ => ⟨hv, trivial⟩)
          (fun i => hl _ (fun y => largeInnerParameterExpressions_regular C c T j y i))

theorem largeInnerParameterExpressions_value {c T : ℝ} (hc : 1 < c) (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (j : Fin 5) :
    (fun i => (largeInnerParameterExpressions C c T j i).eval (largeInnerGraphLift C c T x)) =
      normalCenter S
        (fun i => if S.slow.exponent i < 0 then
          slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
            (additiveBActionPoint C x (largeInnerBoundary C c T x j.castSucc)) (C.layout x).2.2.2.1 i
        else slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
          (additiveBActionPoint C x (largeInnerBoundary C c T x j.succ)) (C.layout x).2.2.2.1 i)
        (C.layout x).2.2.2.2.2.2.2
        ((C.layout x).2.2.1 / (additiveBActionPoint C x (largeInnerBoundary C c T x j.castSucc) / (C.layout x).1))
        (largeInnerPieceLength C c T x j / additiveBActionPoint C x (largeInnerBoundary C c T x j.castSucc)) := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [largeInnerParameterExpressions, Fin.append_left, normalCenter]
      exact largeInnerSlowExpression_value C hc hT hx j i
    · simp only [largeInnerParameterExpressions, Fin.append_left, Fin.append_right, normalCenter,
        largeInnerOldCoordinate_eval, largeInnerGraphLift_first]
      rfl
  · simp only [largeInnerParameterExpressions, normalCenter, Fin.append_right]
    fin_cases i
    · exact largeInnerDeltaExpression_value C hc hT hx j.castSucc
    · exact largeInnerRatioExpression_value C hc hT hx j

/-- Evaluation retains a completely independent incoming state, before
the preceding passage output is substituted. -/
theorem largeInnerSegmentArguments_value {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) {c T : ℝ} (hc : 1 < c) (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (reference : ℝ) (j : Fin 5)
    (v : TerminalExpression P) (z : Space D)
    (hz : (fun i => z (slot i)) = largeInnerGraphLift C c T x) :
    (fun i => (largeInnerSegmentArguments C P slot c T reference j v i).eval z) =
      segmentStatePoint C x reference (largeInnerBoundary C c T x j.castSucc)
        (largeInnerPieceLength C c T x j) (v.eval z) := by
  have hl (e : CallFreeTerminalExpression (a + 8)) :
      (liftCallFreeTerminal P slot e).eval z = e.eval (largeInnerGraphLift C c T x) := by
    rw [liftCallFreeTerminal_eval, hz]
  simp only [largeInnerSegmentArguments, expression_append_eval, hl, largeInnerLengthExpression_value,
    largeInnerLeftExpression_value C hc hT hx, largeInnerRightExpression_value C hc hT hx,
    largeInnerParameterExpressions_value C hc hT hx, TerminalExpression.eval]
  simp only [segmentStatePoint, largeInnerBoundary_end, sub_eq_add_neg]
  rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
