import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentEvaluation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.BoundaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockBranch
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ProfileScalarExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SegmentArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.StateArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Finite independent arguments of the multiplicative central source

The scaled clocks and every signed amplitude are kept explicitly. Decay
uses the independent cut coordinates, and the incoming state is separate.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def largeInnerCentralSlow (c : ℝ) (i : Fin S.slow.count) : CallFreeTerminalExpression (a + 8) :=
  .mul (largeInnerOldCoordinate (slowMap C) i)
    (.constant (if S.slow.exponent i < 0 then c ^ (S.slow.exponent i : ℝ) else c ^ (-(S.slow.exponent i : ℝ))))

def largeInnerCentralLeft (c T : ℝ) (i : Fin S.left.count) : CallFreeTerminalExpression (a + 8) :=
  .mul (.mul (largeInnerOldCoordinate (leftMap C) i) (.constant (c ^ (S.leftPower i : ℝ))))
    (largeInnerDecayExpression C T 2 (-(S.left.weight i : ℝ)))

def largeInnerCentralRight (c T : ℝ) (i : Fin S.right.count) : CallFreeTerminalExpression (a + 8) :=
  .mul (.mul (largeInnerOldCoordinate (rightMap C) i) (.constant (c ^ (-(S.rightPower i : ℝ)))))
    (largeInnerTailExpression C T 3 (-(S.right.weight i : ℝ)))

def largeInnerCentralArguments {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) (c T : ℝ) (v : TerminalExpression P) :
    Fin (bDim S) → TerminalExpression P :=
  Fin.append (fun _ : Fin 1 => liftCallFreeTerminal P slot
      (.mul (.constant c) (largeInnerClockOldExpression (innerMap C))))
    (Fin.append (fun _ : Fin 1 => liftCallFreeTerminal P slot
        (.mul (.constant c⁻¹) (largeInnerClockOldExpression (outerMap C))))
      (Fin.append (fun _ : Fin 1 => liftCallFreeTerminal P slot
          (.mul (.constant c⁻¹) (largeInnerClockOldExpression (deltaMap C))))
        (Fin.append (fun i => liftCallFreeTerminal P slot (largeInnerCentralSlow C c i))
          (Fin.append (fun i => liftCallFreeTerminal P slot (largeInnerCentralLeft C c T i))
            (Fin.append (fun i => liftCallFreeTerminal P slot (largeInnerCentralRight C c T i))
              (Fin.append (fun _ : Fin 1 => v)
                (fun i => liftCallFreeTerminal P slot (largeInnerOldCoordinate (parameterMap C) i))))))))

theorem largeInnerCentralSlow_value (c T : ℝ) (x : Space a) (i : Fin S.slow.count) :
    (largeInnerCentralSlow C c i).eval (largeInnerGraphLift C c T x) =
      multiplicativeSlow S.slow c (C.layout x).2.2.2.1 i := by
  simp only [largeInnerCentralSlow, TerminalExpression.eval, largeInnerOldCoordinate_eval,
    largeInnerGraphLift_first, multiplicativeSlow]
  rfl

theorem largeInnerCentralLeft_value (c T : ℝ) (x : Space a) (i : Fin S.left.count) :
    (largeInnerCentralLeft C c T i).eval (largeInnerGraphLift C c T x) =
      multiplicativeLeft S.left S.leftPower (C.layout x).1 (C.layout x).2.2.1 c
        (C.layout x).2.2.2.2.1 i := by
  simp only [largeInnerCentralLeft, TerminalExpression.eval, largeInnerOldCoordinate_eval,
    largeInnerGraphLift_first, largeInnerDecayExpression_value]
  rfl

theorem largeInnerCentralRight_value (c T : ℝ) (x : Space a) (i : Fin S.right.count) :
    (largeInnerCentralRight C c T i).eval (largeInnerGraphLift C c T x) =
      multiplicativeRight S.right S.rightPower (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c
        (C.layout x).2.2.2.2.2.1 i := by
  simp only [largeInnerCentralRight, TerminalExpression.eval, largeInnerOldCoordinate_eval,
    largeInnerGraphLift_first, largeInnerTailExpression_value, multiplicativeRight]
  change _ * _ * Real.exp (_ * (additiveBActionLength C x - largeInnerClockCuts C c x 1)) = _
  have he : additiveBActionLength C x - largeInnerClockCuts C c x 1 =
      (C.layout x).2.1 - (C.layout x).2.1 / c -
        (C.layout x).2.2.1 * (C.layout x).1 * Real.log c := by
    change ((C.layout x).2.1 - (C.layout x).1) -
      ((C.layout x).2.1 / c + (C.layout x).2.2.1 * (C.layout x).1 * Real.log c - (C.layout x).1) = _
    ring
  rw [he]
  rfl

theorem largeInnerCentralArguments_regular {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) (c T : ℝ) (v : TerminalExpression P)
    (z : Space D) (hv : v.RegularAt z) : ∀ i, (largeInnerCentralArguments C P slot c T v i).RegularAt z := by
  have hl (e : CallFreeTerminalExpression (a + 8)) (he : ∀ y, e.RegularAt y) :
      (liftCallFreeTerminal P slot e).RegularAt z := (liftCallFreeTerminal_regular _ _ _ _).mpr (he _)
  apply largeInnerExpressionsAppend_regular
  · exact fun _ => hl _ (fun _ => ⟨trivial, terminalLinearExpression_regular _ _⟩)
  · apply largeInnerExpressionsAppend_regular
    · exact fun _ => hl _ (fun _ => ⟨trivial, terminalLinearExpression_regular _ _⟩)
    · apply largeInnerExpressionsAppend_regular
      · exact fun _ => hl _ (fun _ => ⟨trivial, terminalLinearExpression_regular _ _⟩)
      · apply largeInnerExpressionsAppend_regular
        · exact fun _ => hl _ (fun _ => ⟨terminalLinearExpression_regular _ _, trivial⟩)
        · apply largeInnerExpressionsAppend_regular
          · exact fun _ => hl _ (fun _ => ⟨⟨terminalLinearExpression_regular _ _, trivial⟩, trivial⟩)
          · apply largeInnerExpressionsAppend_regular
            · exact fun _ => hl _ (fun _ => ⟨⟨terminalLinearExpression_regular _ _, trivial⟩, trivial⟩)
            · exact largeInnerExpressionsAppend_regular _ _ _ (fun _ => hv)
                (fun _ => hl _ (fun _ => terminalLinearExpression_regular _ _))

/-- The array recovers the full central tuple for any independent input
state expression in the enlarged ambient. -/
theorem largeInnerCentralArguments_value {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 8) ↪ Fin D) (c T : ℝ) (x : Space a) (v : TerminalExpression P)
    (z : Space D) (hz : (fun i => z (slot i)) = largeInnerGraphLift C c T x) :
    (fun i => (largeInnerCentralArguments C P slot c T v i).eval z) =
      multiplicativeStateArgument C c x (v.eval z) := by
  have hl (e : CallFreeTerminalExpression (a + 8)) :
      (liftCallFreeTerminal P slot e).eval z = e.eval (largeInnerGraphLift C c T x) := by
    rw [liftCallFreeTerminal_eval, hz]
  simp only [largeInnerCentralArguments, expression_append_eval, hl, largeInnerCentralSlow_value,
    largeInnerCentralLeft_value, largeInnerCentralRight_value, largeInnerClockOldExpression_eval,
    largeInnerOldCoordinate_eval, largeInnerGraphLift_first, TerminalExpression.eval]
  simp only [multiplicativeStateArgument, div_eq_mul_inv, mul_comm c⁻¹]
  rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
