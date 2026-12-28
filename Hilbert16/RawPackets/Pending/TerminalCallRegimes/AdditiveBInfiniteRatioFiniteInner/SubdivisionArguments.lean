import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogClockValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogScalarExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Full independent argument expressions for the four action pieces

The incoming state remains an independent expression. The same finite
arrays keep all local clocks, signed amplitudes and ordinary controls.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli

theorem expression_append_regular {D calls m n : ℕ} {P : Fin calls → PrimitiveCall D}
    (f : Fin m → TerminalExpression P) (g : Fin n → TerminalExpression P) (z : Space D)
    (hf : ∀ j, (f j).RegularAt z) (hg : ∀ j, (g j).RegularAt z) :
    ∀ j, (Fin.append f g j).RegularAt z := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa only [Fin.append_left] using hf j
  · simpa only [Fin.append_right] using hg j

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def subdivisionDeltaExpression (j : Fin 5) : CallFreeTerminalExpression (a + 7) :=
  .mul (.mul (cutLogOldExpression (deltaMap C)) (cutLogOldExpression (innerMap C)))
    (cutLogReciprocalExpression (subdivisionClock j))

def subdivisionRatioExpression (k : ℕ) (T : ℝ) (j : Fin 4) : CallFreeTerminalExpression (a + 7) :=
  .mul (subdivisionLengthExpression C k T j) (cutLogReciprocalExpression (subdivisionClock j.castSucc))

def subdivisionParameterExpressions (k : ℕ) (T : ℝ) (j : Fin 4) :
    Fin (parameterCount S) → CallFreeTerminalExpression (a + 7) :=
  Fin.append (Fin.append (subdivisionSlowExpression C k T j) (cutLogOldCoordinate (parameterMap C)))
    ![subdivisionDeltaExpression C j.castSucc, subdivisionRatioExpression C k T j]

def subdivisionArgumentExpressions {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 7) ↪ Fin D) (k : ℕ) (T reference : ℝ) (j : Fin 4)
    (v : TerminalExpression P) : Fin (segmentCount S) → TerminalExpression P :=
  Fin.append (fun _ : Fin 1 => liftCallFreeTerminal P slot (subdivisionLengthExpression C k T j))
    (Fin.append (fun i => liftCallFreeTerminal P slot (subdivisionLeftExpression C k T j.castSucc i))
      (Fin.append (fun i => liftCallFreeTerminal P slot (subdivisionRightExpression C k T j.succ i))
        (Fin.append (fun _ : Fin 1 => .add v (.constant (-reference)))
          (fun i => liftCallFreeTerminal P slot (subdivisionParameterExpressions C k T j i)))))

theorem subdivisionDeltaExpression_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (j : Fin 5) :
    (subdivisionDeltaExpression C j).eval (cutLogLift C k T x) =
      (C.layout x).2.2.1 / (additiveBActionPoint C x (subdivisionAction k T (additiveBActionLength C x) j) /
        (C.layout x).1) := by
  simp only [subdivisionDeltaExpression, TerminalExpression.eval, cutLogOldExpression_eval,
    cutLogLift_first, cutLogReciprocalExpression_value C hT hx, subdivisionClock_value C hx.1]
  change (C.layout x).2.2.1 * (C.layout x).1 * _ = _
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem subdivisionRatioExpression_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (j : Fin 4) :
    (subdivisionRatioExpression C k T j).eval (cutLogLift C k T x) =
      subdivisionLength k T (additiveBActionLength C x) j /
        additiveBActionPoint C x (subdivisionAction k T (additiveBActionLength C x) j.castSucc) := by
  simp only [subdivisionRatioExpression, TerminalExpression.eval, subdivisionLengthExpression_value,
    cutLogReciprocalExpression_value C hT hx, subdivisionClock_value C hx.1, div_eq_mul_inv]

theorem subdivisionParameterExpressions_regular (k : ℕ) (T : ℝ) (j : Fin 4) (z : Space (a + 7)) :
    ∀ i, (subdivisionParameterExpressions C k T j i).RegularAt z := by
  apply expression_append_regular
  · exact expression_append_regular _ _ _ (fun i => subdivisionSlowExpression_regular C k T j i z)
      (fun i => cutLogOldCoordinate_regular _ _ _)
  · intro i
    fin_cases i
    · exact ⟨⟨terminalLinearExpression_regular _ _, terminalLinearExpression_regular _ _⟩, trivial⟩
    · exact ⟨subdivisionLengthExpression_regular C k T j z, trivial⟩

theorem subdivisionArgumentExpressions_regular {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 7) ↪ Fin D) (k : ℕ) (T reference : ℝ) (j : Fin 4)
    (v : TerminalExpression P) (z : Space D) (hv : v.RegularAt z) :
    ∀ i, (subdivisionArgumentExpressions C P slot k T reference j v i).RegularAt z := by
  have hl (e : CallFreeTerminalExpression (a + 7)) (he : ∀ y, e.RegularAt y) :
      (liftCallFreeTerminal P slot e).RegularAt z := (liftCallFreeTerminal_regular _ _ _ _).mpr (he _)
  apply expression_append_regular
  · exact fun _ => hl _ (subdivisionLengthExpression_regular C k T j)
  · apply expression_append_regular
    · exact fun i => hl _ (subdivisionLeftExpression_regular C k T j.castSucc i)
    · apply expression_append_regular
      · exact fun i => hl _ (subdivisionRightExpression_regular C k T j.succ i)
      · exact expression_append_regular _ _ _ (fun _ => ⟨hv, trivial⟩)
          (fun i => hl _ (fun y => subdivisionParameterExpressions_regular C k T j y i))

end Hilbert16.RawPackets.AdditiveBActionNormalization
