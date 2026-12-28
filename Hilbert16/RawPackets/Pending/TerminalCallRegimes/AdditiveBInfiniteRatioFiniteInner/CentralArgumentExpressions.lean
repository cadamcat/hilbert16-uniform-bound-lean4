import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogClockValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogScalarExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoringProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionEvaluation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Finite independent arguments of the central additive call

The new action endpoint is retained independently in every positive slow
power and in the full right amplitude. The input state is untranslated.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def centralSlowExpression (i : Fin S.slow.count) : CallFreeTerminalExpression (a + 7) :=
  .mul (cutLogOldCoordinate (slowMap C) i)
    (cutLogPowerExpression (if S.slow.exponent i < 0 then 2 else 6)
      (if S.slow.exponent i < 0 then 0 else 1) (S.slow.exponent i))

def centralRightExpression (k : ℕ) (T : ℝ) (i : Fin S.right.count) :
    CallFreeTerminalExpression (a + 7) :=
  .mul (.mul (cutLogOldCoordinate (rightMap C) i) (cutLogPowerExpression 6 1 (S.rightPower i)))
    (subdivisionTailExpression C k T 2 (-(S.right.weight i : ℝ)))

def centralArgumentExpressions {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 7) ↪ Fin D) (k : ℕ) (T : ℝ) (v : TerminalExpression P) :
    Fin (bDim S) → TerminalExpression P :=
  Fin.append (fun _ : Fin 1 => liftCallFreeTerminal P slot (cutLogExpExpression 2))
    (Fin.append (fun _ : Fin 1 => liftCallFreeTerminal P slot (cutLogExpExpression 6))
      (Fin.append (fun _ : Fin 1 => liftCallFreeTerminal P slot (subdivisionDeltaExpression C 1))
        (Fin.append (fun i => liftCallFreeTerminal P slot (centralSlowExpression C i))
          (Fin.append (fun i => liftCallFreeTerminal P slot (subdivisionLeftExpression C k T 1 i))
            (Fin.append (fun i => liftCallFreeTerminal P slot (centralRightExpression C k T i))
              (Fin.append (fun _ : Fin 1 => v)
                (fun i => liftCallFreeTerminal P slot (cutLogOldCoordinate (parameterMap C) i))))))))

theorem centralArgumentExpressions_regular {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (slot : Fin (a + 7) ↪ Fin D) (k : ℕ) (T : ℝ) (v : TerminalExpression P)
    (z : Space D) (hv : v.RegularAt z) : ∀ i, (centralArgumentExpressions C P slot k T v i).RegularAt z := by
  have hl (e : CallFreeTerminalExpression (a + 7)) (he : ∀ y, e.RegularAt y) :
      (liftCallFreeTerminal P slot e).RegularAt z := (liftCallFreeTerminal_regular _ _ _ _).mpr (he _)
  apply expression_append_regular
  · exact fun _ => hl _ (fun _ => trivial)
  · apply expression_append_regular
    · exact fun _ => hl _ (fun _ => trivial)
    · apply expression_append_regular
      · exact fun _ => hl _ (fun _ => ⟨⟨terminalLinearExpression_regular _ _, terminalLinearExpression_regular _ _⟩, trivial⟩)
      · apply expression_append_regular
        · exact fun _ => hl _ (fun _ => ⟨cutLogOldCoordinate_regular _ _ _, trivial⟩)
        · apply expression_append_regular
          · exact fun i => hl _ (subdivisionLeftExpression_regular C k T 1 i)
          · apply expression_append_regular
            · exact fun _ => hl _ (fun _ => ⟨⟨cutLogOldCoordinate_regular _ _ _, trivial⟩, trivial⟩)
            · exact expression_append_regular _ _ _ (fun _ => hv)
                (fun i => hl _ (fun _ => cutLogOldCoordinate_regular _ _ _))

theorem cutLogClockExpression_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (i : Fin 7) :
    (cutLogExpExpression i).eval (cutLogLift C k T x) = cutClockValues C k T x i := by
  rw [cutLogExpExpression_eval, cutLogLift_clock, Real.exp_log (cutClockValues_positive C hT hx i)]

theorem central_outer_clock (k : ℕ) (T : ℝ) (x : Space a) :
    cutClockValues C k T x 6 = additiveBActionPoint C x T + (additiveBActionLength C x / k - T) := by
  change additiveBActionPoint C x T + additiveBActionLength C x / k - T = _
  ring

theorem centralSlowExpression_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (i : Fin S.slow.count) :
    (centralSlowExpression C i).eval (cutLogLift C k T x) =
      reanchoredSlow S.slow (C.layout x).1 (C.layout x).2.1 (additiveBActionPoint C x T)
        (additiveBActionPoint C x T + (additiveBActionLength C x / k - T)) (C.layout x).2.2.2.1 i := by
  simp only [centralSlowExpression, TerminalExpression.eval, cutLogOldCoordinate_eval,
    cutLogLift_first, cutLogPowerExpression_value C hT hx]
  by_cases hi : S.slow.exponent i < 0
  · simp only [if_pos hi, reanchoredSlow]
    rfl
  · simp only [if_neg hi, reanchoredSlow, central_outer_clock]
    rfl

theorem centralRightExpression_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (i : Fin S.right.count) :
    (centralRightExpression C k T i).eval (cutLogLift C k T x) =
      reanchoredRight S.right S.rightPower (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1
        (additiveBActionPoint C x T) (additiveBActionPoint C x T + (additiveBActionLength C x / k - T))
        (C.layout x).2.2.2.2.2.1 i := by
  simp only [centralRightExpression, TerminalExpression.eval, cutLogOldCoordinate_eval,
    cutLogLift_first, cutLogPowerExpression_value C hT hx, subdivisionTailExpression_value,
    central_outer_clock]
  unfold reanchoredRight
  rw [original_action_point_value C hx.1 hT.le]
  change (C.layout x).2.2.2.2.2.1 i * Real.rpow (_ / (C.layout x).2.1) _ *
    Real.exp (_ * (additiveBActionLength C x - additiveBActionLength C x / k)) = _
  have he : additiveBActionLength C x - additiveBActionLength C x / k =
      (C.layout x).2.1 - ((C.layout x).1 + T) -
        ((additiveBActionPoint C x T + (additiveBActionLength C x / k - T)) - additiveBActionPoint C x T) := by
    unfold additiveBActionLength
    ring
  rw [he]

end Hilbert16.RawPackets.AdditiveBActionNormalization
