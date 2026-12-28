import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentEvaluation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
/-! # Segment arguments with an actual primitive-dependent internal state

The signed scalar blocks keep their old independent variables. Only the
input-state slot receives the preceding actual transfer expression.
Source: 10-terminal.tex:936–945; 11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Hilbert16.Blueprint

variable {a D calls : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
  (C : AdditiveBCertificate K S) (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M)
  (P : Fin calls → PrimitiveCall D) (ι : Fin a ↪ Fin D)

def segmentComposedExpressions (T reference : ℝ) (j : Fin 3) (v : TerminalExpression P) :
    Fin (segmentCount S) → TerminalExpression P :=
  Fin.append (fun _ : Fin 1 => liftCallFreeTerminal P ι (segmentRateExpression C T j))
    (Fin.append (fun i => liftCallFreeTerminal P ι (segmentLeftExpression C δ M hδ hM T j i))
      (Fin.append (fun i => liftCallFreeTerminal P ι (segmentRightExpression C δ M hδ hM T j i))
        (Fin.append (fun _ : Fin 1 => .add v (.constant (-reference)))
          (fun i => liftCallFreeTerminal P ι (segmentParameterExpressions C δ M hδ hM T j i)))))

theorem segmentComposedExpressions_eval (T reference : ℝ) (j : Fin 3)
    (v : TerminalExpression P) (z : Space D) :
    (fun k => (segmentComposedExpressions C δ M hδ hM P ι T reference j v k).eval z) =
      (fun k => (segmentFreeExpressions C δ M hδ hM T reference j (.constant (v.eval z)) k).eval
        (fun i => z (ι i))) := by
  simp only [segmentComposedExpressions, segmentFreeExpressions, expression_append_eval,
    liftCallFreeTerminal_eval, TerminalExpression.eval]

theorem segmentComposedExpressions_regular (T reference : ℝ) (j : Fin 3)
    (v : TerminalExpression P) (z : Space D)
    (hs : ∀ k, (segmentFreeExpressions C δ M hδ hM T reference j (.constant 0) k).RegularAt
      (fun i => z (ι i))) (hv : v.RegularAt z) :
    ∀ k, (segmentComposedExpressions C δ M hδ hM P ι T reference j v k).RegularAt z := by
  intro k
  refine Fin.addCases (fun i => ?_) (fun k => ?_) k
  · simpa only [segmentComposedExpressions, segmentFreeExpressions, Fin.append_left, liftCallFreeTerminal_regular] using
      hs (Fin.castAdd _ i)
  · refine Fin.addCases (fun i => ?_) (fun k => ?_) k
    · simpa only [segmentComposedExpressions, segmentFreeExpressions, Fin.append_left,
        Fin.append_right, liftCallFreeTerminal_regular] using hs (Fin.natAdd 1 (Fin.castAdd _ i))
    · refine Fin.addCases (fun i => ?_) (fun k => ?_) k
      · simpa only [segmentComposedExpressions, segmentFreeExpressions, Fin.append_left,
          Fin.append_right, liftCallFreeTerminal_regular] using
          hs (Fin.natAdd 1 (Fin.natAdd S.left.count (Fin.castAdd _ i)))
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
        · simp only [segmentComposedExpressions, Fin.append_left, Fin.append_right]
          exact ⟨hv, trivial⟩
        · simpa only [segmentComposedExpressions, segmentFreeExpressions, Fin.append_right,
            liftCallFreeTerminal_regular] using
            hs (Fin.natAdd 1 (Fin.natAdd S.left.count (Fin.natAdd S.right.count (Fin.natAdd 1 i))))

end Hilbert16.RawPackets.AdditiveBActionNormalization
