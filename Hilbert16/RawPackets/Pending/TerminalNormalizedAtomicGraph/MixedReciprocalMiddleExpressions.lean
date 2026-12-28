import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalProfileExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Finite middle arguments from an independent cut-state expression -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedReciprocalMiddleClockExpression (A : ℝ) (second : Bool) :
    CallFreeTerminalExpression (a+2) :=
  .add (mixedReciprocalOldExpression
    (if second then mixedSecondClockExpression C else mixedLengthExpression C))
    (.mul (.constant (-2)) (mixedReciprocalEndpointClockExpression A second))

def mixedReciprocalMiddleExpressions (A : ℝ) (v : CallFreeTerminalExpression (a+2)) :
    Fin (MixedOriginalArity S) → CallFreeTerminalExpression (a+2) :=
  mixedExpressionPack (mixedReciprocalMiddleClockExpression C A false)
    (mixedReciprocalMiddleClockExpression C A true)
    (fun j => mixedReciprocalProfileExpression C A S.left j false (mixedLeftExpression C j))
    (fun j => mixedReciprocalProfileExpression C A S.right j false (mixedRightExpression C j))
    v (fun j => mixedReciprocalOldExpression (mixedParameterExpression C j))

theorem mixedReciprocalMiddleClockExpression_regular (A : ℝ) (second : Bool) (z : Space (a+2)) :
    (mixedReciprocalMiddleClockExpression C A second).RegularAt z := by
  refine ⟨?_,trivial,trivial,trivial,trivial⟩
  apply mixedReciprocalOldExpression_regular
  cases second <;> exact terminalLinearExpression_regular _ _

theorem mixedReciprocalMiddleExpressions_regular (A : ℝ) (v : CallFreeTerminalExpression (a+2))
    (z : Space (a+2)) (hv : v.RegularAt z) :
    ∀ j, (mixedReciprocalMiddleExpressions C A v j).RegularAt z :=
  mixedExpressionPack_regular _ _ _ _ _ _ z
    (mixedReciprocalMiddleClockExpression_regular C A false z)
    (mixedReciprocalMiddleClockExpression_regular C A true z)
    (fun _ => mixedReciprocalProfileExpression_regular C A _ _ _ _ z (terminalLinearExpression_regular _ _))
    (fun _ => mixedReciprocalProfileExpression_regular C A _ _ _ _ z (terminalLinearExpression_regular _ _))
    hv (fun _ => mixedReciprocalOldExpression_regular _ z (terminalLinearExpression_regular _ _))

/-- The SAME reciprocal cut gives finite middle clocks and profiles from
an independent incoming state. The formula uses only fixed affine
exponentials in the extended coordinates.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedReciprocalMiddleExpressions_eval (A : ℝ) (v : CallFreeTerminalExpression (a+2))
    (x : Space a) (hL : (C.layout x).1 ≠ 0) (hW : (C.layout x).2.1 ≠ 0) :
    (fun j => (mixedReciprocalMiddleExpressions C A v j).eval
      (terminalGraphLift (mixedReciprocalRatios C) x)) =
      (mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm
        (mixedFiniteMiddleParameters S (C.layout x)
          (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1)
          (v.eval (terminalGraphLift (mixedReciprocalRatios C) x))) := by
  have hi := mixedReciprocalCut_clock_identities A _ _ hL hW
  rw [mixedReciprocalMiddleExpressions,mixedExpressionPack_eval]
  simp only [mixedReciprocalMiddleClockExpression,TerminalExpression.eval,
    mixedReciprocalOldExpression_eval C,mixedLengthExpression_eval,mixedSecondClockExpression_eval,
    (mixedReciprocalEndpointClockExpression_eval C A x).1,
    (mixedReciprocalEndpointClockExpression_eval C A x).2,
    mixedReciprocalProfileExpression_eval C A _ _ _ _ x hL hW,
    Bool.false_eq_true,ite_false,ite_true,mixedLeftExpression_eval,mixedRightExpression_eval,
    mixedParameterExpression_eval,mixedFiniteMiddleParameters,mixedFiniteProfiles]
  rw [← hi.1,← hi.2]
  congr 1
  apply Prod.ext
  · ring
  · apply Prod.ext
    · ring
    · rfl

end Hilbert16.RawPackets
