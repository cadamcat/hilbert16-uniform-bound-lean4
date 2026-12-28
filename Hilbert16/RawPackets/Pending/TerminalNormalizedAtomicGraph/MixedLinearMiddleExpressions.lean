import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearCallFreePullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearPullbackCompatibility
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalLinearCompatibility
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalProfileExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Finite middle arguments under a linear change of independent coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli

variable {a b : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

theorem mixedReciprocalMiddleClockExpression_linearCompatible (A : ℝ) (second : Bool) :
    linearPullbackCompatible (mixedReciprocalMiddleClockExpression C A second) := by
  refine ⟨?_,trivial,trivial,trivial,trivial⟩
  apply liftCallFreeTerminal_linearCompatible
  cases second <;> exact terminalLinearExpression_linearCompatible _

/-- Each clock, profile and parameter uses the full linear image of the
old independent tuple and reciprocal coordinates. The incoming state is
an independent expression. Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
def mixedLinearMiddleExpressions (A : ℝ) (L : Space b →L[ℝ] Space (a+2))
    (v : CallFreeTerminalExpression b) : Fin (MixedOriginalArity S) → CallFreeTerminalExpression b :=
  mixedExpressionPack
    (linearPullbackTerminal L (mixedReciprocalMiddleClockExpression C A false)
      (mixedReciprocalMiddleClockExpression_linearCompatible C A false))
    (linearPullbackTerminal L (mixedReciprocalMiddleClockExpression C A true)
      (mixedReciprocalMiddleClockExpression_linearCompatible C A true))
    (fun j => linearPullbackTerminal L
      (mixedReciprocalProfileExpression C A S.left j false (mixedLeftExpression C j))
      (mixedReciprocalProfileExpression_linearCompatible C A S.left j false _
        (terminalLinearExpression_linearCompatible _)))
    (fun j => linearPullbackTerminal L
      (mixedReciprocalProfileExpression C A S.right j false (mixedRightExpression C j))
      (mixedReciprocalProfileExpression_linearCompatible C A S.right j false _
        (terminalLinearExpression_linearCompatible _)))
    v (fun j => linearPullbackTerminal L (mixedReciprocalOldExpression (mixedParameterExpression C j))
      (liftCallFreeTerminal_linearCompatible (Fin.castAddEmb 2) _
        (terminalLinearExpression_linearCompatible _)))

theorem mixedLinearMiddleExpressions_regular (A : ℝ) (L : Space b →L[ℝ] Space (a+2))
    (v : CallFreeTerminalExpression b) (z : Space b) (hv : v.RegularAt z) :
    ∀ j, (mixedLinearMiddleExpressions C A L v j).RegularAt z := by
  apply mixedExpressionPack_regular
  · exact (linearPullbackTerminal_regular _ _ _ _).mpr
      (mixedReciprocalMiddleClockExpression_regular C A false _)
  · exact (linearPullbackTerminal_regular _ _ _ _).mpr
      (mixedReciprocalMiddleClockExpression_regular C A true _)
  · intro j
    exact (linearPullbackTerminal_regular _ _ _ _).mpr
      (mixedReciprocalProfileExpression_regular C A _ _ _ _ _ (terminalLinearExpression_regular _ _))
  · intro j
    exact (linearPullbackTerminal_regular _ _ _ _).mpr
      (mixedReciprocalProfileExpression_regular C A _ _ _ _ _ (terminalLinearExpression_regular _ _))
  · exact hv
  · intro j
    exact (linearPullbackTerminal_regular _ _ _ _).mpr
      (mixedReciprocalOldExpression_regular _ _ (terminalLinearExpression_regular _ _))

theorem mixedLinearMiddleExpressions_eval (A : ℝ) (L : Space b →L[ℝ] Space (a+2))
    (v : CallFreeTerminalExpression b) (z : Space b) (x : Space a)
    (hprojection : L z = terminalGraphLift (mixedReciprocalRatios C) x)
    (hL : (C.layout x).1 ≠ 0) (hW : (C.layout x).2.1 ≠ 0) :
    (fun j => (mixedLinearMiddleExpressions C A L v j).eval z) =
      (mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm
        (mixedFiniteMiddleParameters S (C.layout x)
          (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) (v.eval z)) := by
  let w : CallFreeTerminalExpression (a+2) := .constant (v.eval z)
  have heq : (fun j => (mixedLinearMiddleExpressions C A L v j).eval z) =
      (fun j => (mixedReciprocalMiddleExpressions C A w j).eval
        (terminalGraphLift (mixedReciprocalRatios C) x)) := by
    rw [mixedLinearMiddleExpressions,mixedExpressionPack_eval,
      mixedReciprocalMiddleExpressions,mixedExpressionPack_eval]
    simp only [linearPullbackTerminal_eval,hprojection,w,TerminalExpression.eval]
    apply congrArg (mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
    funext j
    exact (linearPullbackTerminal_eval L (mixedReciprocalOldExpression (mixedParameterExpression C j)) _ z).trans
      (congrArg (mixedReciprocalOldExpression (mixedParameterExpression C j)).eval hprojection)
  exact heq.trans (mixedReciprocalMiddleExpressions_eval C A w x hL hW)

end Hilbert16.RawPackets
