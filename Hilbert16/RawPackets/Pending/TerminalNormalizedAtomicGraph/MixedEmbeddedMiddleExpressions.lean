import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalProfileExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Independent middle arguments on a larger finite graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli

variable {a N : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedEmbeddedMiddleExpressions (A : ℝ) (embed : Fin (a+2) ↪ Fin N)
    (v : CallFreeTerminalExpression N) : Fin (MixedOriginalArity S) → CallFreeTerminalExpression N :=
  mixedExpressionPack
    (liftCallFreeTerminal Fin.elim0 embed (mixedReciprocalMiddleClockExpression C A false))
    (liftCallFreeTerminal Fin.elim0 embed (mixedReciprocalMiddleClockExpression C A true))
    (fun j => liftCallFreeTerminal Fin.elim0 embed
      (mixedReciprocalProfileExpression C A S.left j false (mixedLeftExpression C j)))
    (fun j => liftCallFreeTerminal Fin.elim0 embed
      (mixedReciprocalProfileExpression C A S.right j false (mixedRightExpression C j)))
    v (fun j => liftCallFreeTerminal Fin.elim0 embed
      (mixedReciprocalOldExpression (mixedParameterExpression C j)))

theorem mixedEmbeddedMiddleExpressions_regular (A : ℝ) (embed : Fin (a+2) ↪ Fin N)
    (v : CallFreeTerminalExpression N) (z : Space N) (hv : v.RegularAt z) :
    ∀ j, (mixedEmbeddedMiddleExpressions C A embed v j).RegularAt z := by
  apply mixedExpressionPack_regular
  · exact (liftCallFreeTerminal_regular _ _ _ _).mpr
      (mixedReciprocalMiddleClockExpression_regular C A false _)
  · exact (liftCallFreeTerminal_regular _ _ _ _).mpr
      (mixedReciprocalMiddleClockExpression_regular C A true _)
  · intro j
    exact (liftCallFreeTerminal_regular _ _ _ _).mpr
      (mixedReciprocalProfileExpression_regular C A _ _ _ _ _ (terminalLinearExpression_regular _ _))
  · intro j
    exact (liftCallFreeTerminal_regular _ _ _ _).mpr
      (mixedReciprocalProfileExpression_regular C A _ _ _ _ _ (terminalLinearExpression_regular _ _))
  · exact hv
  · intro j
    exact (liftCallFreeTerminal_regular _ _ _ _).mpr
      (mixedReciprocalOldExpression_regular _ _ (terminalLinearExpression_regular _ _))

/-- The incoming state is independent of the embedded clock and profile
coordinates. It may therefore be the actual first transfer state of a
larger implicit graph. Source: 10-terminal.tex:890–945;
11-counting.tex:724–778. -/
theorem mixedEmbeddedMiddleExpressions_eval (A : ℝ) (embed : Fin (a+2) ↪ Fin N)
    (v : CallFreeTerminalExpression N) (z : Space N) (x : Space a)
    (hprojection : (fun j => z (embed j)) = terminalGraphLift (mixedReciprocalRatios C) x)
    (hL : (C.layout x).1 ≠ 0) (hW : (C.layout x).2.1 ≠ 0) :
    (fun j => (mixedEmbeddedMiddleExpressions C A embed v j).eval z) =
      (mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm
        (mixedFiniteMiddleParameters S (C.layout x)
          (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) (v.eval z)) := by
  let w : CallFreeTerminalExpression (a+2) := .constant (v.eval z)
  have heq : (fun j => (mixedEmbeddedMiddleExpressions C A embed v j).eval z) =
      (fun j => (mixedReciprocalMiddleExpressions C A w j).eval
        (terminalGraphLift (mixedReciprocalRatios C) x)) := by
    rw [mixedEmbeddedMiddleExpressions,mixedExpressionPack_eval,
      mixedReciprocalMiddleExpressions,mixedExpressionPack_eval]
    simp only [liftCallFreeTerminal_eval,hprojection,w,TerminalExpression.eval]
  exact heq.trans (mixedReciprocalMiddleExpressions_eval C A w x hL hW)

end Hilbert16.RawPackets
