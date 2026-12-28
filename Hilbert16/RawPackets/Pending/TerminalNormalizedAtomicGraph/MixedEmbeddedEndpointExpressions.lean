import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalProfileExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Independent endpoint arguments on a larger finite graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli

variable {a N : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedEmbeddedEndpointPack (A : ℝ) (left : Bool) (embed : Fin (a+2) ↪ Fin N)
    (v : CallFreeTerminalExpression N) : Fin (MixedOriginalArity S) → CallFreeTerminalExpression N :=
  mixedExpressionPack
    (liftCallFreeTerminal Fin.elim0 embed (mixedReciprocalEndpointClockExpression A false))
    (liftCallFreeTerminal Fin.elim0 embed (mixedReciprocalEndpointClockExpression A true))
    (fun j => liftCallFreeTerminal Fin.elim0 embed
      (if left then mixedReciprocalOldExpression (mixedLeftExpression C j)
       else mixedReciprocalProfileExpression C A S.left j true (mixedLeftExpression C j)))
    (fun j => liftCallFreeTerminal Fin.elim0 embed
      (if left then mixedReciprocalProfileExpression C A S.right j true (mixedRightExpression C j)
       else mixedReciprocalOldExpression (mixedRightExpression C j)))
    v (fun j => liftCallFreeTerminal Fin.elim0 embed
      (mixedReciprocalOldExpression (mixedParameterExpression C j)))

def mixedEmbeddedEndpointExpressions (A : ℝ) (left : Bool) (embed : Fin (a+2) ↪ Fin N)
    (v : CallFreeTerminalExpression N) (j : Fin a) : CallFreeTerminalExpression N :=
  terminalLinearCombination ((ContinuousLinearMap.proj j).comp
    (C.layout.symm.toContinuousLinearMap.comp
      (mixedEquiv S.left.count S.right.count S.ordinaryDimension).toContinuousLinearMap))
    (mixedEmbeddedEndpointPack C A left embed v)

theorem mixedEmbeddedEndpointPack_regular (A : ℝ) (left : Bool) (embed : Fin (a+2) ↪ Fin N)
    (v : CallFreeTerminalExpression N) (z : Space N) (hv : v.RegularAt z) :
    ∀ j, (mixedEmbeddedEndpointPack C A left embed v j).RegularAt z := by
  apply mixedExpressionPack_regular
  · exact (liftCallFreeTerminal_regular _ _ _ _).mpr ⟨trivial,trivial,trivial⟩
  · exact (liftCallFreeTerminal_regular _ _ _ _).mpr ⟨trivial,trivial,trivial⟩
  · intro j
    apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    cases left
    · exact mixedReciprocalProfileExpression_regular C A _ _ _ _ _ (terminalLinearExpression_regular _ _)
    · exact mixedReciprocalOldExpression_regular _ _ (terminalLinearExpression_regular _ _)
  · intro j
    apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    cases left
    · exact mixedReciprocalOldExpression_regular _ _ (terminalLinearExpression_regular _ _)
    · exact mixedReciprocalProfileExpression_regular C A _ _ _ _ _ (terminalLinearExpression_regular _ _)
  · exact hv
  · intro j
    exact (liftCallFreeTerminal_regular _ _ _ _).mpr
      (mixedReciprocalOldExpression_regular _ _ (terminalLinearExpression_regular _ _))

theorem mixedEmbeddedEndpointExpressions_regular (A : ℝ) (left : Bool) (embed : Fin (a+2) ↪ Fin N)
    (v : CallFreeTerminalExpression N) (z : Space N) (hv : v.RegularAt z) (j : Fin a) :
    (mixedEmbeddedEndpointExpressions C A left embed v j).RegularAt z :=
  terminalLinearCombination_regular _ _ z (mixedEmbeddedEndpointPack_regular C A left embed v z hv)

/-- The incoming endpoint state remains independent of the embedded old
clocks and profiles. The resulting finite expressions recover the
original argument layout exactly. Source: 10-terminal.tex:890–945;
11-counting.tex:724–778. -/
theorem mixedEmbeddedEndpointExpressions_eval (A : ℝ) (left : Bool) (embed : Fin (a+2) ↪ Fin N)
    (v : CallFreeTerminalExpression N) (z : Space N) (x : Space a)
    (hprojection : (fun j => z (embed j)) = terminalGraphLift (mixedReciprocalRatios C) x)
    (hL : (C.layout x).1 ≠ 0) (hW : (C.layout x).2.1 ≠ 0) :
    (fun j => (mixedEmbeddedEndpointExpressions C A left embed v j).eval z) =
      mixedEndpointArguments C (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) left x (v.eval z) := by
  let w : CallFreeTerminalExpression (a+2) := .constant (v.eval z)
  have hpack : (fun j => (mixedEmbeddedEndpointPack C A left embed v j).eval z) =
      (fun j => (mixedReciprocalEndpointPack C A left w j).eval
        (terminalGraphLift (mixedReciprocalRatios C) x)) := by
    rw [mixedEmbeddedEndpointPack,mixedExpressionPack_eval,mixedReciprocalEndpointPack,mixedExpressionPack_eval]
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true,
      liftCallFreeTerminal_eval,hprojection,w,TerminalExpression.eval]
  have heq : (fun j => (mixedEmbeddedEndpointExpressions C A left embed v j).eval z) =
      (fun j => (mixedReciprocalEndpointExpressions C A left w j).eval
        (terminalGraphLift (mixedReciprocalRatios C) x)) := by
    ext j
    rw [mixedEmbeddedEndpointExpressions,terminalLinearCombination_eval,
      mixedReciprocalEndpointExpressions,terminalLinearCombination_eval,hpack]
  exact heq.trans (mixedReciprocalEndpointExpressions_eval C A left w x hL hW)

end Hilbert16.RawPackets
