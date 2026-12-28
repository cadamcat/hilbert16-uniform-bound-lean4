import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEmbeddedEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalProfileExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Mixed endpoint arguments with an independent kernel-valued state -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli

variable {a N calls : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (P : Fin calls → PrimitiveCall N)

def mixedEndpointKernelPack (A : ℝ) (left : Bool) (embed : Fin (a+2) ↪ Fin N)
    (v : TerminalExpression P) : Fin (MixedOriginalArity S) → TerminalExpression P :=
  mixedExpressionPack
    (liftCallFreeTerminal P embed (mixedReciprocalEndpointClockExpression A false))
    (liftCallFreeTerminal P embed (mixedReciprocalEndpointClockExpression A true))
    (fun j => liftCallFreeTerminal P embed
      (if left then mixedReciprocalOldExpression (mixedLeftExpression C j)
       else mixedReciprocalProfileExpression C A S.left j true (mixedLeftExpression C j)))
    (fun j => liftCallFreeTerminal P embed
      (if left then mixedReciprocalProfileExpression C A S.right j true (mixedRightExpression C j)
       else mixedReciprocalOldExpression (mixedRightExpression C j)))
    v (fun j => liftCallFreeTerminal P embed (mixedReciprocalOldExpression (mixedParameterExpression C j)))

def mixedEndpointKernelExpressions (A : ℝ) (left : Bool) (embed : Fin (a+2) ↪ Fin N)
    (v : TerminalExpression P) (j : Fin a) : TerminalExpression P :=
  terminalLinearCombination ((ContinuousLinearMap.proj j).comp
    (C.layout.symm.toContinuousLinearMap.comp
      (mixedEquiv S.left.count S.right.count S.ordinaryDimension).toContinuousLinearMap))
    (mixedEndpointKernelPack C P A left embed v)

theorem mixedEndpointKernelPack_regular (A : ℝ) (left : Bool) (embed : Fin (a+2) ↪ Fin N)
    (v : TerminalExpression P) (z : Space N) (hv : v.RegularAt z) :
    ∀ j, (mixedEndpointKernelPack C P A left embed v j).RegularAt z := by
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

theorem mixedEndpointKernelExpressions_regular (A : ℝ) (left : Bool) (embed : Fin (a+2) ↪ Fin N)
    (v : TerminalExpression P) (z : Space N) (hv : v.RegularAt z) (j : Fin a) :
    (mixedEndpointKernelExpressions C P A left embed v j).RegularAt z :=
  terminalLinearCombination_regular _ _ z (mixedEndpointKernelPack_regular C P A left embed v z hv)

/-- A primitive transfer can be the incoming endpoint state without
restricting its independent old clock, profile or parameter arguments.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedEndpointKernelExpressions_eval (A : ℝ) (left : Bool) (embed : Fin (a+2) ↪ Fin N)
    (v : TerminalExpression P) (z : Space N) (x : Space a)
    (hprojection : (fun j => z (embed j)) = terminalGraphLift (mixedReciprocalRatios C) x)
    (hL : (C.layout x).1 ≠ 0) (hW : (C.layout x).2.1 ≠ 0) :
    (fun j => (mixedEndpointKernelExpressions C P A left embed v j).eval z) =
      mixedEndpointArguments C (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) left x (v.eval z) := by
  let w : CallFreeTerminalExpression N := .constant (v.eval z)
  have hpack : (fun j => (mixedEndpointKernelPack C P A left embed v j).eval z) =
      (fun j => (mixedEmbeddedEndpointPack C A left embed w j).eval z) := by
    rw [mixedEndpointKernelPack,mixedExpressionPack_eval,mixedEmbeddedEndpointPack,mixedExpressionPack_eval]
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true,liftCallFreeTerminal_eval,w,TerminalExpression.eval]
  have heq : (fun j => (mixedEndpointKernelExpressions C P A left embed v j).eval z) =
      (fun j => (mixedEmbeddedEndpointExpressions C A left embed w j).eval z) := by
    ext j
    rw [mixedEndpointKernelExpressions,terminalLinearCombination_eval,
      mixedEmbeddedEndpointExpressions,terminalLinearCombination_eval,hpack]
  exact heq.trans (mixedEmbeddedEndpointExpressions_eval C A left embed w z x hprojection hL hW)

end Hilbert16.RawPackets
