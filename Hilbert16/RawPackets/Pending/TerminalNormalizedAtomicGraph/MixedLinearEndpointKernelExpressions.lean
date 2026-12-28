import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearCallFreePullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointKernelExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearPullbackCompatibility
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalLinearCompatibility
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalProfileExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Independent endpoint formulas under a linear change of coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli

variable {a b calls : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (P : Fin calls → PrimitiveCall b)

def mixedLinearEndpointKernelPack (A : ℝ) (left : Bool)
    (L : Space b →L[ℝ] Space (a+2)) (v : TerminalExpression P) :
    Fin (MixedOriginalArity S) → TerminalExpression P :=
  mixedExpressionPack
    (liftCallFreeTerminal P (Function.Embedding.refl _) (linearPullbackTerminal L
      (mixedReciprocalEndpointClockExpression A false) ⟨trivial,trivial,trivial⟩))
    (liftCallFreeTerminal P (Function.Embedding.refl _) (linearPullbackTerminal L
      (mixedReciprocalEndpointClockExpression A true) ⟨trivial,trivial,trivial⟩))
    (fun j => liftCallFreeTerminal P (Function.Embedding.refl _) (linearPullbackTerminal L
      (if left then mixedReciprocalOldExpression (mixedLeftExpression C j)
       else mixedReciprocalProfileExpression C A S.left j true (mixedLeftExpression C j))
      (by cases left
          · exact mixedReciprocalProfileExpression_linearCompatible C A _ _ _ _
              (terminalLinearExpression_linearCompatible _)
          · exact liftCallFreeTerminal_linearCompatible (Fin.castAddEmb 2) _
              (terminalLinearExpression_linearCompatible _))))
    (fun j => liftCallFreeTerminal P (Function.Embedding.refl _) (linearPullbackTerminal L
      (if left then mixedReciprocalProfileExpression C A S.right j true (mixedRightExpression C j)
       else mixedReciprocalOldExpression (mixedRightExpression C j))
      (by cases left
          · exact liftCallFreeTerminal_linearCompatible (Fin.castAddEmb 2) _
              (terminalLinearExpression_linearCompatible _)
          · exact mixedReciprocalProfileExpression_linearCompatible C A _ _ _ _
              (terminalLinearExpression_linearCompatible _))))
    v (fun j => liftCallFreeTerminal P (Function.Embedding.refl _) (linearPullbackTerminal L
      (mixedReciprocalOldExpression (mixedParameterExpression C j))
      (liftCallFreeTerminal_linearCompatible (Fin.castAddEmb 2) _
        (terminalLinearExpression_linearCompatible _))))

def mixedLinearEndpointKernelExpressions (A : ℝ) (left : Bool)
    (L : Space b →L[ℝ] Space (a+2)) (v : TerminalExpression P) (j : Fin a) :
    TerminalExpression P :=
  terminalLinearCombination ((ContinuousLinearMap.proj j).comp
    (C.layout.symm.toContinuousLinearMap.comp
      (mixedEquiv S.left.count S.right.count S.ordinaryDimension).toContinuousLinearMap))
    (mixedLinearEndpointKernelPack C P A left L v)

theorem mixedLinearEndpointKernelPack_regular (A : ℝ) (left : Bool)
    (L : Space b →L[ℝ] Space (a+2)) (v : TerminalExpression P) (z : Space b)
    (hv : v.RegularAt z) : ∀ j, (mixedLinearEndpointKernelPack C P A left L v j).RegularAt z := by
  apply mixedExpressionPack_regular
  · apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    exact (linearPullbackTerminal_regular _ _ _ _).mpr ⟨trivial,trivial,trivial⟩
  · apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    exact (linearPullbackTerminal_regular _ _ _ _).mpr ⟨trivial,trivial,trivial⟩
  · intro j
    apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    apply (linearPullbackTerminal_regular _ _ _ _).mpr
    cases left
    · exact mixedReciprocalProfileExpression_regular C A _ _ _ _ _ (terminalLinearExpression_regular _ _)
    · exact mixedReciprocalOldExpression_regular _ _ (terminalLinearExpression_regular _ _)
  · intro j
    apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    apply (linearPullbackTerminal_regular _ _ _ _).mpr
    cases left
    · exact mixedReciprocalOldExpression_regular _ _ (terminalLinearExpression_regular _ _)
    · exact mixedReciprocalProfileExpression_regular C A _ _ _ _ _ (terminalLinearExpression_regular _ _)
  · exact hv
  · intro j
    apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    exact (linearPullbackTerminal_regular _ _ _ _).mpr
      (mixedReciprocalOldExpression_regular _ _ (terminalLinearExpression_regular _ _))

theorem mixedLinearEndpointKernelExpressions_regular (A : ℝ) (left : Bool)
    (L : Space b →L[ℝ] Space (a+2)) (v : TerminalExpression P) (z : Space b)
    (hv : v.RegularAt z) (j : Fin a) :
    (mixedLinearEndpointKernelExpressions C P A left L v j).RegularAt z :=
  terminalLinearCombination_regular _ _ z (mixedLinearEndpointKernelPack_regular C P A left L v z hv)

/-- A source-valued incoming state remains independent of all old clocks,
profiles and coefficients under linear substitution.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedLinearEndpointKernelExpressions_eval (A : ℝ) (left : Bool)
    (L : Space b →L[ℝ] Space (a+2)) (v : TerminalExpression P) (z : Space b) (x : Space a)
    (hprojection : L z = terminalGraphLift (mixedReciprocalRatios C) x)
    (hL : (C.layout x).1 ≠ 0) (hW : (C.layout x).2.1 ≠ 0) :
    (fun j => (mixedLinearEndpointKernelExpressions C P A left L v j).eval z) =
      mixedEndpointArguments C (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) left x (v.eval z) := by
  let w : CallFreeTerminalExpression (a+2) := .constant (v.eval z)
  have hp : (fun j => (mixedLinearEndpointKernelPack C P A left L v j).eval z) =
      (fun j => (mixedReciprocalEndpointPack C A left w j).eval
        (terminalGraphLift (mixedReciprocalRatios C) x)) := by
    rw [mixedLinearEndpointKernelPack,mixedExpressionPack_eval,
      mixedReciprocalEndpointPack,mixedExpressionPack_eval]
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true,liftCallFreeTerminal_eval,
      Function.Embedding.refl_apply,linearPullbackTerminal_eval,hprojection,w,TerminalExpression.eval]
    all_goals
      apply congrArg (mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
      · exact (linearPullbackTerminal_eval L (mixedReciprocalEndpointClockExpression (a := a) A false) ⟨trivial,trivial,trivial⟩ z).trans
          (congrArg (mixedReciprocalEndpointClockExpression (a := a) A false).eval hprojection)
      · exact (linearPullbackTerminal_eval L (mixedReciprocalEndpointClockExpression (a := a) A true) ⟨trivial,trivial,trivial⟩ z).trans
          (congrArg (mixedReciprocalEndpointClockExpression (a := a) A true).eval hprojection)
      · funext j
        exact (linearPullbackTerminal_eval L (mixedReciprocalOldExpression (mixedParameterExpression C j)) _ z).trans
          (congrArg (mixedReciprocalOldExpression (mixedParameterExpression C j)).eval hprojection)
  have heq : (fun j => (mixedLinearEndpointKernelExpressions C P A left L v j).eval z) =
      (fun j => (mixedReciprocalEndpointExpressions C A left w j).eval
        (terminalGraphLift (mixedReciprocalRatios C) x)) := by
    ext j
    rw [mixedLinearEndpointKernelExpressions,terminalLinearCombination_eval,
      mixedReciprocalEndpointExpressions,terminalLinearCombination_eval,hp]
  exact heq.trans (mixedReciprocalEndpointExpressions_eval C A left w x hL hW)

end Hilbert16.RawPackets
