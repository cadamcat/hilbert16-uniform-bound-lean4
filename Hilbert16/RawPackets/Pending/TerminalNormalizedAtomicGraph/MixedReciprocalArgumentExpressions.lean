import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalProfileExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Finite independent mixed endpoint and middle argument maps -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli

abbrev MixedOriginalArity (S : MixedSpec) :=
  1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedReciprocalEndpointClockExpression (A : ℝ) (second : Bool) :
    CallFreeTerminalExpression (a+2) :=
  .mul (.constant A) (.add (.constant 1) (.coordinate ((if second then (1 : Fin 2) else 0).natAdd a)))

theorem mixedReciprocalEndpointClockExpression_eval (A : ℝ) (x : Space a) :
    (mixedReciprocalEndpointClockExpression (a := a) A false).eval
      (terminalGraphLift (mixedReciprocalRatios C) x) =
        mixedReciprocalEndpointLength A (C.layout x).1 (C.layout x).2.1 ∧
    (mixedReciprocalEndpointClockExpression (a := a) A true).eval
      (terminalGraphLift (mixedReciprocalRatios C) x) =
        mixedReciprocalEndpointDamping A (C.layout x).1 (C.layout x).2.1 := by
  have hh := mixedReciprocalRatioGraph_branch C x
  simp only [mixedReciprocalEndpointClockExpression,TerminalExpression.eval,
    Bool.false_eq_true,ite_false,ite_true,terminalGraphLift,Fin.append_right]
  change A*(1+(mixedReciprocalRatioGraph C).branch x 0) = _ ∧
    A*(1+(mixedReciprocalRatioGraph C).branch x 1) = _
  rw [hh]
  exact ⟨rfl,rfl⟩

def mixedReciprocalEndpointPack (A : ℝ) (left : Bool) (v : CallFreeTerminalExpression (a+2)) :
    Fin (MixedOriginalArity S) → CallFreeTerminalExpression (a+2) :=
  mixedExpressionPack (mixedReciprocalEndpointClockExpression A false)
    (mixedReciprocalEndpointClockExpression A true)
    (fun j => if left then mixedReciprocalOldExpression (mixedLeftExpression C j)
      else mixedReciprocalProfileExpression C A S.left j true (mixedLeftExpression C j))
    (fun j => if left then mixedReciprocalProfileExpression C A S.right j true (mixedRightExpression C j)
      else mixedReciprocalOldExpression (mixedRightExpression C j))
    v (fun j => mixedReciprocalOldExpression (mixedParameterExpression C j))

def mixedReciprocalEndpointExpressions (A : ℝ) (left : Bool) (v : CallFreeTerminalExpression (a+2))
    (j : Fin a) : CallFreeTerminalExpression (a+2) :=
  terminalLinearCombination ((ContinuousLinearMap.proj j).comp
    (C.layout.symm.toContinuousLinearMap.comp
      (mixedEquiv S.left.count S.right.count S.ordinaryDimension).toContinuousLinearMap))
    (mixedReciprocalEndpointPack C A left v)

theorem mixedReciprocalEndpointPack_regular (A : ℝ) (left : Bool) (v : CallFreeTerminalExpression (a+2))
    (z : Space (a+2)) (hv : v.RegularAt z) :
    ∀ j, (mixedReciprocalEndpointPack C A left v j).RegularAt z := by
  apply mixedExpressionPack_regular
  · exact ⟨trivial,trivial,trivial⟩
  · exact ⟨trivial,trivial,trivial⟩
  · intro j
    cases left
    · exact mixedReciprocalProfileExpression_regular C A _ _ _ _ z (terminalLinearExpression_regular _ _)
    · exact mixedReciprocalOldExpression_regular _ z (terminalLinearExpression_regular _ _)
  · intro j
    cases left
    · exact mixedReciprocalOldExpression_regular _ z (terminalLinearExpression_regular _ _)
    · exact mixedReciprocalProfileExpression_regular C A _ _ _ _ z (terminalLinearExpression_regular _ _)
  · exact hv
  · exact fun j => mixedReciprocalOldExpression_regular _ z (terminalLinearExpression_regular _ _)

theorem mixedReciprocalEndpointExpressions_regular (A : ℝ) (left : Bool)
    (v : CallFreeTerminalExpression (a+2)) (z : Space (a+2)) (hv : v.RegularAt z) (j : Fin a) :
    (mixedReciprocalEndpointExpressions C A left v j).RegularAt z :=
  terminalLinearCombination_regular _ _ z (mixedReciprocalEndpointPack_regular C A left v z hv)

/-- Every original endpoint argument is a finite expression in the old
independent arguments, two regular reciprocal ratios and the incoming
state. The original layout is recovered exactly, without evaluating an
old solution at moving time. Source: 10-terminal.tex:890–945;
11-counting.tex:724–778. -/
theorem mixedReciprocalEndpointExpressions_eval (A : ℝ) (left : Bool)
    (v : CallFreeTerminalExpression (a+2)) (x : Space a)
    (hL : (C.layout x).1 ≠ 0) (hW : (C.layout x).2.1 ≠ 0) :
    (fun j => (mixedReciprocalEndpointExpressions C A left v j).eval
      (terminalGraphLift (mixedReciprocalRatios C) x)) =
      mixedEndpointArguments C (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) left x
        (v.eval (terminalGraphLift (mixedReciprocalRatios C) x)) := by
  have hi := mixedReciprocalCut_clock_identities A _ _ hL hW
  have hp : (fun j => (mixedReciprocalEndpointPack C A left v j).eval
      (terminalGraphLift (mixedReciprocalRatios C) x)) =
      (mixedEquiv _ _ _).symm
        (mixedFiniteEndpointParameters S (C.layout x)
          (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) left
          (v.eval (terminalGraphLift (mixedReciprocalRatios C) x))) := by
    rw [mixedReciprocalEndpointPack,mixedExpressionPack_eval]
    rw [(mixedReciprocalEndpointClockExpression_eval C A x).1,
      (mixedReciprocalEndpointClockExpression_eval C A x).2,← hi.1,← hi.2]
    cases left <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,mixedReciprocalOldExpression_eval C,
        mixedReciprocalProfileExpression_eval C A _ _ _ _ x hL hW,
        mixedLeftExpression_eval,mixedRightExpression_eval,mixedParameterExpression_eval,
        mixedFiniteEndpointParameters] <;>
      congr 1 <;> ext k <;> simp [mixedFiniteProfiles]
  ext j
  rw [mixedReciprocalEndpointExpressions,terminalLinearCombination_eval,hp]
  change (C.layout.symm ((mixedEquiv _ _ _) ((mixedEquiv _ _ _).symm _))) j = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

end Hilbert16.RawPackets
