import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalMiddleExpressions
/-! # Every old independent jet of the actual first endpoint arguments -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedReciprocalFirstEndpointExpressions (A : ℝ) (j : Fin a) :
    CallFreeTerminalExpression (a+2) :=
  mixedReciprocalEndpointExpressions C A true
    (mixedReciprocalOldExpression (mixedInputExpression C)) j

theorem mixedReciprocalFirstEndpointExpressions_regular (A : ℝ) (z : Space (a+2)) (j : Fin a) :
    (mixedReciprocalFirstEndpointExpressions C A j).RegularAt z :=
  mixedReciprocalEndpointExpressions_regular C A true _ z
    (mixedReciprocalOldExpression_regular _ z (terminalLinearExpression_regular _ _)) j

theorem mixedReciprocalFirstEndpointExpressions_eval (A : ℝ) {x : Space a} (hx : x ∈ K.domain) :
    (fun j => (mixedReciprocalFirstEndpointExpressions C A j).eval
      (terminalGraphLift (mixedReciprocalRatios C) x)) = mixedDampedEndpointArguments C A true x := by
  have had := (C.admitted x).mp hx
  have hin : K.solution x 0 = (C.layout x).2.2.2.2.1 :=
    (K.solution_initial x hx).trans (C.input_identity x hx)
  rw [show (fun j => (mixedReciprocalFirstEndpointExpressions C A j).eval
      (terminalGraphLift (mixedReciprocalRatios C) x)) = _ from
    mixedReciprocalEndpointExpressions_eval C A true _ x had.1.ne' had.2.1.ne']
  rw [mixedReciprocalOldExpression_eval C,mixedInputExpression_eval]
  simp only [mixedDampedEndpointArguments,mixedEndpointTime,ite_true,mul_zero,zero_add,hin]

end Hilbert16.RawPackets
