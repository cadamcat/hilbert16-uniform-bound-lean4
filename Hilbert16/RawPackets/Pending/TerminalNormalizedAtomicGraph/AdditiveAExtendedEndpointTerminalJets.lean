import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointJets
/-! # Finite terminal derivatives on the single actual endpoint graph -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAExtendedEndpointParameterExpressions {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (right : Bool) (j : Fin (S.ordinaryDimension + S.slow.count + 3)) : TerminalExpression P :=
  terminalFlattenExpression P (additiveAEndpointParameterExpressions C A right j)

theorem additiveAExtendedEndpointParameterExpressions_regular {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (hA : 1 < A) (right : Bool) (j : Fin (S.ordinaryDimension + S.slow.count + 3))
    {z : Space (a + (3 + 2))} (hz : z ∈ (additiveAExtendedEndpointGraph C A hA).ambient) :
    (additiveAExtendedEndpointParameterExpressions C P A right j).RegularAt z :=
  (terminalFlattenExpression_regular _ _ _).mpr (additiveAEndpointParameterExpressions_regular C A right
    (additiveAExtendedEndpointGraph_ratio_ambient C A hA hz) j)

theorem additiveAExtendedEndpointParameterExpressions_eval {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (hA : 1 < A) (right : Bool) {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (fun j => (additiveAExtendedEndpointParameterExpressions C P A right j).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) =
        additiveAEndpointActionParameters C A right x := by
  ext j
  rw [additiveAExtendedEndpointParameterExpressions, terminalFlattenExpression_eval,
    additiveAExtendedEndpointGraph_flatten]
  exact congrFun (additiveAEndpointParameterExpressions_eval C A hA right hx) j

end Hilbert16.RawPackets
