import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointArgumentComponents
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointStateExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
/-! # Actual residual source arguments on the single endpoint graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))

def additiveAExtendedEndpointResidualExpressions (A : ℝ) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (v : TerminalExpression P) :
    Fin (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1) → TerminalExpression P :=
  Fin.snoc (n := (S.ordinaryDimension + S.slow.count + 2 + 1) + 1)
    (Fin.cons (n := S.ordinaryDimension + S.slow.count + 2 + 1)
      (.add (additiveAExtendedEndpointClockExpression C P A right) (.constant (-D)))
      (Fin.append (m := S.ordinaryDimension + S.slow.count + 2) (n := 1)
        (additiveAExtendedEndpointSlowExpressions C P A right)
        (fun _ : Fin 1 => .mul (.constant D) (.inv (additiveAExtendedEndpointClockExpression C P A right)))))
    (.analytic _ op (additiveAExtendedEndpointFastExpressions C P A right v))

/-- The residual input uses the SAME bounded fast operation, with its
actual independent arguments, and retains the separate shift D/T.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem additiveAExtendedEndpointResidualExpressions_eval (A : ℝ) (hA : 1 < A) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (v : TerminalExpression P) {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (fun j => (additiveAExtendedEndpointResidualExpressions C P A right D op v j).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) =
        additiveAEndpointResidualStateArguments C A right D op
          (x, v.eval (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) := by
  let z := Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)
  change ((fun e : TerminalExpression P => e.eval z) ∘ Fin.snoc _ _) = _
  rw [Fin.comp_snoc, Fin.comp_cons]
  simp only [TerminalExpression.eval]
  have hp : ((fun e : TerminalExpression P => e.eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) ∘
      Fin.append (additiveAExtendedEndpointSlowExpressions C P A right)
        (fun _ : Fin 1 => .mul (.constant D) (.inv (additiveAExtendedEndpointClockExpression C P A right)))) =
      stableResidualParameter (additiveAEndpointSlowParameters C A right x)
        (D / additiveAEndpointActionLength C A right x) := by
    ext j
    refine Fin.addCases (m := S.ordinaryDimension + S.slow.count + 2) (n := 1)
      (fun i => ?_) (fun i => ?_) j
    · simp only [Function.comp_apply, stableResidualParameter, Fin.append_left]
      exact congrFun (additiveAExtendedEndpointSlowExpressions_eval C P A hA right hx) i
    · simp only [Function.comp_apply, stableResidualParameter, Fin.append_right, TerminalExpression.eval,
        additiveAExtendedEndpointClockExpression_eval C P A hA right hx, div_eq_mul_inv]
  rw [hp, additiveAExtendedEndpointClockExpression_eval C P A hA right hx,
    additiveAExtendedEndpointFastExpressions_eval C P A hA right v hx]
  rfl

theorem additiveAExtendedEndpointResidualExpressions_regular (A : ℝ) (hA : 1 < A) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (v : TerminalExpression P) {z : Space (a + (3 + 2))}
    (hz : z ∈ (additiveAExtendedEndpointGraph C A hA).ambient) (hv : v.RegularAt z)
    (hT : (additiveAExtendedEndpointClockExpression C P A right).eval z ≠ 0)
    (hop : (fun j => (additiveAExtendedEndpointFastExpressions C P A right v j).eval z) ∈
      Metric.ball op.center op.radius) :
    ∀ j, (additiveAExtendedEndpointResidualExpressions C P A right D op v j).RegularAt z := by
  intro j
  refine Fin.lastCases (n := (S.ordinaryDimension + S.slow.count + 2 + 1) + 1) ?_ (fun i => ?_) j
  · simp only [additiveAExtendedEndpointResidualExpressions, Fin.snoc_last]
    exact ⟨additiveAExtendedEndpointFastExpressions_regular C P A hA right v hz hv hT, hop⟩
  · simp only [additiveAExtendedEndpointResidualExpressions, Fin.snoc_castSucc]
    refine Fin.cases (n := S.ordinaryDimension + S.slow.count + 2 + 1) ?_ (fun k => ?_) i
    · exact ⟨additiveAExtendedEndpointClockExpression_regular C P A hA right hz, trivial⟩
    · simp only [Fin.cons_succ]
      refine Fin.addCases (m := S.ordinaryDimension + S.slow.count + 2) (n := 1)
        (fun l => ?_) (fun l => ?_) k
      · simp only [Fin.append_left]
        exact additiveAExtendedEndpointSlowExpressions_regular C P A hA right hz l
      · simp only [Fin.append_right]
        exact ⟨trivial, additiveAExtendedEndpointClockExpression_regular C P A hA right hz, hT⟩

theorem additiveAExtendedEndpointResidualExpressions_branch_regular (A : ℝ) (hA : 1 < A)
    (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (v : TerminalExpression P) {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A)
    (hv : v.RegularAt (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)))
    (hop : additiveAEndpointFastStateArguments C A right
      (x, v.eval (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) ∈
        Metric.ball op.center op.radius) :
    ∀ j, (additiveAExtendedEndpointResidualExpressions C P A right D op v j).RegularAt
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) :=
  additiveAExtendedEndpointResidualExpressions_regular C P A hA right D op v
    ((additiveAExtendedEndpointGraph C A hA).tied x hx).1 hv (by
      rw [additiveAExtendedEndpointClockExpression_eval C P A hA right hx]
      exact (additiveAEndpointActionLength_positive C A hA right hx).ne') (by
        rwa [additiveAExtendedEndpointFastExpressions_eval C P A hA right v hx])

end Hilbert16.RawPackets
