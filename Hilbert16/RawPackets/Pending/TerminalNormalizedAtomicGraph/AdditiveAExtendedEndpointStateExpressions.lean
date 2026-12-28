import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointArgumentComponents
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointTerminalJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
/-! # Finite and fast endpoint arguments with an independent input state -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))

def additiveAExtendedEndpointFiniteExpressions (A : ℝ) (right : Bool) (v : TerminalExpression P) :
    Fin (S.ordinaryDimension + S.slow.count + 3 + 1) → TerminalExpression P :=
  Fin.cons v (additiveAExtendedEndpointParameterExpressions C P A right)

def additiveAExtendedEndpointFastExpressions (A : ℝ) (right : Bool) (v : TerminalExpression P) :
    Fin ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1) → TerminalExpression P :=
  Fin.snoc (Fin.cons (.inv (additiveAExtendedEndpointClockExpression C P A right))
    (additiveAExtendedEndpointSlowExpressions C P A right)) v

theorem additiveAExtendedEndpointFiniteExpressions_regular (A : ℝ) (hA : 1 < A) (right : Bool)
    (v : TerminalExpression P) {z : Space (a + (3 + 2))}
    (hz : z ∈ (additiveAExtendedEndpointGraph C A hA).ambient) (hv : v.RegularAt z) :
    ∀ j, (additiveAExtendedEndpointFiniteExpressions C P A right v j).RegularAt z := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact hv
  · exact additiveAExtendedEndpointParameterExpressions_regular C P A hA right i hz

theorem additiveAExtendedEndpointFastExpressions_regular (A : ℝ) (hA : 1 < A) (right : Bool)
    (v : TerminalExpression P) {z : Space (a + (3 + 2))}
    (hz : z ∈ (additiveAExtendedEndpointGraph C A hA).ambient) (hv : v.RegularAt z)
    (hT : (additiveAExtendedEndpointClockExpression C P A right).eval z ≠ 0) :
    ∀ j, (additiveAExtendedEndpointFastExpressions C P A right v j).RegularAt z := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [additiveAExtendedEndpointFastExpressions, Fin.snoc_last] using hv
  · simp only [additiveAExtendedEndpointFastExpressions, Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k => ?_) i
    · exact ⟨additiveAExtendedEndpointClockExpression_regular C P A hA right hz, hT⟩
    · exact additiveAExtendedEndpointSlowExpressions_regular C P A hA right hz k

/-- All independent finite endpoint arguments are represented on the
same actual graph, for any input-state expression and actual call family.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem additiveAExtendedEndpointFiniteExpressions_eval (A : ℝ) (hA : 1 < A) (right : Bool)
    (v : TerminalExpression P) {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (fun j => (additiveAExtendedEndpointFiniteExpressions C P A right v j).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) =
        additiveAEndpointFiniteStateArguments C A right
          (x, v.eval (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) := by
  let z := Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)
  change ((fun e : TerminalExpression P => e.eval z) ∘ Fin.cons _ _) = _
  rw [Fin.comp_cons]
  change (Fin.cons (v.eval z) (fun j => (additiveAExtendedEndpointParameterExpressions C P A right j).eval z) :
    Space (S.ordinaryDimension + S.slow.count + 3 + 1)) = _
  rw [additiveAExtendedEndpointParameterExpressions_eval C P A hA right hx]
  rfl

theorem additiveAExtendedEndpointFastExpressions_eval (A : ℝ) (hA : 1 < A) (right : Bool)
    (v : TerminalExpression P) {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (fun j => (additiveAExtendedEndpointFastExpressions C P A right v j).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) =
        additiveAEndpointFastStateArguments C A right
          (x, v.eval (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) := by
  let z := Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)
  change ((fun e : TerminalExpression P => e.eval z) ∘ Fin.snoc _ _) = _
  rw [Fin.comp_snoc, Fin.comp_cons]
  simp only [TerminalExpression.eval]
  change (Fin.snoc (Fin.cons ((additiveAExtendedEndpointClockExpression C P A right).eval z)⁻¹
    (fun j => (additiveAExtendedEndpointSlowExpressions C P A right j).eval z)) (v.eval z) :
      Space ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) = _
  rw [additiveAExtendedEndpointClockExpression_eval C P A hA right hx,
    additiveAExtendedEndpointSlowExpressions_eval C P A hA right hx]
  rfl

theorem additiveAExtendedEndpointFastExpressions_branch_regular (A : ℝ) (hA : 1 < A) (right : Bool)
    (v : TerminalExpression P) {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A)
    (hv : v.RegularAt (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) :
    ∀ j, (additiveAExtendedEndpointFastExpressions C P A right v j).RegularAt
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) :=
  additiveAExtendedEndpointFastExpressions_regular C P A hA right v
    ((additiveAExtendedEndpointGraph C A hA).tied x hx).1 hv (by
      rw [additiveAExtendedEndpointClockExpression_eval C P A hA right hx]
      exact (additiveAEndpointActionLength_positive C A hA right hx).ne')

end Hilbert16.RawPackets
