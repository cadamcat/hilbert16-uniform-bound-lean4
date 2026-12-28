import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointArgumentComponents
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointTerminalJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ProjectedEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ProjectedEndpointRegularity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
/-! # Exact endpoint argument identities after transporting the old coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a D calls : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  (P : Fin calls → PrimitiveCall D) (ι : Fin (a + (3 + 2)) ↪ Fin D)
  (A : ℝ) (hA : 1 < A) (right : Bool) {z : Space D} {x : Space a}
  (hx : x ∈ additiveAMiddleCutDomain C A)
  (hproj : (fun j => z (ι j)) = Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))

include hA hx hproj

theorem additiveAProjectedEndpointClock_eval :
    (additiveAProjectedEndpointClock C P ι A right).eval z = additiveAEndpointActionLength C A right x := by
  rw [additiveAProjectedEndpointClock, liftCallFreeTerminal_eval, hproj]
  exact additiveAExtendedEndpointClockExpression_eval C Fin.elim0 A hA right hx

theorem additiveAProjectedEndpointParameters_eval :
    (fun j => (additiveAProjectedEndpointParameters C P ι A right j).eval z) =
      additiveAEndpointActionParameters C A right x := by
  have heq : (fun j => (additiveAProjectedEndpointParameters C P ι A right j).eval z) =
      (fun j => (additiveAExtendedEndpointParameterExpressions C Fin.elim0 A right j).eval
        (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) := by
    funext j
    rw [additiveAProjectedEndpointParameters, liftCallFreeTerminal_eval, hproj]
  exact heq.trans (additiveAExtendedEndpointParameterExpressions_eval C Fin.elim0 A hA right hx)

theorem additiveAProjectedEndpointSlow_eval :
    (fun j => (additiveAProjectedEndpointSlow C P ι A right j).eval z) =
      additiveAEndpointSlowParameters C A right x := by
  have heq : (fun j => (additiveAProjectedEndpointSlow C P ι A right j).eval z) =
      (fun j => (additiveAExtendedEndpointSlowExpressions C Fin.elim0 A right j).eval
        (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) := by
    funext j
    rw [additiveAProjectedEndpointSlow, liftCallFreeTerminal_eval, hproj]
  exact heq.trans (additiveAExtendedEndpointSlowExpressions_eval C Fin.elim0 A hA right hx)

/-- The new independent state is used in the actual finite and fast
argument tuples; no old-input specialization is made.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem additiveAProjectedEndpointFinite_eval (v : TerminalExpression P) :
    (fun j => (additiveAProjectedEndpointFinite C P ι A right v j).eval z) =
      additiveAEndpointFiniteStateArguments C A right (x, v.eval z) := by
  change ((fun e : TerminalExpression P => e.eval z) ∘ Fin.cons _ _) = _
  rw [Fin.comp_cons]
  change (Fin.cons (v.eval z) (fun j => (additiveAProjectedEndpointParameters C P ι A right j).eval z) :
    Space (S.ordinaryDimension + S.slow.count + 3 + 1)) = _
  rw [additiveAProjectedEndpointParameters_eval C P ι A hA right hx hproj]
  rfl

theorem additiveAProjectedEndpointFast_eval (v : TerminalExpression P) :
    (fun j => (additiveAProjectedEndpointFast C P ι A right v j).eval z) =
      additiveAEndpointFastStateArguments C A right (x, v.eval z) := by
  change ((fun e : TerminalExpression P => e.eval z) ∘ Fin.snoc _ _) = _
  rw [Fin.comp_snoc, Fin.comp_cons]
  simp only [TerminalExpression.eval]
  change (Fin.snoc (Fin.cons ((additiveAProjectedEndpointClock C P ι A right).eval z)⁻¹
    (fun j => (additiveAProjectedEndpointSlow C P ι A right j).eval z)) (v.eval z) :
      Space ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) = _
  rw [additiveAProjectedEndpointClock_eval C P ι A hA right hx hproj,
    additiveAProjectedEndpointSlow_eval C P ι A hA right hx hproj]
  rfl

theorem additiveAProjectedEndpointResidual_eval (D₀ : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (v : TerminalExpression P) :
    (fun j => (additiveAProjectedEndpointResidual C P ι A right D₀ op v j).eval z) =
      additiveAEndpointResidualStateArguments C A right D₀ op (x, v.eval z) := by
  change ((fun e : TerminalExpression P => e.eval z) ∘ Fin.snoc _ _) = _
  rw [Fin.comp_snoc, Fin.comp_cons]
  simp only [TerminalExpression.eval]
  have hp : ((fun e : TerminalExpression P => e.eval z) ∘
      Fin.append (additiveAProjectedEndpointSlow C P ι A right)
        (fun _ : Fin 1 => .mul (.constant D₀) (.inv (additiveAProjectedEndpointClock C P ι A right)))) =
      stableResidualParameter (additiveAEndpointSlowParameters C A right x)
        (D₀ / additiveAEndpointActionLength C A right x) := by
    ext j
    refine Fin.addCases (m := S.ordinaryDimension + S.slow.count + 2) (n := 1) (fun k => ?_) (fun k => ?_) j
    · simp only [Function.comp_apply, stableResidualParameter, Fin.append_left]
      exact congrFun (additiveAProjectedEndpointSlow_eval C P ι A hA right hx hproj) k
    · simp only [Function.comp_apply, stableResidualParameter, Fin.append_right, TerminalExpression.eval,
        additiveAProjectedEndpointClock_eval C P ι A hA right hx hproj, div_eq_mul_inv]
  rw [hp, additiveAProjectedEndpointClock_eval C P ι A hA right hx hproj,
    additiveAProjectedEndpointFast_eval C P ι A hA right hx hproj]
  rfl

end Hilbert16.RawPackets
