import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointTerminalJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.ComplexActionField
/-! # Separate slow parameters and clocks on the actual endpoint graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

theorem terminalActionParameter_eq_snoc {o c : ℕ} (p : Space o) (χ : Space c)
    (δ M T : ℝ) : actionParameter p χ δ M T = Fin.snoc (slowActionParameter p χ δ M) T := by
  have h : ![δ, M, T] = Fin.snoc ![δ, M] T := by
    ext j
    fin_cases j <;> rfl
  simp only [actionParameter, slowActionParameter, h, Fin.append_snoc]

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))

def additiveAExtendedEndpointClockExpression (A : ℝ) (right : Bool) : TerminalExpression P :=
  additiveAExtendedEndpointParameterExpressions C P A right (Fin.last (S.ordinaryDimension + S.slow.count + 2))

def additiveAExtendedEndpointSlowExpressions (A : ℝ) (right : Bool) :
    Fin (S.ordinaryDimension + S.slow.count + 2) → TerminalExpression P :=
  Fin.init (additiveAExtendedEndpointParameterExpressions C P A right)

theorem additiveAExtendedEndpointClockExpression_regular (A : ℝ) (hA : 1 < A) (right : Bool)
    {z : Space (a + (3 + 2))} (hz : z ∈ (additiveAExtendedEndpointGraph C A hA).ambient) :
    (additiveAExtendedEndpointClockExpression C P A right).RegularAt z :=
  additiveAExtendedEndpointParameterExpressions_regular C P A hA right _ hz

theorem additiveAExtendedEndpointSlowExpressions_regular (A : ℝ) (hA : 1 < A) (right : Bool)
    {z : Space (a + (3 + 2))} (hz : z ∈ (additiveAExtendedEndpointGraph C A hA).ambient) :
    ∀ j, (additiveAExtendedEndpointSlowExpressions C P A right j).RegularAt z :=
  fun j => additiveAExtendedEndpointParameterExpressions_regular C P A hA right j.castSucc hz

theorem additiveAExtendedEndpointClockExpression_eval (A : ℝ) (hA : 1 < A) (right : Bool)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (additiveAExtendedEndpointClockExpression C P A right).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
        additiveAEndpointActionLength C A right x := by
  have h := congrFun (additiveAExtendedEndpointParameterExpressions_eval C P A hA right hx)
    (Fin.last (S.ordinaryDimension + S.slow.count + 2))
  change _ = actionParameter _ _ _ _ _ _ at h
  rw [terminalActionParameter_eq_snoc, Fin.snoc_last] at h
  exact h

/-- Removing only the separate clock slot retains every independent
ordinary, amplitude, damping and ratio argument of the actual source.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem additiveAExtendedEndpointSlowExpressions_eval (A : ℝ) (hA : 1 < A) (right : Bool)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (fun j => (additiveAExtendedEndpointSlowExpressions C P A right j).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) =
        additiveAEndpointSlowParameters C A right x := by
  have h := congrArg Fin.init (additiveAExtendedEndpointParameterExpressions_eval C P A hA right hx)
  change _ = Fin.init (actionParameter _ _ _ _ _) at h
  rw [terminalActionParameter_eq_snoc, Fin.init_snoc] at h
  exact h

end Hilbert16.RawPackets
