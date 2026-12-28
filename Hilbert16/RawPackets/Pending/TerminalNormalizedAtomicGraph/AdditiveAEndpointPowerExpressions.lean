import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointActionControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddlePhysicalEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
/-! # Signed slow powers as finite expressions on positive ratio coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs

def terminalCoordinateRatioExponential {D : ℕ} (j k : Fin D) (β : ℚ) : CallFreeTerminalExpression D :=
  .affineExponential 0 (Pi.single j (β : ℝ) + Pi.single k (-(β : ℝ)))

theorem terminalCoordinateRatioExponential_eval {D : ℕ} (j k : Fin D) (β : ℚ) (z : Space D) :
    (terminalCoordinateRatioExponential j k β).eval z = Real.exp ((β : ℝ) * (z j - z k)) := by
  simp only [terminalCoordinateRatioExponential, TerminalExpression.eval, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, Pi.single_apply]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_add]
  congr 1
  ring

def additiveAEndpointLiftExpression {a : ℕ} (e : CallFreeTerminalExpression (a + 3)) :
    CallFreeTerminalExpression ((a + 3) + 2) := liftCallFreeTerminal _ (Fin.castAddEmb 2) e

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveAEndpointLiftExpression_eval (A : ℝ) (e : CallFreeTerminalExpression (a + 3)) (x : Space a) :
    (additiveAEndpointLiftExpression e).eval (additiveAEndpointGraphLift C A x) =
      e.eval (terminalBranchLift (additiveAActionLogBranch C A) x) := by
  rw [additiveAEndpointLiftExpression, liftCallFreeTerminal_eval]
  congr 1
  ext j
  exact Fin.append_left _ _ j

def additiveAEndpointPowerExpression (_C : AdditiveACertificate K S) (right : Bool) (j : Fin S.slow.count) :
    CallFreeTerminalExpression ((a + 3) + 2) :=
  if S.slow.exponent j < 0 then
    if right then additiveAEndpointLiftExpression
      (terminalCoordinateRatioExponential ((2 : Fin 3).natAdd a) ((0 : Fin 3).natAdd a) (S.slow.exponent j))
    else .constant 1
  else .rationalPower ((if right then (1 : Fin 2) else 0).natAdd (a + 3)) (S.slow.exponent j)

theorem additiveAEndpointPowerExpression_regular (A : ℝ) (right : Bool) (j : Fin S.slow.count)
    {z : Space ((a + 3) + 2)} (hz : z ∈ (additiveAEndpointRatioGraph C A).ambient) :
    (additiveAEndpointPowerExpression C right j).RegularAt z := by
  unfold additiveAEndpointPowerExpression
  by_cases hn : S.slow.exponent j < 0
  · rw [if_pos hn]
    cases right
    · trivial
    · exact (liftCallFreeTerminal_regular _ _ _ _).mpr trivial
  · rw [if_neg hn]
    exact additiveAEndpointRatioGraph_positive C A hz right

/-- Negative powers use fixed affine shifts of the actual log scales;
positive powers use the two positive ratio coordinates. No positive
ratio is required to stay away from zero along the sequence.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem additiveAEndpointPowerExpression_eval (A : ℝ) (hA : 1 < A) (right : Bool)
    (j : Fin S.slow.count) {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (additiveAEndpointPowerExpression C right j).eval (additiveAEndpointGraphLift C A x) =
      Real.rpow (if S.slow.exponent j < 0 then additiveAEndpointInner C A right x / (C.layout x).1
        else (additiveAEndpointInner C A right x + additiveAEndpointActionLength C A right x) / (C.layout x).2.1)
          (S.slow.exponent j : ℝ) := by
  have hq := (additiveAAction_admitted C hx.1).1
  have hp := additiveAMiddleCutDomain_endpoints C A hA hx
  have hm := hq.trans (hp.1.trans hp.2.1)
  by_cases hn : S.slow.exponent j < 0
  · simp only [additiveAEndpointPowerExpression, if_pos hn]
    cases right
    · simp [additiveAEndpointInner, hq.ne', TerminalExpression.eval]
    · rw [if_pos rfl, additiveAEndpointLiftExpression_eval, terminalCoordinateRatioExponential_eval]
      simp only [terminalBranchLift, Fin.append_right, additiveAActionLogBranch,
        Matrix.cons_val_zero, Matrix.cons_val_two]
      change Real.exp ((S.slow.exponent j : ℝ) *
        (Real.log (additiveAMiddlePhysicalOuter C A x) - Real.log (C.layout x).1)) = _
      rw [additiveAEndpointInner, if_pos rfl, Real.rpow_eq_pow, Real.rpow_def_of_pos (div_pos hm hq), Real.log_div hm.ne' hq.ne']
      congr 1
      ring
  · simp only [additiveAEndpointPowerExpression, if_neg hn, TerminalExpression.eval,
      additiveAEndpointGraphLift, terminalGraphLift, Fin.append_right, terminalExplicitBranch]
    cases right <;> exact congrArg (fun r : ℝ => Real.rpow r (S.slow.exponent j : ℝ))
      (additiveAEndpointRatioExpression_eval C A hA _ hx)

end Hilbert16.RawPackets
