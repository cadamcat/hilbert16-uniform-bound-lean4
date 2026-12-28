import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ActionLogSolve
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ActionLogTriangular
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogPartials
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphDirection
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # The finite implicit formulas are the actual old action derivatives -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.MatchingSystems Hilbert16.Graphs

theorem terminalOldBasis {a d : ℕ} (i : Fin a) :
    Fin.append (Pi.single i (1 : ℝ)) (0 : Space d) = Pi.single (i.castAdd d) 1 := by
  ext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp [Pi.single_apply]
  · have hne : j.natAdd a ≠ i.castAdd d := by
      intro h
      have hval := congrArg Fin.val h
      change a + j.val = i.val at hval
      omega
    simp [Pi.single_apply, hne, Ne.symm hne]

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveAActionLogOldPartial_direction (A : ℝ) (i : Fin a) (z : Space (a + 3)) :
    (fun j => (additiveAActionLogOldPartial C A i j).eval z) =
      fderiv ℝ (additiveAActionLogEquation C A) z (Fin.append (Pi.single i 1) 0) := by
  rw [terminalOldBasis]
  ext j
  have hfun : (additiveAActionLogExpressions C A j).eval = fun z => additiveAActionLogEquation C A z j :=
    funext fun z => additiveAActionLogExpressions_eval C A z j
  rw [additiveAActionLogOldPartial, TerminalExpression.eval_partialDeriv _ _
    (additiveAActionLogExpressions_regular C A z j), hfun]
  exact (Hilbert16.TerminalRecords.fderiv_pi_component _ z _ j
    (fun j => (analyticAt_pi_iff.mp (additiveAActionLogEquation_analytic C A z (mem_univ z)) j).differentiableAt)).symm

/-- The actual logarithmic branches satisfy the differentiated action
equations on the open old independent domain. Solving their nonzero
triangular Jacobian gives the declared finite formulas, including all old
coefficient, clock and endpoint chain terms.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem additiveAActionLogPartialExpressions_derivative (A : ℝ) (hA : 1 < A)
    (i : Fin a) {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (fun j => (additiveAActionLogPartialExpressions C A i j).eval
      (terminalBranchLift (additiveAActionLogBranch C A) x)) =
      fderiv ℝ (additiveAActionLogBranch C A) x (Pi.single i 1) := by
  let G := additiveAActionLogGraph C A hA
  let z := terminalBranchLift (additiveAActionLogBranch C A) x
  have hdir := terminalRegularGraph_direction G x (Pi.single i 1) hx
  have hfun : (fun y => G.equation (Fin.append x y)) =
      actionLogEquation (C.layout x).1 ((C.layout x).2.2.1 * (C.layout x).1)
        (C.layout x).2.1 ((C.layout x).2.1 / A) :=
    funext (additiveAActionLogEquation_append C A x)
  rw [hfun, (actionLogEquation_hasFDerivAt _ _ _ _ _).fderiv] at hdir
  change fderiv ℝ (additiveAActionLogEquation C A) z (Fin.append (Pi.single i 1) 0) +
      actionLogJacobian (Real.exp (additiveAActionLogBranch C A x 0))
        ((C.layout x).2.2.1 * (C.layout x).1)
        (Real.exp (additiveAActionLogBranch C A x 1) + (C.layout x).2.2.1 * (C.layout x).1)
        (Real.exp (additiveAActionLogBranch C A x 2) + (C.layout x).2.2.1 * (C.layout x).1)
        (fderiv ℝ (additiveAActionLogBranch C A) x (Pi.single i 1)) = 0 at hdir
  have hz : z ∈ additiveAActionLogAmbient C A := (G.tied x hx).1
  have hs := additiveAActionLogAmbient_slopes C A hz
  have hfirst : firstBlockCLM a 3 z = x := by simp [z, terminalBranchLift, firstBlockCLM]
  have hcoord (j : Fin 3) : z (j.natAdd a) = additiveAActionLogBranch C A x j :=
    Fin.append_right _ _ j
  rw [← additiveAActionLogOldPartial_direction C A i z] at hdir
  rw [additiveAActionLogPartialExpressions_eval, hfirst]
  simp only [hcoord] at hs
  rw [hfirst] at hs
  simp only [terminalBranchLift, Fin.append_right]
  exact actionLogSolve_unique _ _ _ _ _ _ (Real.exp_pos _).ne' hs.1.ne' hs.2.ne' hdir

end Hilbert16.RawPackets
