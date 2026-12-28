import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateDerivatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalFirstEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # The actual first endpoint argument vector as a regular triangular graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.MatchingSystems

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedReciprocalRatioPartials (i : Fin a) (j : Fin 2) : CallFreeTerminalExpression (a+2) :=
  mixedReciprocalOldExpression (TerminalExpression.partialDeriv i (mixedReciprocalRatios C j))

theorem mixedReciprocalRatioPartials_regular {z : Space (a+2)}
    (hz : z ∈ (mixedReciprocalRatioGraph C).ambient) (i : Fin a) (j : Fin 2) :
    (mixedReciprocalRatioPartials C i j).RegularAt z :=
  mixedReciprocalOldExpression_regular _ z
    (TerminalExpression.regularAt_partialDeriv _ _ (mixedReciprocalRatios_regular C hz j))

theorem mixedReciprocalRatioPartials_eval {x : Space a} (hx : x ∈ K.domain) (i : Fin a) (j : Fin 2) :
    (mixedReciprocalRatioPartials C i j).eval
      (Fin.append x ((mixedReciprocalRatioGraph C).branch x)) =
        fderiv ℝ (mixedReciprocalRatioGraph C).branch x (Pi.single i 1) j := by
  change (mixedReciprocalRatioPartials C i j).eval (terminalGraphLift (mixedReciprocalRatios C) x) = _
  rw [mixedReciprocalRatioPartials,mixedReciprocalOldExpression_eval C,
    TerminalExpression.eval_partialDeriv _ _ (mixedReciprocalRatios_regular C hx j)]
  exact (Hilbert16.TerminalRecords.fderiv_pi_component (mixedReciprocalRatioGraph C).branch x
    (Pi.single i 1) j (fun k => (analyticAt_pi_iff.mp
      ((mixedReciprocalRatioGraph C).branch_analytic x hx) k).differentiableAt)).symm

def mixedReciprocalFirstArgumentGraph (A : ℝ) : RegularGraph a (2+a) :=
  terminalExpressionGraphExtension (mixedReciprocalRatioGraph C)
    (mixedReciprocalFirstEndpointExpressions C A)
    (fun z _ j => mixedReciprocalFirstEndpointExpressions_regular C A z j)

theorem mixedReciprocalFirstArgumentGraph_branch (A : ℝ) {x : Space a} (hx : x ∈ K.domain) :
    (mixedReciprocalFirstArgumentGraph C A).branch x =
      Fin.append ((mixedReciprocalRatioGraph C).branch x) (mixedDampedEndpointArguments C A true x) := by
  rw [mixedReciprocalFirstArgumentGraph,terminalExpressionGraphExtension_branch]
  apply congrArg (Fin.append ((mixedReciprocalRatioGraph C).branch x))
  exact mixedReciprocalFirstEndpointExpressions_eval C A hx

def mixedReciprocalFirstArgumentEquations (A : ℝ) :=
  terminalStateEquationExpressions (mixedReciprocalRatioEquations C)
    (mixedReciprocalFirstEndpointExpressions C A)

theorem mixedReciprocalFirstArgumentEquations_finite (A : ℝ)
    {z : Space (a+(2+a))} (hz : z ∈ (mixedReciprocalFirstArgumentGraph C A).ambient) :
    ∀ j, (mixedReciprocalFirstArgumentEquations C A j).RegularAt z ∧
      (mixedReciprocalFirstArgumentEquations C A j).eval z =
        (mixedReciprocalFirstArgumentGraph C A).equation z j :=
  terminalStateEquationExpressions_finite (mixedReciprocalRatioGraph C) (mixedReciprocalRatioEquations C)
    (fun _ hy => mixedReciprocalRatioEquations_finite C hy)
    (mixedReciprocalFirstEndpointExpressions C A)
    (fun z _ j => mixedReciprocalFirstEndpointExpressions_regular C A z j) z hz

def mixedReciprocalFirstArgumentPartials (A : ℝ) :=
  terminalStateBranchPartials (mixedReciprocalRatioPartials C) (mixedReciprocalFirstEndpointExpressions C A)

theorem mixedReciprocalFirstArgumentPartials_regular (A : ℝ)
    {z : Space (a+(2+a))} (hz : z ∈ (mixedReciprocalFirstArgumentGraph C A).ambient)
    (i : Fin a) (j : Fin (2+a)) :
    (mixedReciprocalFirstArgumentPartials C A i j).RegularAt z :=
  terminalStateBranchPartials_regular _ _ z
    (fun i j => mixedReciprocalRatioPartials_regular C hz i j)
    (fun j => mixedReciprocalFirstEndpointExpressions_regular C A _ j) i j

theorem mixedReciprocalFirstArgumentPartials_eval (A : ℝ) {x : Space a} (hx : x ∈ K.domain)
    (i : Fin a) (j : Fin (2+a)) :
    (mixedReciprocalFirstArgumentPartials C A i j).eval
      (Fin.append x ((mixedReciprocalFirstArgumentGraph C A).branch x)) =
        fderiv ℝ (mixedReciprocalFirstArgumentGraph C A).branch x (Pi.single i 1) j :=
  terminalStateBranchPartials_derivative (mixedReciprocalRatioGraph C) (mixedReciprocalRatioPartials C)
    (fun _ hy => mixedReciprocalRatioPartials_eval C hy)
    (mixedReciprocalFirstEndpointExpressions C A)
    (fun z _ j => mixedReciprocalFirstEndpointExpressions_regular C A z j) hx i j

def mixedReciprocalFirstArgumentBranchJet (A : ℝ) (word : List (Fin a)) (j : Fin (2+a)) :=
  terminalBranchJet (mixedReciprocalFirstArgumentPartials C A) word (.coordinate (j.natAdd a))

theorem mixedReciprocalFirstArgumentBranchJet_regular (A : ℝ) (word : List (Fin a)) (j : Fin (2+a))
    {z : Space (a+(2+a))} (hz : z ∈ (mixedReciprocalFirstArgumentGraph C A).ambient) :
    (mixedReciprocalFirstArgumentBranchJet C A word j).RegularAt z :=
  terminalBranchJet_regular _ word _ z (mixedReciprocalFirstArgumentPartials_regular C A hz) trivial

/-- The first argument vector and both actual clock ratios share a
single finite regular graph. Every original independent derivative uses
its full triangular branch derivative before graph specialization.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem mixedReciprocalFirstArgumentBranchJet_eval (A : ℝ) (word : List (Fin a)) (j : Fin (2+a))
    {x : Space a} (hx : x ∈ K.domain) :
    (mixedReciprocalFirstArgumentBranchJet C A word j).eval
      (Fin.append x ((mixedReciprocalFirstArgumentGraph C A).branch x)) =
        independentJet word (fun y => (mixedReciprocalFirstArgumentGraph C A).branch y j) x := by
  simpa only [mixedReciprocalFirstArgumentBranchJet,TerminalExpression.eval,terminalBranchLift,Fin.append_right] using
    terminalBranchJet_eval (mixedReciprocalFirstArgumentGraph C A).branch
    (mixedReciprocalFirstArgumentPartials C A) word (.coordinate (j.natAdd a)) K.domain K.domain_open
    (mixedReciprocalFirstArgumentGraph C A).branch_analytic
    (fun _ hy => mixedReciprocalFirstArgumentPartials_regular C A
      ((mixedReciprocalFirstArgumentGraph C A).tied _ hy).1)
    (fun _ hy => mixedReciprocalFirstArgumentPartials_eval C A hy)
    (fun _ _ => trivial) x hx

end Hilbert16.RawPackets
