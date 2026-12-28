import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogDerivativeIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogPartials
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.NestedGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PositiveTerminalGraphs
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # All old derivatives on the single extended endpoint graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs
open scoped Topology

def terminalExtensionBranchCoordinate {a d r : ℕ} (j : Fin (d + r)) :
    CallFreeTerminalExpression ((a + d) + r) :=
  Fin.addCases (fun i => .coordinate ((i.natAdd a).castAdd r)) (fun i => .coordinate (i.natAdd (a + d))) j

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveAExtendedEndpointBranchCoordinate_eval (A : ℝ) (hA : 1 < A) (j : Fin (3 + 2)) (x : Space a) :
    (terminalExtensionBranchCoordinate j).eval (additiveAEndpointGraphLift C A x) =
      (additiveAExtendedEndpointGraph C A hA).branch x j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [terminalExtensionBranchCoordinate, Fin.addCases_left, TerminalExpression.eval,
      additiveAEndpointGraphLift, terminalGraphLift, terminalBranchLift, Fin.append_left, Fin.append_right]
    change _ = Fin.append (additiveAActionLogBranch C A x) _ (i.castAdd 2)
    rw [Fin.append_left]
  · simp only [terminalExtensionBranchCoordinate, Fin.addCases_right, TerminalExpression.eval,
      additiveAEndpointGraphLift, terminalGraphLift, Fin.append_right]
    change _ = Fin.append (additiveAActionLogBranch C A x) _ (i.natAdd 3)
    rw [Fin.append_right]
    rfl

def additiveAExtendedEndpointBranchJet {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (word : List (Fin a)) (j : Fin (3 + 2)) : TerminalExpression P :=
  terminalFlattenExpression P (terminalNestedGraphJet (additiveAActionLogPartialExpressions C A)
    (additiveAEndpointRatioExpressions C A) word (terminalExtensionBranchCoordinate j))

theorem additiveAExtendedEndpointBranchJet_regular {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (hA : 1 < A) (word : List (Fin a)) (j : Fin (3 + 2))
    {z : Space (a + (3 + 2))} (hz : z ∈ (additiveAExtendedEndpointGraph C A hA).ambient) :
    (additiveAExtendedEndpointBranchJet C P A word j).RegularAt z := by
  apply (terminalFlattenExpression_regular _ _ _).mpr
  have hr := additiveAExtendedEndpointGraph_ratio_ambient C A hA hz
  apply terminalNestedGraphJet_regular
  · exact fun i k => additiveAActionLogPartialExpressions_regular C A i _ hr.1.1 k
  · exact additiveAEndpointRatioExpressions_regular C A _ hr.1.1
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [terminalExtensionBranchCoordinate, TerminalExpression.RegularAt]

/-- Every coordinate of the single actual graph branch has a finite
old independent jet formula on its whole open ambient domain.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem additiveAExtendedEndpointBranchJet_eval {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (hA : 1 < A) (word : List (Fin a)) (j : Fin (3 + 2))
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (additiveAExtendedEndpointBranchJet C P A word j).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
        independentJet word (fun y => (additiveAExtendedEndpointGraph C A hA).branch y j) x := by
  rw [additiveAExtendedEndpointBranchJet, terminalFlattenExpression_eval, additiveAExtendedEndpointGraph_flatten]
  have hgraph (y : Space a) (hy : y ∈ additiveAMiddleCutDomain C A) :=
    ((additiveAActionLogGraph C A hA).tied y hy).1
  have h := terminalNestedGraphJet_eval (additiveAActionLogBranch C A)
    (additiveAActionLogPartialExpressions C A) (additiveAEndpointRatioExpressions C A) word
    (terminalExtensionBranchCoordinate j) (additiveAMiddleCutDomain C A) (additiveAMiddleCutDomain_open C A)
    (additiveAActionLogBranch_analytic C A hA)
    (fun y hy i k => additiveAActionLogPartialExpressions_regular C A i _ (hgraph y hy) k)
    (fun y hy i k => congrFun (additiveAActionLogPartialExpressions_derivative C A hA i hy) k)
    (fun y hy => additiveAEndpointRatioExpressions_regular C A _ (hgraph y hy))
    (fun _ _ => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp [terminalExtensionBranchCoordinate, TerminalExpression.RegularAt]) x hx
  refine h.trans (Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word _ _ x ?_)
  exact Filter.Eventually.of_forall fun y => additiveAExtendedEndpointBranchCoordinate_eval C A hA j y

def additiveAExtendedEndpointPartials {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (i : Fin a) (j : Fin (3 + 2)) : TerminalExpression P :=
  additiveAExtendedEndpointBranchJet C P A [i] j

theorem additiveAExtendedEndpointPartials_derivative {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (hA : 1 < A) (i : Fin a) (j : Fin (3 + 2))
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (additiveAExtendedEndpointPartials C P A i j).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
        fderiv ℝ (additiveAExtendedEndpointGraph C A hA).branch x (Pi.single i 1) j := by
  have h := additiveAExtendedEndpointBranchJet_eval C P A hA [i] j hx
  change _ = fderiv ℝ (fun y => (additiveAExtendedEndpointGraph C A hA).branch y j) x (Pi.single i 1) at h
  refine h.trans ?_
  exact (Hilbert16.TerminalRecords.fderiv_pi_component _ x (Pi.single i 1) j
    (fun k => (analyticAt_pi_iff.mp ((additiveAExtendedEndpointGraph C A hA).branch_analytic x hx) k).differentiableAt)).symm

end Hilbert16.RawPackets
