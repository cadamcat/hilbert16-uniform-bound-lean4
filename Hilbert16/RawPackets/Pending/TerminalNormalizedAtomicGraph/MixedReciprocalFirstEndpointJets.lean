import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Every old independent jet of the actual first endpoint arguments -/

set_option autoImplicit false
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

def mixedReciprocalFirstEndpointJet (A : ℝ) (word : List (Fin a)) (j : Fin a) :
    CallFreeTerminalExpression (a+2) :=
  terminalGraphJet (mixedReciprocalRatios C) word (mixedReciprocalFirstEndpointExpressions C A j)

theorem mixedReciprocalFirstEndpointJet_regular (A : ℝ) (word : List (Fin a)) (j : Fin a)
    {x : Space a} (hx : x ∈ K.domain) :
    (mixedReciprocalFirstEndpointJet C A word j).RegularAt
      (terminalGraphLift (mixedReciprocalRatios C) x) :=
  terminalGraphJet_regular _ word _ x (mixedReciprocalRatios_regular C hx)
    (mixedReciprocalFirstEndpointExpressions_regular C A _ j)

/-- Old independent jets are differentiated on the original open
admitted domain. The only old solution value in the first endpoint's
input is eliminated by its initial-value identity.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem mixedReciprocalFirstEndpointJet_eval (A : ℝ) (word : List (Fin a)) (j : Fin a)
    {x : Space a} (hx : x ∈ K.domain) :
    (mixedReciprocalFirstEndpointJet C A word j).eval
      (terminalGraphLift (mixedReciprocalRatios C) x) =
        independentJet word (fun y => mixedDampedEndpointArguments C A true y j) x := by
  have hj := terminalGraphJet_eval (mixedReciprocalRatios C) word
    (mixedReciprocalFirstEndpointExpressions C A j) K.domain K.domain_open
    (fun _ hy => mixedReciprocalRatios_regular C hy)
    (fun _ _ => mixedReciprocalFirstEndpointExpressions_regular C A _ j) x hx
  refine hj.trans (Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word _ _ x ?_)
  exact Eventually.mono (K.domain_open.mem_nhds hx) fun y hy =>
    congrFun (mixedReciprocalFirstEndpointExpressions_eval C A hy) j

end Hilbert16.RawPackets
