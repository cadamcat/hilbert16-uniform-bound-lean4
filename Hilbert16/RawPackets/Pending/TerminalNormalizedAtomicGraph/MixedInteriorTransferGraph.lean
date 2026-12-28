import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInteriorCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastTransferProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
/-! # The full mixed transfer identity on an actual open original domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

abbrev MixedFullTransferExtra (a : ℕ) (S : MixedSpec) (rfirst rlast : ℕ) :=
  (MixedLastArgumentExtra a S rfirst+rlast)+1

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {words : Finset (List (Fin a))} {sequence : ℕ → Space a} {limit : Space a}
  (V : MixedDampedPreparedSource C sequence limit)

/-- All three actual pieces share one sequential open original base.
The independent ambient and finite equation family are preserved when
requiring the reciprocal cut to be interior. Source: 10-terminal.tex:890–945;
11-counting.tex:724–778. -/
def mixedInteriorTransferGraph (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words) (hzero : [] ∈ words) :=
  let G := mixedLastTransferGraph C V swapped Rfirst Rlast hzero
  terminalRegularGraphOn G (G.base ∩ mixedInteriorCutDomain C V.cut)
    (G.base_open.inter (mixedInteriorCutDomain_open C V.cut)) (fun _ hx => hx.1)

theorem mixedInteriorTransferGraph_base_of_actual (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedLastPullbackGraph C V swapped Rfirst Rlast hzero).base)
    (hcut : mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1 < 1/2) :
    x ∈ (mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero).base := by
  have hb := (mixedLastPullbackGraph_base C V swapped Rfirst Rlast hzero x hcut).mp hx
  have hold := ((mixedFirstPullbackGraph_base C V.cut Rfirst hzero x).mp hb.1.1).1
  exact ⟨hx,hold,hcut⟩

def mixedInteriorTransferValue (Rfirst Rlast : KernelJetRewriting K words) :
    TerminalExpression (mixedLastTransferCalls C V Rfirst Rlast) :=
  .coordinate (terminalExtensionNewEmbedding a (MixedLastArgumentExtra a S Rfirst.extra+Rlast.extra) 1 0)

/-- The final scalar is the full original transfer at EVERY point of
its open original base. This exact identity supplies the original
independent derivatives before graph specialization.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem mixedInteriorTransferValue_eval (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {x : Space a}
    (hx : x ∈ (mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero).base) :
    (mixedInteriorTransferValue C V Rfirst Rlast).eval
      (Fin.append x ((mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero).branch x)) = K.transfer x := by
  change (fun j => (Fin.append x ((mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero).branch x))
    (terminalExtensionNewEmbedding a (MixedLastArgumentExtra a S Rfirst.extra+Rlast.extra) 1 j)) 0 = _
  rw [terminalExtensionNewEmbedding_projection]
  simp only [terminalExtensionNewProjection,ContinuousLinearMap.comp_apply,terminal_lastBlock_append]
  change lastBlockCLM _ 1 ((mixedLastTransferGraph C V swapped Rfirst Rlast hzero).branch x) 0 = _
  rw [mixedLastTransferGraph_branch_actual C V swapped Rfirst Rlast hzero hx.1 hx.2.2,
    terminal_lastBlock_append]

theorem mixedInteriorTransferEquations_finite (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {z : Space (a+MixedFullTransferExtra a S Rfirst.extra Rlast.extra)}
    (hz : z ∈ (mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero).ambient) :
    ∀ j, (mixedLastTransferEquations C V swapped Rfirst Rlast hzero j).RegularAt z ∧
      (mixedLastTransferEquations C V swapped Rfirst Rlast hzero j).eval z =
        (mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero).equation z j :=
  mixedLastTransferEquations_finite C V swapped Rfirst Rlast hzero hz

theorem mixedInteriorTransferCalls_admitted (swapped : Bool) (Rfirst Rlast : KernelJetRewriting K words)
    (hzero : [] ∈ words) {z : Space (a+MixedFullTransferExtra a S Rfirst.extra Rlast.extra)}
    (hz : z ∈ (mixedInteriorTransferGraph C V swapped Rfirst Rlast hzero).ambient) :
    ∀ j, (mixedLastTransferCalls C V Rfirst Rlast j).arguments z ∈
      (mixedLastTransferCalls C V Rfirst Rlast j).primitive.kernel.domain :=
  mixedLastTransferCalls_admitted C V swapped Rfirst Rlast hzero hz

end Hilbert16.RawPackets
