import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBothLargeRatioData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedActualOrdinaryRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleRegime
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedReindex
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedStateSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # One source and compatible actual mixed middle call rooms -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

def MixedDampedPreparedSource.MiddleCallRoom
    (V : MixedDampedPreparedSource C sequence limit) : Prop :=
  ∃ Q : MixedAuxiliaryRegimeSelection C sequence,
    (∀ n, mixedReciprocalCut V.cut (C.layout (sequence (Q.subsequence n))).1
      (C.layout (sequence (Q.subsequence n))).2.1 < 1/2 ∧
      mixedDampedMiddleArguments (S := S) C V.cut (sequence (Q.subsequence n)) ∈
        V.source.room.kernel.domain) ∧
    Nonempty (LargeTerminalCallRoom V.middleCall
      (fun n => mixedDampedMiddleAnchor C V.cut Q.swapped (sequence (Q.subsequence n))))

/-- Fix the actual auxiliary graph first, and only then select the
ordinary middle limit. Reindexing retains the identical source and cut.
The result has a full independent room, actual large-clock regime and
the auxiliary graph on the same enlarged anchors. No choice of an
intersection of unrelated subsequences is required.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_damped_actual_middle_call_room
    (V : MixedDampedPreparedSource C sequence limit)
    (margins : MixedDampedCutStateMargins C V) (admitted : ∀ n, sequence n ∈ K.domain)
    (data : MixedBothLargeRatioData C sequence) : V.MiddleCallRoom := by
  obtain ⟨Q⟩ := mixed_auxiliary_regime_selection C sequence admitted data
  let W := V.reindex Q.subsequence Q.strictMono
  have wm : MixedDampedCutStateMargins C W := V.reindex_state_margins margins _ Q.strictMono
  obtain ⟨σ,hσ,ξ,r,hr,hconv,htail,hball⟩ :=
    mixed_damped_actual_middle_ordinary_room W wm Q.admitted
  let Q' := Q.reindex σ hσ
  have tail (n : ℕ) :
      mixedReciprocalCut V.cut (C.layout (sequence (Q'.subsequence n))).1
        (C.layout (sequence (Q'.subsequence n))).2.1 < 1/2 ∧
      mixedDampedMiddleArguments (S := S) C V.cut (sequence (Q'.subsequence n)) ∈
        V.source.room.kernel.domain := htail n
  exact ⟨Q',tail,mixed_damped_middle_independent_call_room V Q' (fun n => (tail n).1)
    ξ r hr hconv hball⟩

theorem mixedDampedMiddleAnchor_old_graph (C : MixedCertificate K S) (A : ℝ)
    (swapped : Bool) (x : Space a) :
    firstBlockCLM (a+1) (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))
      (mixedDampedMiddleAnchor C A swapped x) =
        Fin.append x ((mixedAuxiliaryGraph C swapped).branch x) := by
  ext j
  exact Fin.append_left _ _ j

/-- The old argument block carries the same actual regular graph and
its exact equation at every selected middle anchor. This asserts no
analytic representation of a moving-time state before subdivision.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedDampedMiddleAnchor_old_graph_tied (C : MixedCertificate K S) (A : ℝ)
    (swapped : Bool) (x : Space a) (hx : x ∈ K.domain) :
    let old := firstBlockCLM (a+1) (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))
      (mixedDampedMiddleAnchor C A swapped x)
    old ∈ (mixedAuxiliaryGraph C swapped).ambient ∧
      (mixedAuxiliaryGraph C swapped).equation old = 0 := by
  dsimp only
  rw [mixedDampedMiddleAnchor_old_graph]
  exact (mixedAuxiliaryGraph C swapped).tied x hx

end Hilbert16.RawPackets
