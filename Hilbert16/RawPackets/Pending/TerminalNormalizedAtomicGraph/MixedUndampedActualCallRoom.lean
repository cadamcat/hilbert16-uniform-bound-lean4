import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualOrdinaryRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedIndependentCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeCone
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The original undamped source produces its compatible actual call room -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

def MixedUndampedPreparedSource.MiddleCallRoom
    (U : MixedUndampedPreparedSource C V limit r rates) : Prop :=
  ∃ Q : MixedAuxiliaryRegimeSelection C (sequence ∘ V.subsequence),
    (∀ n, mixedReciprocalCut U.cut (C.layout (sequence (V.subsequence (Q.subsequence n)))).1
      (C.layout (sequence (V.subsequence (Q.subsequence n)))).2.1 < 1/2 ∧
      mixedUndampedMiddleArguments (S := S) C U.cut
        (sequence (V.subsequence (Q.subsequence n))) ∈ U.source.room.kernel.domain) ∧
    Nonempty (LargeTerminalCallRoom U.middleCall
      (fun n => mixedUndampedMiddleAnchor C U.cut Q.swapped (sequence (V.subsequence (Q.subsequence n)))))

/-- The auxiliary graph is selected first and its ordinary tail second.
The resulting independent room uses the identical source object, state
center, library and cut throughout both selections.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_undamped_actual_middle_call_room
    (U : MixedUndampedPreparedSource C V limit r rates)
    (admitted : ∀ n, sequence n ∈ K.domain) : U.MiddleCallRoom := by
  obtain ⟨Q⟩ := mixed_undamped_source_auxiliary U admitted
  obtain ⟨D⟩ := mixed_undamped_slope_cone_exists U.source
  obtain ⟨σ,hσ,ξ,ε,hε,hconv,htail,hball⟩ :=
    mixed_undamped_actual_middle_ordinary_room U Q D admitted
  let Q' := Q.reindex σ hσ
  have tail (n : ℕ) :
      mixedReciprocalCut U.cut (C.layout (sequence (V.subsequence (Q'.subsequence n)))).1
        (C.layout (sequence (V.subsequence (Q'.subsequence n)))).2.1 < 1/2 ∧
      mixedUndampedMiddleArguments (S := S) C U.cut
        (sequence (V.subsequence (Q'.subsequence n))) ∈ U.source.room.kernel.domain := htail n
  exact ⟨Q',tail,mixed_undamped_middle_independent_call_room U Q' D
    (fun n => (tail n).1) ξ ε hε hconv hball⟩

/-- One actual source retains its whole-middle identity and complete
independent large-call room. A positive zero-rate boundary remains a
separate normalization alternative. -/
def MixedUndampedOriginalSourceCallData (C : MixedCertificate K S) (sequence : ℕ → Space a)
    (limit : Space a) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧
    Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r) ∧
    ((∃ (rates : MixedUndampedSlopeData S r) (V : MixedUndampedInteriorCenter C sequence)
        (U : MixedUndampedPreparedSource C V limit r rates),
      (∀ᶠ n in atTop, mixedUndampedMiddleArguments (S := S) C U.cut (sequence (V.subsequence n)) ∈
        U.source.room.kernel.domain) ∧ U.WholeMiddle ∧ U.MiddleCallRoom) ∨
      (0 < r ∧ ((∃ j, S.left.rate r j = 0) ∨ ∃ j, S.right.rate r j = 0)))

/-- The already constructed source acquires its actual independent call
room without a new source, state, flow or chamber premise.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_undamped_actual_source_call_data (C : MixedCertificate K S)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (data : MixedUndampedOriginalSourceData C sequence limit) :
    MixedUndampedOriginalSourceCallData C sequence limit := by
  obtain ⟨r,hr,ratio,hdata⟩ := data
  refine ⟨r,hr,ratio,?_⟩
  rcases hdata with ⟨rates,V,U,ha,hw⟩ | boundary
  · exact Or.inl ⟨rates,V,U,ha,hw,mixed_undamped_actual_middle_call_room U admitted⟩
  · exact Or.inr boundary

end Hilbert16.RawPackets
