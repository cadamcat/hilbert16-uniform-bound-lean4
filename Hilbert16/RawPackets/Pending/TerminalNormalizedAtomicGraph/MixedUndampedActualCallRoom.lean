import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedIndependentCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
/-! # The original undamped source produces its compatible actual call room -/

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

end Hilbert16.RawPackets
