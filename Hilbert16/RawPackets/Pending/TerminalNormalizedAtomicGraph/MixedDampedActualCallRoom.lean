import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleRegime
/-! # One source and compatible actual mixed middle call rooms -/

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

end Hilbert16.RawPackets
