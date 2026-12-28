import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGuard
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticTransitions
import Hilbert16.CleanRoom.Calculus.ScheduledEntryGuard
import Hilbert16.CleanRoom.Calculus.ScheduledFactorCoverage
import Hilbert16.CleanRoom.Calculus.ScheduledGuardTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledProjectedParents
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.ScheduledZeroEntries
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # The common analytic demand at the frame and each argument

After closing the child requests, the analytic operation asks the
same Taylor words and transitions of all its arguments. The longest
word bounds the word request. The earlier transitions are unchanged,
and the later ones have announced factor prefixes.
Source: `03-separation.tex:91–112,132–147,191–205`,
`04-calculus.tex:245–306,417–429,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.CleanRoom.Series
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} (A : PacketTuple C s) {R Q : PacketRequest m n k b}

theorem memberRequest_wordsKept (tree : PacketTree m n b) (words : WordsKept R Q) :
    WordsKept (memberRequest A tree R) (memberRequest A tree Q) := by
  intro joins w hw
  exact mem_wordsUpTo.mpr ((mem_wordsUpTo.mp hw).trans (Finset.sup_mono (words joins)))

set_option maxHeartbeats 1300000 in
theorem memberRequest_of_childUses (tree : PacketTree m n b)
    (held : HeldItemsCovered (childUses C tree R) (childUses C tree Q))
    (prefixes : HeldEntryPrefixes (childUses C tree R) (childUses C tree Q)) :
    HeldItemsCovered (memberRequest A tree R) (memberRequest A tree Q) ∧
      HeldEntryPrefixes (memberRequest A tree R) (memberRequest A tree Q) := by
  have source := sourceRequest_keeps A held
  have entry := sourceRequest_entries A prefixes
  refine held_of_entries ?_ held.normalizations ?_
  · intro j hj
    have old := entry.atEntry source j hj
    have original := prefixes.atEntry held j hj
    refine ⟨old.labels, ?_, old.laterLabels, ?_, ?_⟩
    · intro u mem before
      rcases List.mem_append.mp mem with given | generated
      · exact List.mem_append_left _ (old.uses u given before)
      obtain ⟨t, used, asked⟩ := List.mem_flatMap.mp generated
      have prior := memberChildUses_earlier (j := j) asked (before.imp_left Nat.le_of_lt_succ)
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨t, held.earlierTransitions j hj _ used prior, asked⟩)
    · intro u mem fresh later owned
      rcases List.mem_append.mp mem with given | generated
      · exact old.laterUses u given (fun h => fresh (List.mem_append_left _ h)) later owned
      obtain ⟨t, used, asked⟩ := List.mem_flatMap.mp generated
      have absent : t ∉ R.transitions :=
        fun h => fresh (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, h, asked⟩))
      obtain ⟨owner, depth⟩ := memberChildUses_depth asked
      have le : j.val + 1 ≤ t.band.val := owner ▸ later
      have listed := original.transitions t used absent le
      rw [min_eq_right (show j.val + 1 ≤ u.label.1.val by rw [depth]; exact le.trans (Nat.le_succ _))]
      exact (memberChildUses_entry asked listed).zeroed
    · intro T mem fresh le
      rcases List.mem_append.mp mem with given | generated
      · exact old.transitions T given (fun h => fresh (List.mem_append_left _ h)) le
      obtain ⟨t, used, member⟩ := List.mem_flatMap.mp generated
      have absent : t ∉ R.transitions :=
        fun h => fresh (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, h, member⟩))
      exact memberTransition_atEntry member
        (original.transitions t used absent (memberTransition_band member ▸ le))
  · intro j hj T mem earlier
    rcases List.mem_append.mp mem with given | generated
    · exact List.mem_append_left _ (held.earlierTransitions j hj _ given earlier)
    obtain ⟨t, used, member⟩ := List.mem_flatMap.mp generated
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨t, held.earlierTransitions j hj _ used (memberTransition_band member ▸ earlier), member⟩)

#print axioms memberRequest_wordsKept
#print axioms memberRequest_of_childUses

end Hilbert16.CleanRoom.PositiveAnalytic
