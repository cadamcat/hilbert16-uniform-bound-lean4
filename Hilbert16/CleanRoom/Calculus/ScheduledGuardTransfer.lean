import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledEntryGuard
import Hilbert16.CleanRoom.Calculus.ScheduledFactorCoverage
import Hilbert16.CleanRoom.Calculus.ScheduledListReservations
import Hilbert16.CleanRoom.Calculus.ScheduledProjectedParents
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.ScheduledZeroEntries
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
/-! # The complete prefix condition on the old items of a solved list

Pass to an individual active item only when it was not already
present. Its earlier labels and uses are paid, and its later
prefixes are available at the old members. Transitions at and
before the held join have already been asked.
Source: `03-separation.tex:132–147,191–205,1207–1255`,
`04-calculus.tex:95–109,141–158,280–304,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {m n k N v : ℕ} {b : Space n} {c : Space N} {R Q : PacketRequest m N k c}

theorem held_of_entries
    (entries : ∀ j ∈ R.retainedJoins, (entryItems Q).AtEntry R (j.val + 1))
    (norms : ∀ j ∈ R.retainedJoins, ∀ z ∈ Q.normalizations,
      z ∈ R.normalizations ∨ ∀ i, i ≤ j → z.exponent i = 0)
    (earlier : ∀ j ∈ R.retainedJoins, ∀ t ∈ Q.transitions, t.band ≤ j → t ∈ R.transitions) :
    HeldItemsCovered R Q ∧ HeldEntryPrefixes R Q := by
  refine ⟨⟨fun j hj => (entries j hj).labels, ?_, norms, ?_, earlier⟩, ?_⟩
  · intro j hj w mem le
    exact (entries j hj).uses _ mem (le.imp_left Nat.lt_succ_of_le)
  · intro j hj t mem le fresh
    have low : j.val + 1 ≤ t.band.val :=
      le_of_not_gt fun lt => fresh (earlier j hj t mem (Nat.le_of_lt_succ lt))
    exact ((entries j hj).transitions t mem fresh low).same (le.antisymm low)
  · intro j hj
    have h := entries j hj
    refine ⟨fun y mem fresh deep => (listedPrefix_iff deep.le).mp (h.laterLabels y mem fresh deep),
      ?_, fun t mem fresh deep => ?_⟩
    · intro w mem fresh owned later
      have use := h.laterUses w mem fresh later owned
      exact (mem_withZeroLabels.mp ((listedPrefix_iff (R := withZeroLabels R) (y := (w.sign, w.label)) (min_le_left _ (j.val + 1))).mp use)).symm
    · exact (listedPrefix_iff (y := signedParent t) deep.le).mp (h.transitions t mem fresh deep.le)

variable {kept : KeptItems m v} {W items : Fin v → PacketRequest m n k b}
  {x : Fin v} {part : Set (Fin v)}

theorem KeptItems.PreservesEntry.transfer (preserve : kept.PreservesEntry k b)
    (before : ∀ I, kept.Asked W part x I → I.In R)
    (joins : ∀ e ∈ part, R.retainedJoins ⊆ (W e).retainedJoins)
    (held : ∀ e ∈ part, HeldItemsCovered (W e) (items e))
    (prefixes : ∀ e ∈ part, HeldEntryPrefixes (W e) (items e))
    (labels : ∀ y ∈ Q.labels, y ∉ R.labels → ∃ I, kept.Asked items part x I ∧ y ∈ I.labels)
    (uses : ∀ w ∈ Q.domainUses, w ∉ R.domainUses → ∃ I, kept.Asked items part x I ∧ w ∈ I.uses)
    (transitions : ∀ t ∈ Q.transitions, t ∉ R.transitions →
      ∃ I, kept.Asked items part x I ∧ t ∈ I.transitions)
    (norms : ∀ j ∈ R.retainedJoins, ∀ z ∈ Q.normalizations,
      z ∈ R.normalizations ∨ ∀ i, i ≤ j → z.exponent i = 0) :
    HeldItemsCovered R Q ∧ HeldEntryPrefixes R Q := by
  have serve (j : Fin m) (hj : j ∈ R.retainedJoins) :=
    preserve (W := W) (items := items) (Nat.succ_pos j.val) before
      (fun e he => (prefixes e he).atEntry (held e he) j (joins e he hj))
      (fun e he t mem le => (held e he).earlierTransitions j (joins e he hj) _ mem (Nat.le_of_lt_succ le))
  refine held_of_entries ?_ norms ?_
  · intro j hj
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y mem early
      by_contra absent
      obtain ⟨I, ask, used⟩ := labels y mem absent
      exact absent ((serve j hj I ask).1.labels y used early)
    · intro w mem early
      by_contra absent
      obtain ⟨I, ask, used⟩ := uses w mem absent
      exact absent ((serve j hj I ask).1.uses w used early)
    · intro y mem fresh
      obtain ⟨I, ask, used⟩ := labels y mem fresh
      exact (serve j hj I ask).1.laterLabels _ used fresh
    · intro w mem fresh
      obtain ⟨I, ask, used⟩ := uses w mem fresh
      exact (serve j hj I ask).1.laterUses _ used fresh
    · intro t mem fresh
      obtain ⟨I, ask, used⟩ := transitions t mem fresh
      exact (serve j hj I ask).1.transitions _ used fresh
  · intro j hj t mem early
    by_contra fresh
    obtain ⟨I, ask, used⟩ := transitions t mem fresh
    exact fresh ((serve j hj I ask).2 _ used (Nat.lt_succ_of_le early))

#print axioms held_of_entries
#print axioms KeptItems.PreservesEntry.transfer

end Hilbert16.CleanRoom.Series
