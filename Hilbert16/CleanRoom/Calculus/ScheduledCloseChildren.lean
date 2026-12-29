import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.CleanRoom.Calculus.ScheduledGuardTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.SolvedLater
/-! # The finite child demands at retained joins

Only the fringe of the transition's own band is added, both for
the scalar and for matching background transitions. In particular
the next band's fringe is still available after the preceding
join has been fixed.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,141–158,223–241,291–313,505–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b}

theorem ClosedItems.coversChildUses (closed : ClosedItems C R)
    {t : TransitionRequest m} (asked : t ∈ R.transitions)
    {u : PacketDomainUse m} (used : u ∈ childUses C t) : u ∈ R.domainUses := by
  rcases childUses_cases used with ⟨a, ha, lt, rfl⟩ | ⟨l, sign, j, a, atZero, ha, lt, rfl⟩
  · exact closed.main t asked a (mem_sourcePrefixTruncation.mpr ⟨ha, lt⟩)
  · exact closed.background l sign j t asked atZero a (mem_sourcePrefixTruncation.mpr ⟨ha, lt⟩)

theorem ListedPrefix.next {y z : Bool × PacketLabel m} {r : ℕ}
    (h : ListedPrefix R r y) (ext : LabelExtension y z) : ListedPrefix R r z := by
  obtain ⟨x, mem, depth, earlier⟩ := h
  exact ⟨x, mem, depth, earlier.trans ext⟩

theorem entry_closeChildren (closed : ClosedItems C R) (held : HeldItemsCovered R Q)
    (prefixes : HeldEntryPrefixes R Q) :
    HeldItemsCovered R (closeChildren C Q) ∧ HeldEntryPrefixes R (closeChildren C Q) := by
  have keep : HeldItemsCovered R (closeChildren C Q) := by
    refine ⟨held.labels, ?_, held.normalizations, held.transitions, held.earlierTransitions⟩
    intro j hj w mem early
    rcases List.mem_append.mp mem with given | generated
    · exact held.uses j hj w given early
    obtain ⟨t, asked, child⟩ := List.mem_flatMap.mp generated
    obtain ⟨owner, fringe⟩ := childUses_owner child
    rcases early with before | ⟨_, band⟩
    · exact closed.coversChildUses (held.earlierTransitions j hj _ asked (owner ▸ before)) child
    · cases fringe.symm.trans band
  refine held_of_entries ?_ keep.normalizations keep.earlierTransitions
  intro j hj
  have h := prefixes.atEntry held j hj
  refine ⟨h.labels, fun w mem early => keep.uses j hj w mem (early.imp_left Nat.le_of_lt_succ),
    h.laterLabels, ?_, h.transitions⟩
  intro w mem fresh later owned
  rcases List.mem_append.mp mem with given | generated
  · exact h.laterUses w given fresh later owned
  obtain ⟨t, asked, child⟩ := List.mem_flatMap.mp generated
  have absent : t ∉ R.transitions := fun old => fresh (closed.coversChildUses old child)
  rcases childUses_cases child with ⟨a, _, _, rfl⟩ | ⟨l, s, p, a, _, _, _, rfl⟩
  · change j.val + 1 ≤ t.band.val at later
    change ListedPrefix _ (min (t.band.val + 1) (j.val + 1)) _
    rw [min_eq_right (later.trans (Nat.le_succ _))]
    exact ((h.transitions t asked absent later).next (.child _ _ _ a)).zeroed
  · change j.val + 1 ≤ p.val at later
    change ListedPrefix _ (min (p.val + 1) (j.val + 1)) _
    rw [min_eq_right (later.trans (Nat.le_succ _))]
    exact (listed_zero_prefix R (s, ⟨p.castSucc, 0⟩) later rfl).next (.child _ _ _ a)

theorem heldDemandsKept_closeChildren (closed : ClosedItems C R)
    (held : HeldDemandsKept R Q) :
    HeldDemandsKept R (closeChildren C Q) :=
  let pair := entry_closeChildren closed held.items held.entries
  ⟨held.words, pair.1, pair.2⟩

end Hilbert16.CleanRoom.Series
