import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
/-! # Entering prefixes at a native continuation join

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,291–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- Joining a prepared later request retains its existing item guard on the
same native state. -/
theorem heldItemsCovered_laterWordRequestJoin {Q S : PacketRequest m n k b}
    (kept : HeldItemsCovered Q S) : HeldItemsCovered Q (laterWordRequestJoin Q S) := by
  refine ⟨?_, ?_, kept.normalizations, ?_, ?_⟩
  · intro j joined label listed touches
    exact (Finset.mem_union.mp listed).elim id (fun new => kept.labels j joined label new touches)
  · intro j joined use used touches
    exact (List.mem_append.mp used).elim id (fun new => kept.uses j joined use new touches)
  · intro j joined t asked touches fresh
    exact kept.transitions j joined t ((List.mem_append.mp asked).resolve_left fresh) touches fresh
  · intro j joined t asked earlier
    exact (List.mem_append.mp asked).elim id (fun new => kept.earlierTransitions j joined t new earlier)

/-- Transfer the paid items of a preparation to the reached native
request before joining the later preparation. -/
theorem heldItemsCovered_laterWordRequestJoin_of_items {P Q S : PacketRequest m n k b}
    (labelsPaid : P.labels ⊆ Q.labels)
    (usesPaid : ∀ u ∈ P.domainUses, u ∈ Q.domainUses)
    (transitionsPaid : ∀ t ∈ P.transitions, t ∈ Q.transitions)
    (normsPaid : P.normalizations ⊆ Q.normalizations)
    (joins : Q.retainedJoins = P.retainedJoins) (kept : HeldItemsCovered P S) :
    HeldItemsCovered Q (laterWordRequestJoin Q S) := by
  apply heldItemsCovered_laterWordRequestJoin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j joined label listed touches
    exact labelsPaid (kept.labels j (joins ▸ joined) label listed touches)
  · intro j joined use used touches
    exact usesPaid use (kept.uses j (joins ▸ joined) use used touches)
  · intro j joined a asked
    exact (kept.normalizations j (joins ▸ joined) a asked).imp (fun prior => normsPaid prior) id
  · intro j joined t asked touches fresh
    exact labelsPaid (kept.transitions j (joins ▸ joined) t asked touches (fun old => fresh (transitionsPaid t old)))
  · intro j joined t asked earlier
    exact transitionsPaid t (kept.earlierTransitions j (joins ▸ joined) t asked earlier)

/-- The selected native request contains the old preparation. A newly
joined item uses the earlier prefix of its own prepared occurrence. -/
theorem heldOwnedEntryPrefixes_laterWordRequestJoin_of_items {P Q S : PacketRequest m n k b}
    (labelsPaid : P.labels ⊆ Q.labels)
    (usesPaid : ∀ u ∈ P.domainUses, u ∈ Q.domainUses)
    (transitionsPaid : ∀ t ∈ P.transitions, t ∈ Q.transitions)
    (joins : Q.retainedJoins = P.retainedJoins) (entries : HeldOwnedEntryPrefixes P S) :
    HeldOwnedEntryPrefixes Q (laterWordRequestJoin Q S) := by
  intro j joined
  obtain ⟨labels, uses, transitions⟩ := entries j (joins ▸ joined)
  refine ⟨?_, ?_, ?_⟩
  · intro l asked fresh depth
    obtain prepared := (Finset.mem_union.mp asked).resolve_left fresh
    exact labelsPaid (labels l prepared (fun old => fresh (labelsPaid old)) depth)
  · intro u used fresh owned later
    obtain prepared := (List.mem_append.mp used).resolve_left fresh
    exact (uses u prepared (fun old => fresh (usesPaid u old)) owned later).imp id
      (fun old => labelsPaid old)
  · intro t asked fresh depth
    obtain prepared := (List.mem_append.mp asked).resolve_left fresh
    exact labelsPaid (transitions t prepared (fun old => fresh (transitionsPaid t old)) depth)

theorem heldOwnedEntryPrefixes_laterWordRequestJoin {P Q S : PacketRequest m n k b}
    (paid : P.Refines Q) (joins : Q.retainedJoins = P.retainedJoins)
    (entries : HeldOwnedEntryPrefixes P S) :
    HeldOwnedEntryPrefixes Q (laterWordRequestJoin Q S) :=
  heldOwnedEntryPrefixes_laterWordRequestJoin_of_items paid.1 paid.2.2.2.1
    paid.2.2.2.2.2.2.1 joins entries

#print axioms heldItemsCovered_laterWordRequestJoin
#print axioms heldItemsCovered_laterWordRequestJoin_of_items
#print axioms heldOwnedEntryPrefixes_laterWordRequestJoin

end Hilbert16.OwningSymbols
