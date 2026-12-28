import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
/-! # Entering prefixes at a coordinate preparation

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

open private childEntry_eq_parentEntry transition_label_entry
  from Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans

variable {m n k : ℕ} {b : Space n}

/-- The coordinate transition reads its zero child on the parent's fringe.
The child keeps the entering prefix of that same transition. -/
theorem coordinateSource_entryPrefixes {L R : PacketRequest m n k b}
    (kept : HeldItemsCovered L R) (entries : HeldEntryPrefixes L R) :
    HeldEntryPrefixes (coordinateSource L) (coordinateSource R) := by
  intro j joined
  change j ∈ L.retainedJoins at joined
  obtain ⟨labels, uses, transitions⟩ := entries j joined
  have literal {l : Bool × PacketLabel m} (asked : l ∈ L.labels) :
      l ∈ (coordinateSource L).labels :=
    mem_coordinateSource_labels.mpr (Or.inl asked)
  refine ⟨?_, ?_, ?_⟩
  · intro l asked fresh depth
    rcases mem_coordinateSource_labels.mp asked with requested | ⟨t, transition, rfl⟩
    · exact literal (labels l requested (fun old => fresh (literal old)) depth)
    · have tnew : t ∉ L.transitions := fun old => fresh (coordinateSource_transition old).1
      exact literal (transitions t transition tnew depth)
  · intro u used fresh owned later
    rcases mem_coordinateSource_uses.mp used with requested | generated
    · exact (uses u requested (fun old => fresh (mem_coordinateSource_uses.mpr (Or.inl old)))
        owned later).imp id (fun old => literal old)
    · obtain ⟨t, transition, rfl⟩ := List.mem_map.mp generated
      have tnew : t ∉ L.transitions := fun old => fresh (coordinateSource_transition old).2
      right
      change j < t.band at later
      change (t.sign, (PacketLabel.child t.band t.prefixValues 0).atDepth
        (min (PacketLabel.child t.band t.prefixValues 0).1.val (j.val + 1)) _) ∈
          (coordinateSource L).labels
      rw [childEntry_eq_parentEntry t 0 j later]
      exact literal (transition_label_entry kept entries joined t transition tnew later)
  · intro t asked fresh depth
    exact literal (transitions t asked fresh depth)

/-- Coordinates keep the derivative words, the items and the entering prefixes at a retained join. -/
theorem coordinateSource_heldDemandsKept {R Q : PacketRequest m n k b}
    (kept : HeldDemandsKept R Q) :
    HeldDemandsKept (coordinateSource R) (coordinateSource Q) :=
  ⟨kept.words, coordinateSource_heldItemsCovered kept.items,
    coordinateSource_entryPrefixes kept.items kept.entries⟩

#print axioms coordinateSource_entryPrefixes
#print axioms coordinateSource_heldDemandsKept

end Hilbert16.OrdinaryPacketPackages
