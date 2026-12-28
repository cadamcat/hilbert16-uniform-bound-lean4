import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWordFacts
/-! # Retaining derivative words under passive extension -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {m n k q : ℕ} {b : Space n}

/-- Projecting the later words of a passive history requires only
native words already present at the retained join. -/
theorem passiveJoinRequest_wordsKept (r : Space q) {W : PacketRequest m n k b}
    {R Q : PacketRequest m (n + q) k (Fin.append b r)} {ε : ℝ} (positive : 0 < ε)
    (old : (passivePushRequest r R).Refines W) (words : WordsKept (passiveWorkingRequest r R W) Q) :
    WordsKept W (passiveJoinRequest r W Q ε positive) := by
  intro held
  rcases passiveWordFacts n q k with ⟨_, memPush, _, _, _, pushPull, _, pushMono, _⟩
  have pushed : passivePushWords (passivePullWords (q := q) W.derivatives ∪ R.derivatives) ⊆ W.derivatives := by
    intro w present
    rcases Finset.mem_union.mp ((memPush _ w).mp present) with pulled | asked
    · have h := (memPush _ w).mpr pulled
      rwa [pushPull] at h
    · exact old.2.2.1 ((memPush _ w).mpr asked)
  exact Finset.union_subset Finset.Subset.rfl ((pushMono _ _ (words held)).trans pushed)

/-- A passive extension keeps the lists of its native request, so the native
join request keeps the held demands of the later passive request in every room.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,1089–1144. -/
theorem passiveJoinRequest_heldInRooms (r : Space q) {W : PacketRequest m n k b}
    {R Q : PacketRequest m (n + q) k (Fin.append b r)} {ε : ℝ} (positive : 0 < ε)
    (old : (passivePushRequest r R).Refines W) (O : OrdinaryRoom (n + q) (Fin.append b r))
    (U : OrdinaryRoom n b) (kept : HeldDemandsKept ((passiveWorkingRequest r R W).withRoom O) Q) :
    HeldDemandsKept W ((passiveJoinRequest r W Q ε positive).withRoom U) := by
  refine ⟨passiveJoinRequest_wordsKept r positive old kept.words,
    ⟨fun j joined x listed near => kept.items.labels j joined x listed near,
      fun j joined u listed near => kept.items.uses j joined u listed near,
      fun j joined a listed => kept.items.normalizations j joined a listed,
      fun j joined t listed near fresh => kept.items.transitions j joined t listed near fresh,
      fun j joined t listed near => kept.items.earlierTransitions j joined t listed near⟩, ?_⟩
  intro j joined
  obtain ⟨labels, uses, transitions⟩ := kept.entries j joined
  exact ⟨fun x listed fresh deeper => labels x listed fresh deeper,
    fun u listed fresh owned later => uses u listed fresh owned later,
    fun t listed fresh deeper => transitions t listed fresh deeper⟩

/-- The native join request keeps the held demands of the later passive request. -/
theorem passiveJoinRequest_held (r : Space q) {W : PacketRequest m n k b}
    {R Q : PacketRequest m (n + q) k (Fin.append b r)} {ε : ℝ} (positive : 0 < ε)
    (old : (passivePushRequest r R).Refines W) (kept : HeldDemandsKept (passiveWorkingRequest r R W) Q) :
    HeldDemandsKept W (passiveJoinRequest r W Q ε positive) :=
  passiveJoinRequest_heldInRooms r positive old (passiveWorkingRequest r R W).ordinary
    (passiveJoinRequest r W Q ε positive).ordinary kept

#print axioms passiveJoinRequest_heldInRooms

end Hilbert16.OrdinaryPacketPackages
