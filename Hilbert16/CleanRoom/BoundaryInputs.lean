import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundaryCapacity
import Hilbert16.CleanRoom.BoundaryLists
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The unused input at the next promotion

The position clause gives the independent input on the full starting
chart. Its retained row ends at the direct residual of this promotion.
Source: `05-elimination.tex:84–98,103–118,233–241,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E}

private theorem position_of_slot {l N K : ℕ} {p : Promotion l m k}
    {j : Fin (N + K)} (same : k = K)
    (slot : HEq j p.directSlot) :
    InputPlace.ofIndex j = InputPlace.residual p.residual := by
  have dim : N + K = l + 1 + k := by
    have card := Fintype.card_congr (Equiv.cast (type_eq_of_heq slot))
    simpa only [Fintype.card_fin] using card
  subst K
  obtain rfl : N = l + 1 := Nat.add_right_cancel dim
  obtain rfl := eq_of_heq slot
  cases h : p.residual <;> simp [Promotion.directSlot, h, InputPlace.residual]

theorem Segment.positions_of_valid
    (valid : ∀ i c, C.changes[i]? = some c → C.validChange i c) :
    C.residualPositions := by
  intro i a d r p v hc
  obtain ⟨_, w, ξ, z, _, slot, _, _, _, j, added, path⟩ := valid i _ hc
  rw [position_of_slot (C.atBoundary i).sameFree slot] at path
  exact ⟨j, added, path⟩

#print axioms Segment.positions_of_valid

end Hilbert16.CleanRoom
