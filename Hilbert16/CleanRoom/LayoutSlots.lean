import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
/-! # The recorded and exogenous positions after a thickness lift

The transverse slot belongs to the original input block.
Every added coordinate is therefore the image of a unique added
coordinate of the center. The disjoint record and exogenous lists
can be read in exactly the old order.
Source: `05-elimination.tex:84–98,233–245,334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

def liftSlots {a : ℕ} (slots : Fin a ↪ Fin (J.n + J.k)) : Fin a ↪ Fin (I.n + I.k) :=
  slots.trans ⟨R.ambientSlot, R.ambientSlot_injective⟩

theorem liftSlots_mem {a : ℕ} (slots : Fin a ↪ Fin (J.n + J.k)) (j : Fin (J.n + J.k)) :
    R.ambientSlot j ∈ range (R.liftSlots slots) ↔ j ∈ range slots := by
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l, R.ambientSlot_injective hl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l, rfl⟩

theorem liftSlots_added (i : Fin (I.n + I.k)) :
    i ∈ range (R.liftSlots L.records) ∨ i ∈ range (R.liftSlots L.exogenous) ↔
      i ∉ range R.retention.position := by
  rcases R.augmented.cases_index i with rfl | ⟨j, rfl⟩
  · constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · exact (R.augmented.ne_transverse (L.records j) hj).elim
      · exact (R.augmented.ne_transverse (L.exogenous j) hj).elim
    · intro hx
      exact (hx ⟨_, R.position_transverse⟩).elim
  · change R.ambientSlot j ∈ range (R.liftSlots L.records) ∨
      R.ambientSlot j ∈ range (R.liftSlots L.exogenous) ↔ R.ambientSlot j ∉ range R.retention.position
    rw [R.liftSlots_mem, R.liftSlots_mem, L.added, R.ambientSlot_mem]

theorem liftSlots_disjoint :
    Disjoint (range (R.liftSlots L.records)) (range (R.liftSlots L.exogenous)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨i, rfl⟩ ⟨j, eq⟩
  exact disjoint_left.mp L.disjoint (mem_range_self i) ⟨j, R.ambientSlot_injective eq⟩

#print axioms liftSlots
#print axioms liftSlots_added
#print axioms liftSlots_disjoint

end Hilbert16.CleanRoom.LiftRequest
