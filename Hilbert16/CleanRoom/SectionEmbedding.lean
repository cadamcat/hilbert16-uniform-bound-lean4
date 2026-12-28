import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The retained coordinates of a zero section

The ambient indices consist of the section indices and the single
transverse position. Inserting that position in both charts commutes
with retention. Consequently the complementary slots of the two
retentions correspond exactly.
Source: `05-elimination.tex:84–98,233–245,334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

namespace SectionOf

variable (h : SectionOf X Y)

def transverseIndex : Fin (X.n + X.k) :=
  Fin.castAdd X.k (Fin.cast h.1.symm (Fin.last Y.n))

def inclusion (i : Fin (Y.n + Y.k)) : Fin (X.n + X.k) :=
  Fin.addCases (fun j => Fin.castAdd X.k (Fin.cast h.1.symm j.castSucc))
    (fun j => Fin.natAdd X.n (Fin.cast h.2.1.symm j)) i

theorem inclusion_val (i : Fin (Y.n + Y.k)) :
    (h.inclusion i).val = if i.val < Y.n then i.val else i.val + 1 := by
  induction i using Fin.addCases with
  | left j => simp [inclusion, j.isLt]
  | right j =>
    simp only [inclusion, Fin.addCases_right, Fin.val_natAdd, Fin.val_cast]
    have := h.1
    split <;> omega

theorem injective : Function.Injective h.inclusion := by
  intro i j eq
  have v := congrArg Fin.val eq
  rw [h.inclusion_val, h.inclusion_val] at v
  apply Fin.ext
  split_ifs at v <;> omega

theorem ne_transverse (i : Fin (Y.n + Y.k)) : h.inclusion i ≠ h.transverseIndex := by
  intro eq
  have v := congrArg Fin.val eq
  rw [h.inclusion_val] at v
  change (if i.val < Y.n then i.val else i.val + 1) = Y.n at v
  split at v <;> omega

theorem cases_index (i : Fin (X.n + X.k)) : i = h.transverseIndex ∨ ∃ j, h.inclusion j = i := by
  induction i using Fin.addCases with
  | left j =>
    obtain ⟨l, rfl⟩ := (finCongr h.1.symm).surjective j
    induction l using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast l =>
      refine Or.inr ⟨Fin.castAdd Y.k l, ?_⟩
      rw [inclusion, Fin.addCases_left]
      rfl
  | right j =>
    refine Or.inr ⟨Fin.natAdd Y.n (Fin.cast h.2.1 j), ?_⟩
    rw [inclusion, Fin.addCases_right, Fin.cast_cast, Fin.cast_eq_self]

end SectionOf

namespace LiftRequest

variable (R : LiftRequest X I L)

theorem position_section (i : Fin (Y.n + Y.k)) :
    R.retention.position (R.center.inclusion i) = R.ambientSlot (C.retention.position i) := by
  induction i using Fin.addCases with
  | left j =>
    simp only [Retention.position, SectionOf.inclusion, ambientSlot, Fin.addCases_left]
    exact congrArg (Fin.castAdd I.k) (Fin.ext (R.lower_inputs j))
  | right j =>
    simp only [Retention.position, SectionOf.inclusion, ambientSlot, Fin.addCases_right]
    exact congrArg (Fin.natAdd I.n) (Fin.ext (R.free_inputs j))

theorem position_transverse :
    R.retention.position R.center.transverseIndex = R.augmented.transverseIndex := by
  rw [SectionOf.transverseIndex, Retention.position, Fin.addCases_left]
  exact Fin.ext R.transverse_input

theorem ambientSlot_injective : Function.Injective R.ambientSlot := R.augmented.injective

theorem ambientSlot_mem (j : Fin (J.n + J.k)) :
    R.ambientSlot j ∈ range R.retention.position ↔ j ∈ range C.retention.position := by
  constructor
  · rintro ⟨i, hi⟩
    rcases R.center.cases_index i with rfl | ⟨l, rfl⟩
    · rw [R.position_transverse] at hi
      exact False.elim (R.augmented.ne_transverse j hi.symm)
    · rw [R.position_section] at hi
      exact ⟨l, R.ambientSlot_injective hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, R.position_section i⟩

end LiftRequest

#print axioms SectionOf.cases_index
#print axioms LiftRequest.position_section
#print axioms LiftRequest.position_transverse
#print axioms LiftRequest.ambientSlot_mem

end Hilbert16.CleanRoom
