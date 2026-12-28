import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.UnboundedAnchorRead
/-! # Exact anchors on the selected center clock -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {J Z : Endpoint source}

private theorem select_only_follows (tail : List Instruction)
    (all : ∀ i ∈ tail, i = .select) (j : InputPlace) :
    Follows Instruction.keeps tail j j := by
  induction tail with
  | nil => rfl
  | cons i tail ih =>
    obtain rfl := all i List.mem_cons_self
    exact ⟨j,rfl,ih (fun i hi => all i (List.mem_cons_of_mem _ hi))⟩

/-- A suffix of selections carries the entire anchor to its exact
earlier indexed anchor. This applies to the selected center before
any flag extension or further ordinary replacement. -/
theorem Earlier.select_only_anchors (h : J.Earlier Z)
    (tail : List Instruction) (steps : Z.instructions = J.instructions ++ tail)
    (all : ∀ i ∈ tail, i = .select) :
    ∀ a, J.inputAt Z h (Z.anchors.point a) = J.anchors.point (J.indexAt Z h a) := by
  have maps := Z.retained_suffixes J h
  have anchors := Z.retained_anchor_suffixes J h
  have suffix : Z.instructions.drop J.instructions.length = tail := by
    rw [steps,List.drop_append_of_le_length le_rfl]
    simp
  rw [suffix] at maps anchors
  have none : ∀ i ∈ tail, i ≠ .adjust := by
    intro i hi
    rw [all i hi]
    intro bad
    cases bad
  obtain ⟨_,_,read⟩ := maps
  obtain ⟨_,actual⟩ := anchors none
  intro a
  funext j
  let place := InputPlace.ofIndex j
  have follow := select_only_follows tail all place
  have valid := InputPlace.valid_index j
  have left := (read place place follow valid).2 (Z.anchors.point a)
  have right := (actual place place follow valid).2 a
  exact ((InputPlace.read_index _ j).symm.trans left).trans
    (right.symm.trans (InputPlace.read_index _ j))

#print axioms Earlier.select_only_anchors

end Hilbert16.CleanRoom.Endpoint
