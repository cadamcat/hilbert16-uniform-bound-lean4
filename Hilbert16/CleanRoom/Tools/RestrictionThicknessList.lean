import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionScalingAsThickness
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionChangeList
import Hilbert16.CleanRoom.Tools.RestrictionPlain
import Hilbert16.CleanRoom.Tools.RestrictionThicknessChanges
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.Retest.PrefixSupport
/-! # Retesting a plain list of structural and thickness changes

The matching of boundaries retains the independent passive block.
Scaling is represented by its executed width-one thickness change.
Source: `05-elimination.tex:233–245,256–262,792–816`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The changes that can be replayed with the retained passive
coordinates and with scalings already grouped as thicknesses. -/
def Change.StructuralOrThickness {m k : ℕ} : Change m k → Prop
  | .scaling .. | .promotion .. => False
  | _ => True

/-- The actual instruction pairs and the retained passive shape at
one matched boundary of the list. -/
def LiftedChange (source : RootCertificate P A) (e : ℕ)
    {m k M K : ℕ} (c : Change m k) (c' : Change M K) : Prop :=
  List.Forall₂ (LiftedInstruction source e M K) c.instructions c'.instructions ∧
  c'.StructuralOrThickness ∧ (c.Structural ↔ c'.Structural) ∧ c.shape.isSome = c'.shape.isSome ∧
  ∀ a < e, ∀ sh, c'.shape = some sh → sh.keeps (.ordinary a) (.ordinary a)

/-- A structural or thickness change is regrouped from its matched
instructions, with the original boundary retained. -/
theorem Change.replay_structural_or_thickness {m k e M K : ℕ} (c : Change m k)
    (allowed : c.StructuralOrThickness) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source e M K) c.instructions js) :
    ∃ c' : Change M K, c'.instructions = js ∧ LiftedChange source e c c' := by
  have structural (c : Change m k) (ok : c.Structural) :
      List.Forall₂ (LiftedInstruction source e M K) c.instructions js →
        ∃ c' : Change M K, c'.instructions = js ∧ LiftedChange source e c c' := by
    intro pairs
    obtain ⟨c',kind,read,shape,keeps⟩ := c.replay_lifted ok js pairs
    have allowed' : c'.StructuralOrThickness := by cases c' <;> trivial
    exact ⟨c',read,read.symm ▸ pairs,allowed',⟨fun _ => kind,fun _ => ok⟩,shape,keeps⟩
  cases c <;> try exact structural _ trivial matched
  case scaling => exact False.elim (show False from allowed)
  case promotion => exact False.elim (show False from allowed)
  case thickness b u floor =>
    obtain ⟨width,read,keeps⟩ := Change.replay_thickness b u floor js matched
    exact ⟨.thickness (Fin.append (0 : Space e) b) u width,read,
      read.symm ▸ matched,trivial,Iff.rfl,rfl,keeps⟩

/-- Every matched boundary of the replay retains the corresponding
piece of the actual instruction list. -/
theorem Change.replay_structural_or_thickness_list {m k e M K : ℕ} (cs : List (Change m k))
    (allowed : ∀ c ∈ cs, c.StructuralOrThickness) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source e M K) (cs.flatMap Change.instructions) js) :
    ∃ ds : List (Change M K), ds.flatMap Change.instructions = js ∧
      List.Forall₂ (LiftedChange source e) cs ds := by
  induction cs generalizing js with
  | nil =>
    exact ⟨[],(List.forall₂_nil_left_iff.mp matched).symm,.nil⟩
  | cons c cs ih =>
    let len := c.instructions.length
    have head := List.forall₂_take len matched
    have tail := List.forall₂_drop len matched
    simp only [List.flatMap_cons] at head tail
    rw [List.take_append_of_le_length (by rfl),List.take_of_length_le (by rfl)] at head
    rw [List.drop_append_of_le_length (by rfl),List.drop_of_length_le (by rfl),
      List.nil_append] at tail
    change List.Forall₂ (LiftedInstruction source e M K) (cs.flatMap Change.instructions) (js.drop len) at tail
    obtain ⟨d,hd,pair⟩ := c.replay_structural_or_thickness (allowed c (by simp)) _ head
    obtain ⟨ds,hds,pairs⟩ := ih (fun q hq => allowed q (by simp [hq])) _ tail
    refine ⟨d::ds,?_,.cons pair pairs⟩
    rw [List.flatMap_cons,hd,hds]
    exact List.take_append_drop _ _

/-- Instructions before each matched boundary have the same count. -/
theorem LiftedChange.prefix_length {m k e M K : ℕ} {cs : List (Change m k)} {ds : List (Change M K)}
    (matched : List.Forall₂ (LiftedChange source e) cs ds) (j : ℕ) :
    ((cs.take j).flatMap Change.instructions).length = ((ds.take j).flatMap Change.instructions).length := by
  induction matched generalizing j with
  | nil => simp
  | cons pair pairs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.take_succ_cons,List.flatMap_cons,List.length_append,pair.1.length_eq,ih j]

variable {X E : Endpoint source}

/-- The admitted changes of a plain segment can be replayed after its
scalings have been represented by their thickness equations. -/
theorem Segment.Plain.asThickness_replayable {C : Segment X X E} (plain : C.Plain)
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c) :
    ∀ c ∈ C.asThickness.changes, c.StructuralOrThickness := by
  intro c mem
  change c ∈ C.changes.map Change.asThickness at mem
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp used
  have localTest := plain.localTest j _ (valid j _ (List.getElem?_eq_getElem hj))
  generalize eq : C.changes[j] = old at localTest ⊢
  cases old <;> trivial

#print axioms Change.replay_structural_or_thickness
#print axioms Change.replay_structural_or_thickness_list
#print axioms LiftedChange.prefix_length
#print axioms Segment.Plain.asThickness_replayable

end Hilbert16.CleanRoom
