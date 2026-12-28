import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.PromotionFreeInsertionBlock
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.Retest.PrefixSupport
/-! # Exact grouping through a free insertion

With no extra ordinary inputs a previous promotion retains its
literal width store. The retest preserves the change boundaries
and the positions of all recorded promotions. Source:
`04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private def isPromotion {m k : ℕ} : Change m k → Bool
  | .promotion .. => true
  | _ => false

/-- The paired boundaries of two block lists retested with unchanged
ordinary arity. The retested member groups each scaling as a
thickness and pairs each recorded promotion with a promotion. -/
def FreeRetestedChange (source : RootCertificate P A) {m k M K : ℕ} (a : Change m k) (b : Change M K) : Prop :=
  List.Forall₂ (LiftedInstruction source 0 M K) a.instructions b.instructions ∧ a.shape.isSome = b.shape.isSome ∧
  isPromotion a = isPromotion b ∧ (a.Structural ↔ b.Structural) ∧
  (b.StructuralOrThickness ∨ isPromotion b = true)

/-- Group the matched operations of a change, retaining the actual
promotion when the logarithm has the same ordinary tuple. Use the
thickness description of a scaling, which has identical stores. -/
theorem Change.replay_free_insertion {m k M K : ℕ} (a : Change m k) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source 0 M K) a.instructions js) :
    ∃ b : Change M K, b.instructions = js ∧ FreeRetestedChange source a b := by
  have ordinary (a : Change m k) (allowed : a.StructuralOrThickness) :
      List.Forall₂ (LiftedInstruction source 0 M K) a.instructions js →
        ∃ b : Change M K, b.instructions = js ∧ FreeRetestedChange source a b := by
    intro matchIns
    obtain ⟨b,eq,relation⟩ := a.replay_structural_or_thickness allowed js matchIns
    have noPromotion {m k : ℕ} (c : Change m k) (ok : c.StructuralOrThickness) :
        isPromotion c = false := by cases c <;> first | rfl | exact False.elim ok
    exact ⟨b,eq,relation.1,relation.2.2.2.1,(noPromotion a allowed).trans (noPromotion b relation.2.1).symm,
      relation.2.2.1,Or.inl relation.2.1⟩
  cases a <;> try exact ordinary _ trivial matched
  case promotion d b p c =>
    obtain ⟨q,v,formula⟩ := Change.replay_promotion_without_ordinary_insertion b p c js matched
    exact ⟨.promotion d (Fin.append (0 : Space 0) b) q v,formula.symm,formula ▸ matched,rfl,rfl,Iff.rfl,Or.inr rfl⟩
  case scaling d b u z pos l hl c =>
    let a := Change.scaling d b u z pos l hl c
    have pairs : List.Forall₂ (LiftedInstruction source 0 M K) a.asThickness.instructions js := by
      rw [Change.asThickness_instructions]
      exact matched
    obtain ⟨b',eq,rel,shape,records,structural,kind⟩ := ordinary a.asThickness trivial pairs
    refine ⟨b',eq,?_,shape,records,structural,kind⟩
    rwa [Change.asThickness_instructions] at rel

theorem FreeRetestedChange.target_not_scaling {m k M K : ℕ} {a : Change m k} {b : Change M K}
    (h : FreeRetestedChange source a b) : match b with | .scaling .. => False | _ => True := by
  cases b <;> try exact True.intro
  case scaling => exact h.2.2.2.2.elim id fun no => Bool.noConfusion no

/-- The grouped retest reuses all boundaries of the old list,
including every record-producing promotion. -/
theorem Change.replay_free_insertion_list {m k M K : ℕ} (cs : List (Change m k)) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source 0 M K) (cs.flatMap Change.instructions) js) :
    ∃ ds : List (Change M K), ds.flatMap Change.instructions = js ∧
      List.Forall₂ (FreeRetestedChange source) cs ds := by
  induction cs generalizing js with
  | nil => exact ⟨[],(List.forall₂_nil_left_iff.mp matched).symm,.nil⟩
  | cons c cs ih =>
    let len := c.instructions.length
    have head := List.forall₂_take len matched
    have tail := List.forall₂_drop len matched
    simp only [List.flatMap_cons] at head tail
    rw [List.take_append_of_le_length (by rfl),List.take_of_length_le (by rfl)] at head
    rw [List.drop_append_of_le_length (by rfl),List.drop_of_length_le (by rfl),List.nil_append] at tail
    change List.Forall₂ (LiftedInstruction source 0 M K) (cs.flatMap Change.instructions) (js.drop len) at tail
    obtain ⟨d,hd,pair⟩ := c.replay_free_insertion _ head
    obtain ⟨ds,hds,pairs⟩ := ih _ tail
    refine ⟨d::ds,?_,.cons pair pairs⟩
    rw [List.flatMap_cons,hd,hds]
    exact List.take_append_drop _ _

#print axioms Change.replay_free_insertion
#print axioms Change.replay_free_insertion_list

end Hilbert16.CleanRoom
