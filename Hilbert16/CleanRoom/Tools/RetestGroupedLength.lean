import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionChangeList
/-! # The number of completed changes on a paired structural prefix

Each matched structural change is reconstructed from its own
instruction sublist. The regrouping preserves both the number of
changes and the number of structural shapes, including all intervening
stores and selections. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:653–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e M K : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The matched list retains one change per original change. -/
theorem Change.replay_lifted_list_length_general {m' k' : ℕ} (cs : List (Change m' k'))
    (h : ∀ c ∈ cs, c.Structural) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source e M K) (cs.flatMap Change.instructions) js) :
    ∃ cs' : List (Change M K), cs'.flatMap Change.instructions = js ∧
      (∀ c ∈ cs', c.Structural) ∧
      (cs.filterMap Change.shape).length = (cs'.filterMap Change.shape).length ∧
      cs'.length = cs.length ∧
      ∀ a < e, ∀ sh ∈ cs'.filterMap Change.shape, sh.keeps (.ordinary a) (.ordinary a) := by
  induction cs generalizing js with
  | nil =>
    have eq : js = [] := List.forall₂_nil_left_iff.mp matched
    subst js
    exact ⟨[],rfl,by simp,rfl,rfl,by simp⟩
  | cons c cs ih =>
    let len := c.instructions.length
    have head := List.forall₂_take len matched
    have tail := List.forall₂_drop len matched
    simp only [List.flatMap_cons] at head tail
    rw [List.take_append_of_le_length (by rfl),List.take_of_length_le (by rfl)] at head
    rw [List.drop_append_of_le_length (by rfl),List.drop_of_length_le (by rfl),List.nil_append] at tail
    simp only [len,Nat.sub_self,List.drop_zero] at tail
    obtain ⟨c',struct,eq,shape,keep⟩ := c.replay_lifted (h c (by simp)) _ head
    obtain ⟨cs',eqs,structs,shapes,length,keeps⟩ := ih (fun c hc => h c (by simp [hc])) _ tail
    refine ⟨c'::cs',?_,?_,?_,by simp [length],?_⟩
    · rw [List.flatMap_cons,eq,eqs]
      exact List.take_append_drop _ _
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact struct
      · exact structs a ha
    · cases hc : c.shape <;> cases hc' : c'.shape <;>
        simp [List.filterMap_cons,hc,hc',shapes] at shape ⊢
    · intro a ha sh hsh
      rcases List.mem_filterMap.mp hsh with ⟨c'',mem,readShape⟩
      rcases List.mem_cons.mp mem with same | mem
      · exact keep a ha sh (same ▸ readShape)
      · exact keeps a ha sh (List.mem_filterMap.mpr ⟨c'',mem,readShape⟩)

/-- The same grouping when the original change uses the root flag. -/
theorem Change.replay_lifted_list_length (cs : List (Change m k))
    (h : ∀ c ∈ cs, c.Structural) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source e M K) (cs.flatMap Change.instructions) js) :
    ∃ cs' : List (Change M K), cs'.flatMap Change.instructions = js ∧
      (∀ c ∈ cs', c.Structural) ∧
      (cs.filterMap Change.shape).length = (cs'.filterMap Change.shape).length ∧
      cs'.length = cs.length ∧
      ∀ a < e, ∀ sh ∈ cs'.filterMap Change.shape, sh.keeps (.ordinary a) (.ordinary a) :=
  Change.replay_lifted_list_length_general cs h js matched

#print axioms Change.replay_lifted_list_length_general

#print axioms Change.replay_lifted_list_length

end Hilbert16.CleanRoom
