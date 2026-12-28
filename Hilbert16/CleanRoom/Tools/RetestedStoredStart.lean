import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionPositions
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.FreeInsertionChanges
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetestedPromotionBlock
import Hilbert16.CleanRoom.Tools.RetestedRecordBoundaries
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The initial ordinary stores of the retested block

The stores before the first replacement have unchanged inputs.
On a free insertion each actual store still reads the same
ordinary position. Source: `05-elimination.tex:48–58,84–98,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K : Endpoint source}

private theorem ordinary_of_equal_absorb {d l M K d' l' M' K' : ℕ}
    {f : PacketFormula d l M K} {z : Fin l'}
    (eq : Instruction.absorb f = .absorb (.ordinary z : PacketFormula d' l' M' K')) :
    ∃ z' : Fin l, z'.val = z.val ∧ f = .ordinary z' := by
  obtain ⟨ed,el,em,ek,ef⟩ := Instruction.absorb.inj eq
  subst d' l' M' K'
  exact ⟨z,rfl,eq_of_heq ef⟩

set_option backward.isDefEq.respectTransparency false in
/-- Reading the actual chronological store gives the old input on
the entire chart of the structurally unchanged prefix. -/
theorem storedStart_of_literal_ordinary (C : Segment X I E) {s : ℕ}
    (bound : s ≤ C.changes.length) (zero : C.structuralIndex s = 0)
    (stores : C.LiteralOrdinaryStart s) : C.StoredStart := by
  refine ⟨s,bound,zero,?_,stores⟩
  intro j
  obtain ⟨i,hi,d,l,z,hz,changeAt⟩ := stores j
  let f₀ : PacketFormula d l I.m I.k := .ordinary z
  let U := C.stage i
  let W := C.stage s
  have step : C.boundary (i+1) = C.boundary i+1 := C.boundary_succ changeAt
  have actual : E.instructions[C.boundary i]? = some (.absorb f₀) := by
    rw [C.instruction_inside changeAt le_rfl (by omega),Nat.sub_self]
    rfl
  have write := E.each_write _ _ actual d rfl
  change d = U.d+1 ∧ (E.atStep (C.boundary i+1)).d = U.d+1 ∧ _ at write
  obtain ⟨_,count,f,form,_,_⟩ := write
  obtain ⟨v,hv,eq⟩ := ordinary_of_equal_absorb form.symm
  have after : (C.stage (i+1)).d = U.d+1 := by
    unfold Segment.stage
    rwa [step]
  have slots := (C.stage_mono (Nat.succ_le_of_lt hi)).d_le
  have available : U.d + 1 ≤ W.d := after ▸ slots
  let a : Fin (W.d+1) := ⟨U.d+1,Nat.lt_succ_of_le available⟩
  have tailStep : U.Earlier W := C.stage_mono hi.le
  have beforeLen : U.instructions.length = C.boundary i := by
    change (E.atStep (C.boundary i)).instructions.length = _
    rw [Endpoint.instructions, List.length_map, E.atStep_path_length (C.boundary_le i)]
  have inW : W.instructions[U.instructions.length]? = some (.absorb f) := by
    change (E.atStep (C.boundary s)).instructions[U.instructions.length]? = _
    have lt : C.boundary i < C.boundary s :=
      (by omega : C.boundary i < C.boundary (i+1)).trans_le (C.boundaries_mono (Nat.succ_le_of_lt hi)).1
    rw [E.atStep_instructions (C.boundary_le s),beforeLen,List.getElem?_take_of_lt lt,actual,form]
  have initial := C.sameInputs_initial (hi.le.trans bound) (by
    have le := (C.boundaries_mono hi.le).2
    omega)
  obtain ⟨earlier,dim,inputs⟩ := initial
  have coord : Fin.cast dim (Fin.castAdd I.k j) = Fin.castAdd U.k v := Fin.ext (hv.trans hz).symm
  refine ⟨a,fun x hx => ?_⟩
  have value := tailStep.stored f inW a rfl x hx
  rw [eq] at value
  change (W.slots a).value x = U.inputAt W tailStep x (Fin.castAdd U.k v) at value
  change (W.slots a).value x = I.inputAt W (earlier.trans tailStep) x (Fin.castAdd I.k j)
  rw [Endpoint.inputAt_trans earlier tailStep,Function.comp_apply,inputs,coord]
  exact value

private theorem change_of_ordinary_store {m k d l : ℕ} {c : Change m k} {z : Fin l}
    (eq : c.instructions = [.absorb (.ordinary z : PacketFormula d l m k)]) :
    c = .store (.ordinary z : PacketFormula d l m k) := by
  cases c <;> simp [Change.instructions, Replacement.regular,Replacement.system,
    Replacement.withFresh,Replacement.thickness,Replacement.promotion] at eq
  case store f =>
    obtain ⟨ed,el,ef⟩ := eq
    cases ed
    cases el
    exact congrArg Change.store (eq_of_heq ef)

set_option backward.isDefEq.respectTransparency false in
/-- The regrouped free insertion retains all of the literal
ordinary stores at the same structural-zero boundary. -/
theorem retested_storedStart (B : Segment X I E) (C : Segment X J K)
    (dim : I.n = J.n) (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    {s : ℕ} (bound : s ≤ B.changes.length) (zero : B.structuralIndex s = 0)
    (stores : B.LiteralOrdinaryStart s) : C.StoredStart := by
  apply C.storedStart_of_literal_ordinary (pairs.length_eq ▸ bound)
    ((B.retested_record_boundary C pairs s).2.symm.trans zero)
  intro j
  obtain ⟨i,hi,d,l,z,hz,old⟩ := stores (Fin.cast dim.symm j)
  obtain ⟨hOld,readOld⟩ := List.getElem?_eq_some_iff.mp old
  have hNew : i < C.changes.length := pairs.length_eq ▸ hOld
  let c := C.changes[i]'hNew
  have pair : FreeRetestedChange source (.store (.ordinary z : PacketFormula d l I.m I.k)) c :=
    readOld ▸ (List.forall₂_iff_get.mp pairs).2 i hOld hNew
  have literal : List.Forall₂ (LiftedInstruction source 0 J.m J.k)
      [.absorb (.ordinary z : PacketFormula d l I.m I.k)] c.instructions := pair.1
  obtain ⟨atom,tail,lifted,empty,formula⟩ := List.forall₂_cons_left_iff.mp literal
  rw [List.forall₂_nil_left_iff.mp empty] at formula
  obtain ⟨o,v,f,shift,mapped⟩ := lifted.absorb_retained
  change atom = .absorb (.ordinary (o z) : PacketFormula d (0+l) J.m J.k) at mapped
  rw [mapped] at formula
  have grouped := change_of_ordinary_store formula
  refine ⟨i,hi,d,0+l,o z,?_,(List.getElem?_eq_getElem hNew).trans (congrArg some grouped)⟩
  rw [shift,zero_add,hz]
  rfl

#print axioms storedStart_of_literal_ordinary
#print axioms retested_storedStart

end Hilbert16.CleanRoom.Segment
