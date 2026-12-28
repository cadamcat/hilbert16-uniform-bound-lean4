import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveInjection
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSegment
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedBoundaryRead
import Hilbert16.CleanRoom.Tools.ResidualOrigin
import Hilbert16.CleanRoom.Tools.RetestedStoredStart
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.WrittenSlot
/-! # Readings of the added inputs at every boundary

An added ordinary input which is stored while it is still an independent
ordinary input is a bounded output at every boundary of the calculation:
before its store it is still an unchanged ordinary input, and afterwards it is
read from the stored slot. These are the readings from which the conditioning
profile of a completed calculation follows.
Source: `05-elimination.tex:84–98,108–118,408–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source}

/-- At every boundary, every added ordinary input of the start is a bounded
output. Source: `05-elimination.tex:84–98,108–118`. -/
def BoundaryReads (C : Segment X I E) : Prop :=
  ∀ j ≤ C.changes.length, ∀ i : Fin I.n, Fin.castAdd I.k i ∉ range C.retention.position →
    (C.atBoundary j).boundedOutput (Fin.castAdd I.k i)

private theorem ordinary_of_equal_absorb' {d l M K d' l' M' K' : ℕ}
    {f : PacketFormula d l M K} {z : Fin l'}
    (eq : Instruction.absorb f = .absorb (.ordinary z : PacketFormula d' l' M' K')) :
    ∃ z' : Fin l, z'.val = z.val ∧ f = .ordinary z' := by
  obtain ⟨ed,el,em,ek,ef⟩ := Instruction.absorb.inj eq
  subst d' l' M' K'
  exact ⟨z,rfl,eq_of_heq ef⟩

/-- Before its store, an input which the changes keep is still an unchanged
ordinary input, and so a bounded output. -/
theorem read_before_store (C : Segment X I E) (i : Fin I.n) {t w : ℕ}
    (kept : Change.preserves (C.changes.take t) (.ordinary i) (.ordinary w))
    {a : ℕ} (le : a ≤ t) : (C.atBoundary a).boundedOutput (Fin.castAdd I.k i) := by
  have split : C.changes.take t = C.changes.take a ++ (C.changes.take t).drop a := by
    conv_lhs => rw [← List.take_append_drop a (C.changes.take t)]
    rw [List.take_take,min_eq_left le]
  have path := kept
  unfold Change.preserves at path
  rw [split,List.filterMap_append] at path
  obtain ⟨place,initial,_⟩ := (follows_append _ _ _ _ _).mp path
  let Q := C.atBoundary a
  have start : InputPlace.ofIndex (Fin.castAdd I.k i) = InputPlace.ordinary i.val :=
    InputPlace.ofIndex_left i
  rw [← start] at initial
  have valid := Follows.target_valid Q.shape_fits initial (InputPlace.valid_index (Fin.castAdd I.k i))
  have valid' : place.valid (C.stage a).n (C.stage a).k := by
    rw [← Q.sameFree]
    exact valid
  obtain ⟨slot,eq⟩ := valid'.index
  have initial' : Change.preserves Q.changes (InputPlace.ofIndex (Fin.castAdd I.k i))
      (InputPlace.ofIndex slot) := by
    rw [← eq]
    exact initial
  have ordinary : ∃ q : Fin (C.stage a).n, slot = Fin.castAdd (C.stage a).k q := by
    induction h : slot using Fin.addCases with
    | left i => exact ⟨i,rfl⟩
    | right i =>
      have path := initial'
      rw [h,InputPlace.ofIndex_left,InputPlace.ofIndex_right] at path
      have impossible := path.free_iff.mpr (rfl : InputPlace.free i.val = .free i.val)
      cases impossible
  obtain ⟨q,rfl⟩ := ordinary
  exact Q.boundedOutput_coordinate _ q fun x _ => Q.read_retained initial' x

set_option backward.isDefEq.respectTransparency false in
/-- After the store of an unchanged input, every later stage reads it from the
stored slot. -/
theorem stored_after_store (C : Segment X I E) {t d l : ℕ} {z : Fin l}
    (changeAt : C.changes[t]? = some (.store (.ordinary z : PacketFormula d l I.m I.k)))
    (i : Fin I.n) (kept : Change.preserves (C.changes.take t) (.ordinary i) (.ordinary z))
    {s : ℕ} (after : t < s) :
    (C.earlier_stage s).Stores (.ordinary i) := by
  let f₀ : PacketFormula d l I.m I.k := .ordinary z
  let U := C.stage t
  let W := C.stage s
  have step : C.boundary (t+1) = C.boundary t+1 := C.boundary_succ changeAt
  have actual : E.instructions[C.boundary t]? = some (.absorb f₀) := by
    rw [C.instruction_inside changeAt le_rfl (by omega),Nat.sub_self]
    rfl
  have write := E.each_write _ _ actual d rfl
  change d = U.d+1 ∧ (E.atStep (C.boundary t+1)).d = U.d+1 ∧ _ at write
  obtain ⟨_,count,f,form,_,_⟩ := write
  obtain ⟨v,hv,eq⟩ := ordinary_of_equal_absorb' form.symm
  have afterStore : (C.stage (t+1)).d = U.d+1 := by
    unfold Segment.stage
    rwa [step]
  have slots := (C.stage_mono (Nat.succ_le_of_lt after)).d_le
  have available : U.d + 1 ≤ W.d := afterStore ▸ slots
  let a : Fin (W.d+1) := ⟨U.d+1,Nat.lt_succ_of_le available⟩
  have tailStep : U.Earlier W := C.stage_mono after.le
  have beforeLen : U.instructions.length = C.boundary t := by
    change (E.atStep (C.boundary t)).instructions.length = _
    rw [Endpoint.instructions, List.length_map, E.atStep_path_length (C.boundary_le t)]
  have inW : W.instructions[U.instructions.length]? = some (.absorb f) := by
    change (E.atStep (C.boundary s)).instructions[U.instructions.length]? = _
    have lt : C.boundary t < C.boundary s :=
      (by omega : C.boundary t < C.boundary (t+1)).trans_le
        (C.boundaries_mono (Nat.succ_le_of_lt after)).1
    rw [E.atStep_instructions (C.boundary_le s),beforeLen,List.getElem?_take_of_lt lt,actual,form]
  refine ⟨a,fun x hx => ?_⟩
  have value := tailStep.stored f inW a rfl x hx
  rw [eq] at value
  change (W.slots a).value x = U.inputAt W tailStep x (Fin.castAdd U.k v) at value
  change (W.slots a).value x = I.inputAt W ((C.earlier_stage t).trans tailStep) x (Fin.castAdd I.k i)
  rw [Endpoint.inputAt_trans (C.earlier_stage t) tailStep,Function.comp_apply,value]
  have keep : Change.preserves (C.atBoundary t).changes (InputPlace.ofIndex (Fin.castAdd I.k i))
      (InputPlace.ofIndex (Fin.castAdd U.k v)) := by
    rw [InputPlace.ofIndex_left,InputPlace.ofIndex_left,hv]
    exact kept
  exact ((C.atBoundary t).read_retained keep _).symm

/-- A calculation which stores each added ordinary input while it is unchanged
reads every added ordinary input at every boundary. -/
theorem StoresRecords.boundaryReads {C : Segment X I E} (h : C.StoresRecords) : C.BoundaryReads := by
  intro a _ i fresh
  obtain ⟨t,d,l,z,changeAt,kept⟩ := h i fresh
  by_cases le : a ≤ t
  · exact C.read_before_store i kept le
  · exact (C.atBoundary a).boundedOutput_of_store i
      (C.stored_after_store changeAt i kept (Nat.lt_of_not_le le))

#print axioms read_before_store
#print axioms stored_after_store
#print axioms StoresRecords.boundaryReads

end Hilbert16.CleanRoom.Segment
