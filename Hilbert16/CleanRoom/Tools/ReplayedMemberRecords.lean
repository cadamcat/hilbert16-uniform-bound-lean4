import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComposedLayout
import Hilbert16.CleanRoom.Tools.ComposedRecords
import Hilbert16.CleanRoom.Tools.LiftedMemberLayout
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.ReplayedMemberCut
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StoredRecordReads
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The bounded records of a replayed member

A block which stores each of its added ordinary inputs while it is unchanged is
replayed with a store of the shifted input at the same change. So every bounded
record of the block is, on the replaying member, an input stored by the member,
and a bounded output of the member and of every continuation of it. A layout of
the member is a layout of the member followed by quiet changes which keep the
numbers of inputs.
Source: `05-elimination.tex:84–98,108–118,233–269,935–937`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

/-- An input which a change stores while it is unchanged is a bounded output of
the calculation. -/
theorem boundedOutput_of_stored_input {X I E : Endpoint source} (C : Segment X I E) {t d l : ℕ}
    {z : Fin l} (changeAt : C.changes[t]? = some (.store (.ordinary z : PacketFormula d l I.m I.k)))
    (i : Fin I.n) (kept : Change.preserves (C.changes.take t) (.ordinary i) (.ordinary z)) :
    C.boundedOutput (Fin.castAdd I.k i) :=
  C.boundedOutput_of_last _ ((C.atBoundary C.changes.length).boundedOutput_of_store i
    (C.stored_after_store changeAt i kept (List.getElem?_eq_some_iff.mp changeAt).1))

/-- A store of a list is a store of every continuation of the list. -/
theorem boundedOutput_of_stored_prefix {X I E E' : Endpoint source} (C : Segment X I E)
    (C' : Segment X I E') (pre : ∃ rest, C'.changes = C.changes ++ rest) {t d l : ℕ}
    {z : Fin l} (changeAt : C.changes[t]? = some (.store (.ordinary z : PacketFormula d l I.m I.k)))
    (i : Fin I.n) (kept : Change.preserves (C.changes.take t) (.ordinary i) (.ordinary z)) :
    C'.boundedOutput (Fin.castAdd I.k i) := by
  obtain ⟨rest,eq⟩ := pre
  have ht : t < C.changes.length := (List.getElem?_eq_some_iff.mp changeAt).1
  have changeAt' : C'.changes[t]? = some (.store (.ordinary z : PacketFormula d l I.m I.k)) := by
    rw [eq,List.getElem?_append_left ht]
    exact changeAt
  have kept' : Change.preserves (C'.changes.take t) (.ordinary i) (.ordinary z) := by
    rw [eq,List.take_append_of_le_length ht.le]
    exact kept
  exact C'.boundedOutput_of_stored_input changeAt' i kept'

/-- Every bounded record of a block which stores its records, placed by a
passive realization of its start, is a bounded output of each continuation of
a member which replays the block one change for each change. -/
theorem replayed_bounded_records {Z I V J K E' : Endpoint source} {B : Segment Z I V} {r : ℕ}
    (L : Layout B 0 r) (stores : B.StoresRecords) {C : Segment Z J K} {p : Retention I J}
    (pPass : p.Passive) (size : J.n - I.n = K.n - V.n)
    (pairs : List.Forall₂ (fun c d => LiftedRetestedChange source (K.n - V.n) c d ∧
      LiftedResidual (K.n - V.n) p.free c d) B.changes C.changes)
    (C' : Segment Z J E') (pre : ∃ rest, C'.changes = C.changes ++ rest) :
    ∀ i j, p.position (L.records i) = Fin.castAdd J.k j → C'.boundedOutput (p.position (L.records i)) := by
  intro i j h
  have fresh := (L.added (L.records i)).mp (Or.inl ⟨i,rfl⟩)
  obtain ⟨l,hl⟩ : ∃ l, L.records i = l := ⟨_,rfl⟩
  rw [hl] at h fresh ⊢
  revert h fresh
  induction l using Fin.addCases with
  | right g =>
    intro _ h
    exfalso
    have val := congrArg Fin.val h
    simp only [Retention.position,Fin.addCases_right,Fin.val_natAdd,Fin.val_castAdd] at val
    omega
  | left i₀ =>
    intro fresh _
    obtain ⟨t,d,l,z,stored,kept⟩ := stores i₀ fresh
    obtain ⟨z',stored',kept'⟩ := replayed_store_of_record pairs stored kept
    have lt : K.n - V.n + i₀.val < J.n := by
      have := (p.ordinary i₀).isLt
      rw [pPass.1 i₀,size] at this
      exact this
    have read := C.boundedOutput_of_stored_prefix C' pre stored' ⟨K.n - V.n + i₀.val,lt⟩ kept'
    have image : p.position (Fin.castAdd I.k i₀) = Fin.castAdd J.k ⟨K.n - V.n + i₀.val,lt⟩ := by
      simp only [Retention.position,Fin.addCases_left]
      congr 1
      apply Fin.ext
      rw [pPass.1 i₀,size]
    rw [image]
    exact read

end Segment

/-- Changes without shape keep every input place. -/
theorem Change.preserves_of_shapeless {M K : ℕ} (cs : List (Change M K))
    (quiet : ∀ c ∈ cs, c.shape = none) (y : InputPlace) : Change.preserves cs y y := by
  have empty : cs.filterMap Change.shape = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro sh mem
    obtain ⟨c,hc,eq⟩ := List.mem_filterMap.mp mem
    rw [quiet c hc] at eq
    contradiction
  unfold Change.preserves
  rw [empty]
  rfl

theorem Change.shape_cast_none {m k m' k' : ℕ} (hm : m = m') (hk : k = k') (c : Change m k)
    (h : c.shape = none) : (c.cast hm hk).shape = none := by
  subst hm
  subst hk
  exact h

theorem InputPlace.ofIndex_finCongr {n k n' k' : ℕ} (hn : n = n') (hk : k = k') (h : n + k = n' + k')
    (y : Fin (n+k)) : InputPlace.ofIndex (n := n') (k := k') (finCongr h y) = InputPlace.ofIndex y := by
  subst hn
  subst hk
  rfl

/-- A layout of a calculation is a layout of the calculation followed by
changes without shape which keep the numbers of inputs, given the bounded
records of the continued calculation. -/
def Layout.extendQuiet {X I K E' : Endpoint source} {C : Segment X I K} {e r : ℕ} (L : Layout C e r)
    (S : Segment K K E') (hn : E'.n = K.n) (hk : E'.k = K.k)
    (quiet : ∀ c ∈ S.changes, c.shape = none)
    (bounded : ∀ i j, L.records i = Fin.castAdd I.k j → (C.extend S).boundedOutput (L.records i)) :
    Layout (C.extend S) e r where
  perm := L.perm.trans (finCongr (by rw [hn,hk]))
  old j := by
    apply Fin.ext
    have h := congrArg Fin.val (L.old j)
    simp only [Equiv.trans_apply,finCongr_apply,Fin.val_cast,Fin.val_natAdd] at h ⊢
    rw [h,hn]
    rfl
  records := L.records
  exogenous := L.exogenous
  added := L.added
  disjoint := L.disjoint
  passive i := by
    simp only [Equiv.trans_apply]
    rw [InputPlace.ofIndex_finCongr hn.symm hk.symm]
    rw [Segment.extend_changes]
    apply Change.preserves_append _ _ (L.passive i)
    apply Change.preserves_of_shapeless
    intro c hc
    obtain ⟨c',hc',rfl⟩ := List.mem_map.mp hc
    exact Change.shape_cast_none _ _ c' (quiet c' hc')
  free_records i j h x _ := by
    rw [h]
    exact (C.extend S).atStart_free x j
  bounded_records := bounded

#print axioms Segment.boundedOutput_of_stored_input
#print axioms Segment.boundedOutput_of_stored_prefix
#print axioms Segment.replayed_bounded_records
#print axioms Change.preserves_of_shapeless
#print axioms InputPlace.ofIndex_finCongr

end Hilbert16.CleanRoom
