import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.ReplayedAddedInputs
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.VisibleComposedSegment
import Hilbert16.Retest.PrefixSupport
/-! # The stored records of the composed calculation

Every input which the composed calculation added is stored while it is still an
independent ordinary input. An input added by the start of the prefix is stored
by the prefix; the replay stores the same input, shifted past the added block,
and keeps it until then. An input added by the start of the response is kept by
the replay and stored by the response.
Source: `05-elimination.tex:84–98,108–118,233–269,935–937`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem absorb_ordinary_retype {d n m k d' n' m' k' : ℕ} (z : Fin n)
    (hd : d = d') (hn : n = n') (hm : m = m') (hk : k = k') :
    Instruction.absorb (PacketFormula.ordinary z : PacketFormula d n m k) =
      Instruction.absorb (PacketFormula.ordinary (Fin.cast hn z) : PacketFormula d' n' m' k') := by
  subst hd hn hm hk
  rfl

/-- The replay of the store of an ordinary input stores that input shifted past
the added block. -/
theorem LiftedInstruction.absorb_ordinary {e M K d l M' K' : ℕ} {z : Fin l} {j : Instruction}
    (h : LiftedInstruction source e M K (.absorb (PacketFormula.ordinary z : PacketFormula d l M' K')) j) :
    ∃ z' : Fin (e+l), z'.val = e + z.val ∧
      j = .absorb (PacketFormula.ordinary z' : PacketFormula d (e+l) M K) := by
  obtain ⟨U,V,U',V',p,pass,size,hm,hk,step,_,_,names⟩ := h
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨f₀,old,new⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hd,hn,hm',hk',same⟩ := Instruction.absorb.inj old
  subst hd hn hm' hk'
  obtain rfl := eq_of_heq same
  have ord : V.n = e + U.n := by omega
  have count : V.d + 1 = U.d + 1 := by rw [names]
  refine ⟨Fin.cast ord (p.ordinary z),?_,?_⟩
  · show (p.ordinary z).val = e + z.val
    rw [pass.1,size]
  · rw [new]
    exact absorb_ordinary_retype (p.ordinary z) count ord hm hk

/-- A replayed store of an ordinary input is the store of the shifted input. -/
theorem LiftedRetestedChange.store_ordinary {e M K M' K' d l : ℕ} {z : Fin l} {c : Change M K}
    (h : LiftedRetestedChange source e (Change.store (PacketFormula.ordinary z : PacketFormula d l M' K')) c) :
    ∃ z' : Fin (e+l), z'.val = e + z.val ∧
      c = Change.store (PacketFormula.ordinary z' : PacketFormula d (e+l) M K) := by
  have pairs : List.Forall₂ (LiftedInstruction source e M K)
      [Instruction.absorb (PacketFormula.ordinary z : PacketFormula d l M' K')] c.instructions := h.1
  obtain ⟨j,rest,hj,hrest,eq⟩ := List.forall₂_cons_left_iff.mp pairs
  rw [List.forall₂_nil_left_iff] at hrest
  subst hrest
  obtain ⟨z',val,rfl⟩ := hj.absorb_ordinary
  refine ⟨z',val,?_⟩
  cases c
  case store d₁ n₁ f =>
    simp only [Change.instructions,List.cons.injEq,and_true] at eq
    obtain ⟨hd,hn,_,_,same⟩ := Instruction.absorb.inj eq
    subst hd hn
    rw [eq_of_heq same]
  all_goals simp [Change.instructions,Replacement.regular,Replacement.system,Replacement.thickness,
    Replacement.withFresh,Replacement.promotion] at eq

/-- An input added by the start of the prefix, stored by the prefix, is stored
by its replay, shifted past the added block. -/
theorem replayed_store_of_record {e M K M' K' : ℕ} {cs : List (Change M' K')} {ds : List (Change M K)}
    {f : Fin K' ↪o Fin K}
    (pairs : List.Forall₂ (fun c d => LiftedRetestedChange source e c d ∧ LiftedResidual e f c d) cs ds)
    {t d l : ℕ} {z : Fin l} {i : ℕ}
    (stored : cs[t]? = some (Change.store (PacketFormula.ordinary z : PacketFormula d l M' K')))
    (kept : Change.preserves (cs.take t) (.ordinary i) (.ordinary z)) :
    ∃ z' : Fin (e+l), ds[t]? = some (Change.store (PacketFormula.ordinary z' : PacketFormula d (e+l) M K)) ∧
      Change.preserves (ds.take t) (.ordinary (e+i)) (.ordinary z') := by
  have ht := (List.getElem?_eq_some_iff.mp stored).1
  have ht' : t < ds.length := pairs.length_eq ▸ ht
  have pair := (List.forall₂_iff_get.mp pairs).2 t ht ht'
  have left : cs.get ⟨t,ht⟩ = Change.store (PacketFormula.ordinary z : PacketFormula d l M' K') :=
    (List.getElem?_eq_some_iff.mp stored).2
  rw [left] at pair
  obtain ⟨z',val,eq⟩ := pair.1.store_ordinary
  refine ⟨z',?_,?_⟩
  · rw [List.getElem?_eq_getElem ht']
    exact congrArg some eq
  · have shifted := Change.preserves_shifted_ordinary (e := e)
      ((List.forall₂_take t pairs).imp fun _ _ h => fun i j old => h.1.keeps_shifted h.2 i j old) kept
    rw [val]
    exact shifted

theorem Change.cast_store_ordinary {m k m' k' d l : ℕ} (hm : m = m') (hk : k = k') (z : Fin l) :
    Change.cast hm hk (Change.store (PacketFormula.ordinary z : PacketFormula d l m k)) =
      Change.store (PacketFormula.ordinary z : PacketFormula d l m' k') := by
  subst hm hk
  rfl

/-- The composed calculation stores every input which it added.
Source: `05-elimination.tex:84–98,108–118,233–269,935–937`. -/
theorem composed_storesRecords {X I E J K E' : Endpoint source}
    (B : Segment X I E) (C : Segment X J K) (S : Segment E K E') (q : Retention I J)
    (pass : S.retention.Passive) (insertion : S.retention.sameInsertion q)
    (start : C.retention = B.retention.compose q)
    (pairs : List.Forall₂ (LiftedReplay source (K.n-E.n) q.free) B.changes C.changes)
    (old : B.StoresRecords) (new : S.StoresRecords) :
    (C.extend S.suffix).StoresRecords := by
  have qpass := insertion.2.2.1
  have size := insertion.2.2.2
  have leJ : I.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  have leK : E.n ≤ K.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding S.retention.ordinary
  intro j fresh
  change Fin.castAdd J.k j ∉ range C.retention.position at fresh
  rw [start] at fresh
  by_cases small : j.val < K.n - E.n
  · let j' : Fin K.n := ⟨j.val,by omega⟩
    have fresh' : Fin.castAdd K.k j' ∉ range S.retention.position := by
      rintro ⟨y,hy⟩
      induction y using Fin.addCases with
      | left i =>
        simp only [Retention.position,Fin.addCases_left] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_castAdd,j'] at val
        rw [pass.1] at val
        omega
      | right g =>
        simp only [Retention.position,Fin.addCases_right] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_natAdd,Fin.val_castAdd,j'] at val
        omega
    obtain ⟨t,d,l,z,stored,kept⟩ := new j' fresh'
    refine ⟨C.changes.length + t,d,l,z,?_,?_⟩
    · rw [Segment.extend_getElem?_tail]
      have read : S.suffix.changes[t]? =
          some (Change.store (PacketFormula.ordinary z : PacketFormula d l K.m K.k)) := stored
      rw [read,Option.map_some,Change.cast_store_ordinary]
    · rw [Segment.extend_changes,List.take_length_add_append,← List.map_take]
      apply Change.preserves_append _ _
        (LiftedRetestedChange.preserves_added_ordinary (pairs.imp fun _ _ h => h.1) small)
      exact (Change.preserves_cast _ _ _ _ _).mpr kept
  · let i : Fin I.n := ⟨j.val - (K.n - E.n),by omega⟩
    have image : Fin.castAdd J.k j = q.position (Fin.castAdd I.k i) := by
      simp only [Retention.position,Fin.addCases_left]
      congr 1
      apply Fin.ext
      rw [qpass.1]
      simp only [i]
      omega
    have fresh' : Fin.castAdd I.k i ∉ range B.retention.position := by
      rintro ⟨y,hy⟩
      apply fresh
      refine ⟨y,?_⟩
      rw [Retention.compose_position,Function.comp_apply,hy,image]
    obtain ⟨t,d,l,z,stored,kept⟩ := old i fresh'
    obtain ⟨z',stored',kept'⟩ := replayed_store_of_record (pairs.imp fun _ _ h => ⟨h.1,h.2.1⟩) stored kept
    have ht : t < C.changes.length := (List.getElem?_eq_some_iff.mp stored').1
    refine ⟨t,d,K.n - E.n + l,z',?_,?_⟩
    · rw [Segment.extend_getElem? _ _ ht]
      exact stored'
    · rw [Segment.extend_changes,List.take_append_of_le_length ht.le]
      have eq : K.n - E.n + i.val = j.val := by simp only [i]; omega
      rw [eq] at kept'
      exact kept'

#print axioms LiftedInstruction.absorb_ordinary
#print axioms LiftedRetestedChange.store_ordinary
#print axioms replayed_store_of_record
#print axioms Change.cast_store_ordinary
#print axioms composed_storesRecords

end Hilbert16.CleanRoom
