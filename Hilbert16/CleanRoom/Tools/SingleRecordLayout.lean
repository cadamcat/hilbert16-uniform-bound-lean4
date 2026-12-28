import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveEnumeration
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartLayout
/-! # Layouts for a single residual and a single thickness

When exactly one added independent position is consumed, the
remaining square is physical and that position is its only record.
If all added positions survive a dimension-preserving change, they
remain exogenous and there are no consumed records.
Source: `05-elimination.tex:84–118,636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

/-- The extra count agrees with the difference in independent
input counts, by the initial coordinate permutation. -/
theorem _root_.Hilbert16.CleanRoom.Retention.addedCount_card (p : Retention X I) :
    X.n + p.addedCount + X.k = I.n+I.k := by
  simpa only [Fintype.card_fin] using Fintype.card_congr p.startOrder

/-- The one residual yields a layout with exactly one record and no
exogenous inputs. The record's ordinary reading must have been paid
by an actual retained coordinate or stored slot. -/
theorem single_record (C : Segment X I E) (one : C.retention.addedCount = 1)
    (dim : E.n+E.k = X.n+X.k)
    (records : ∀ j : Fin I.n, Fin.castAdd I.k j ∉ range C.retention.position →
      C.boundedOutput (Fin.castAdd I.k j)) : Nonempty (Layout C 0 1) := by
  let permFree : Fin X.k ↪ Fin (E.n+E.k) := ⟨fun j => Fin.natAdd E.n (C.oldFree j),fun a b eq => by
    apply C.retention.free.injective
    apply Fin.ext
    have read := congrArg Fin.val eq
    simp only [Fin.val_natAdd,Segment.oldFree,Fin.val_cast] at read
    omega⟩
  obtain ⟨perm,old,_⟩ := positions_permutation (x := X.n)
    (⟨Fin.elim0,fun j => Fin.elim0 j⟩ : Fin 0 ↪ Fin (E.n+E.k)) permFree
    (fun j => Fin.elim0 j) (by omega)
  let recordEmbedding : Fin 1 ↪ Fin (I.n+I.k) := (finCongr one.symm).toEmbedding.trans C.retention.extra
  have rangeRec : range recordEmbedding = range C.retention.extra := by
    ext j
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨finCongr one.symm i,rfl⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := (finCongr one.symm).surjective i
      exact ⟨j,rfl⟩
  refine ⟨⟨perm,old,recordEmbedding,⟨Fin.elim0,fun j => Fin.elim0 j⟩,?_,?_,fun i => Fin.elim0 i,?_,?_⟩⟩
  · intro j
    rw [rangeRec,C.retention.mem_extra]
    constructor
    · rintro (h | ⟨i,_⟩)
      · exact h
      · exact Fin.elim0 i
    · exact Or.inl
  · exact disjoint_left.mpr fun _ _ h => h.elim fun i _ => Fin.elim0 i
  · intro i j eq x inside
    rw [eq]
    exact C.read_added_free x j
  · intro i j eq
    rw [eq]
    apply records j
    apply (C.retention.mem_extra _).mp
    rw [← rangeRec,← eq]
    exact ⟨i,rfl⟩

/-- A dimension-preserving continuation in which each added input
keeps its independent position has no consumed records. -/
def all_exogenous (C : Segment X I E) (dim : I.n = E.n)
    (trace : ∀ j : Fin C.retention.addedCount,
      Change.preserves C.changes (InputPlace.ofIndex (C.retention.extra j))
        (InputPlace.ofIndex (Fin.cast (by rw [dim,C.sameFree]) (C.retention.extra j)))) :
    Layout C C.retention.addedCount 0 where
  perm := C.retention.startOrder.trans (finCongr (by rw [dim,C.sameFree]))
  old j := by
    rw [Equiv.trans_apply,C.retention.startOrder_free]
    apply Fin.ext
    change I.n+(C.retention.free j).val = E.n+(C.oldFree j).val
    rw [dim]
    rfl
  records := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  exogenous := C.retention.extra
  added j := by
    rw [← C.retention.mem_extra]
    constructor
    · rintro (⟨i,_⟩ | h)
      · exact Fin.elim0 i
      · exact h
    · exact Or.inr
  disjoint := disjoint_left.mpr fun _ h _ => h.elim fun i _ => Fin.elim0 i
  passive j := by
    rw [Equiv.trans_apply,C.retention.startOrder_extra]
    exact trace j
  free_records := fun i => Fin.elim0 i
  bounded_records := fun i => Fin.elim0 i

#print axioms single_record
#print axioms all_exogenous

end Hilbert16.CleanRoom.Layout
