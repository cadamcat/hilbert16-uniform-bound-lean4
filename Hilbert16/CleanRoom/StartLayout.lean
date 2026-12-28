import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The initial layout before any coordinate replacement

The added inputs on the retested chart are all still independent.
Place them between the retained ordinary and free blocks. The physical
projection and these remaining coordinates then form the identity.
Source: `05-elimination.tex:84–98,334–352,413–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

namespace Retention

open Classical

variable (p : Retention X I)

/-- Count the independent positions introduced by the retest. -/
def addedCount := Fintype.card {i // i ∉ range p.position}

def addedPositions : Fin p.addedCount ≃ {i // i ∉ range p.position} :=
  (Fintype.equivFin _).symm

def extra : Fin p.addedCount ↪ Fin (I.n + I.k) where
  toFun i := (p.addedPositions i).val
  inj' _ _ eq := p.addedPositions.injective (Subtype.ext eq)

theorem mem_extra (i : Fin (I.n + I.k)) : i ∈ range p.extra ↔ i ∉ range p.position := by
  constructor
  · rintro ⟨j, rfl⟩
    exact (p.addedPositions j).property
  · intro hi
    obtain ⟨j, hj⟩ := p.addedPositions.surjective ⟨i, hi⟩
    exact ⟨j, congrArg Subtype.val hj⟩

def startOrder : Fin ((X.n + p.addedCount) + X.k) ≃ Fin (I.n + I.k) :=
  let split : Fin ((X.n + p.addedCount) + X.k) ≃ (Fin X.n ⊕ Fin p.addedCount) ⊕ Fin X.k :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let swap : (Fin X.n ⊕ Fin p.addedCount) ⊕ Fin X.k ≃ (Fin X.n ⊕ Fin X.k) ⊕ Fin p.addedCount :=
    (Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)
  let keep := finSumFinEquiv.trans (Equiv.ofInjective p.position p.position_injective)
  split.trans (swap.trans ((Equiv.sumCongr keep p.addedPositions).trans
    (Equiv.sumCompl (fun i => i ∈ range p.position))))

theorem startOrder_ordinary (j : Fin X.n) :
    p.startOrder (Fin.castAdd X.k (Fin.castAdd p.addedCount j)) = Fin.castAdd I.k (p.ordinary j) := by
  simp [startOrder, position]

theorem startOrder_free (j : Fin X.k) :
    p.startOrder (Fin.natAdd (X.n + p.addedCount) j) = Fin.natAdd I.n (p.free j) := by
  simp [startOrder, position]

theorem startOrder_extra (j : Fin p.addedCount) :
    p.startOrder (Fin.castAdd X.k (Fin.natAdd X.n j)) = p.extra j := by
  simp [startOrder, extra]
  rfl

end Retention

namespace Segment

variable (C : Segment X I E)

def atZero : Segment X I I where
  retention := C.retention
  clock := C.clock
  initial := C.initial
  earlier := Or.inl rfl
  sameFlag := rfl
  sameFree := rfl
  changes := []
  expands := by simp

theorem atZero_atStart : C.atZero.atStart = id := I.inputAt_self _

theorem atZero_input (x : Space (I.n + I.k)) :
    C.atZero.input x = C.retention.project x := by
  rw [input, atZero_atStart]
  rfl

def startLayout : Layout C.atZero C.retention.addedCount 0 where
  perm := C.retention.startOrder
  old := C.retention.startOrder_free
  records := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  exogenous := C.retention.extra
  added j := by
    refine ⟨?_, fun h => Or.inr ((C.retention.mem_extra j).mpr h)⟩
    rintro (⟨i, _⟩ | h)
    · exact Fin.elim0 i
    · exact (C.retention.mem_extra j).mp h
  disjoint := disjoint_left.mpr fun _ h _ => h.elim fun i _ => Fin.elim0 i
  passive i := by rw [C.retention.startOrder_extra]; rfl
  free_records i := Fin.elim0 i
  bounded_records i := Fin.elim0 i

theorem startLayout_square (a : ℕ) : C.startLayout.square a = id := by
  funext z i
  unfold Layout.square Layout.physical
  rw [atZero_input]
  induction i using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    change C.retention.project (C.startLayout.assemble a z) (Fin.castAdd X.k j) = _
    rw [Retention.project, Fin.append_left]
    rw [← C.retention.startOrder_ordinary]
    simp only [Layout.assemble, startLayout, Equiv.symm_apply_apply, Fin.append_left, id_eq]
  | right j => rw [Fin.append_right]; rfl

end Segment

#print axioms Retention.mem_extra
#print axioms Retention.startOrder_ordinary
#print axioms Retention.startOrder_free
#print axioms Retention.startOrder_extra
#print axioms Segment.startLayout_square

end Hilbert16.CleanRoom
