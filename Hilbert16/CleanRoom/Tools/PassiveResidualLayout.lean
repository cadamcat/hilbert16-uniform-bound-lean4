import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PassiveResidualPermutation
/-! # The retained layout with one passive residual -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E J D : Endpoint source}
  {C : Segment X I E} {V : Segment X J D}

/-- The retested layout keeps all records at their retained positions
and treats the one newly inserted residual as exogenous. The
given record readings are those of the actual retested changes.
Source: `05-elimination.tex:84–98,233–249,818–845`. -/
def addPassive (L : Layout C 0 r) (p : Retention I J) (q : Retention E D)
    (u : Fin (J.n + J.k)) (v : Fin (D.n + D.k))
    (freshStart : u ∉ range p.position) (freshEnd : v ∉ range q.position)
    (startSize : J.n + J.k = I.n + I.k + 1) (endSize : D.n + D.k = E.n + E.k + 1)
    (positions : V.retention.position = p.position ∘ C.retention.position)
    (oldFree : ∀ j, V.oldFree j = q.free (C.oldFree j))
    (unchanged : Change.preserves V.changes (InputPlace.ofIndex u) (InputPlace.ofIndex v))
    (freeRead : ∀ i j, p.position (L.records i) = Fin.natAdd J.n j →
      ∀ x ∈ D.field.core.realDomain, V.atStart x (p.position (L.records i)) =
        D.field.freeInput x (Fin.cast V.sameFree j))
    (boundedRead : ∀ i j, p.position (L.records i) = Fin.castAdd J.k j →
      V.boundedOutput (p.position (L.records i))) :
    Layout V 1 r := by
  let retain : Fin (I.n + I.k) ↪ Fin (J.n + J.k) := ⟨p.position, p.position_injective⟩
  let records := L.records.trans retain
  let exogenous : Fin 1 ↪ Fin (J.n + J.k) := ⟨fun _ => u, fun _ _ _ => Subsingleton.elim _ _⟩
  have prior (j : Fin (I.n + I.k)) : j ∈ range L.records ↔ j ∉ range C.retention.position := by
    refine ⟨fun hj => (L.added j).mp (.inl hj), fun hj => ?_⟩
    rcases (L.added j).mpr hj with record | extra
    · exact record
    · obtain ⟨i, _⟩ := extra
      exact i.elim0
  refine
    { perm := L.addPassivePermutation q v freshEnd endSize
      old := ?_
      records := records
      exogenous := exogenous
      added := ?_
      disjoint := ?_
      passive := ?_
      free_records := freeRead
      bounded_records := boundedRead }
  · intro j
    have free : L.perm (Fin.natAdd X.n j) = Fin.natAdd E.n (C.oldFree j) := by
      simpa only [Nat.add_zero] using L.old j
    rw [addPassivePermutation_free, free, oldFree]
    simp only [Retention.position, Fin.addCases_right]
  · intro j
    rw [positions]
    constructor
    · rintro (⟨a,rfl⟩ | ⟨a,rfl⟩) ⟨b,hb⟩
      · exact (prior _).mp ⟨a,rfl⟩ ⟨b, p.position_injective hb⟩
      · exact freshStart ⟨C.retention.position b, hb⟩
    · intro new
      obtain ⟨a, ha⟩ := (p.oneExtraOrder u freshStart startSize).surjective j
      cases a with
      | inl a =>
        change p.position a = j at ha
        obtain rfl := ha.symm
        have h : a ∉ range C.retention.position := by
          rintro ⟨j,rfl⟩
          exact new ⟨j,rfl⟩
        obtain ⟨z,hz⟩ := (prior a).mpr h
        exact Or.inl ⟨z, congrArg p.position hz⟩
      | inr a =>
        exact Or.inr ⟨a,ha⟩
  · apply Set.disjoint_left.mpr
    rintro j ⟨i,rfl⟩ ⟨a,ha⟩
    exact freshStart ⟨L.records i, ha.symm⟩
  · intro j
    rw [addPassivePermutation_extra]
    exact unchanged

/-- Actual ordinary stores supply the bounded outputs. Free
record readings follow from the unchanged free inputs. -/
def addPassive_of_stores (L : Layout C 0 r) (p : Retention I J) (q : Retention E D)
    (u : Fin (J.n + J.k)) (v : Fin (D.n + D.k))
    (freshStart : u ∉ range p.position) (freshEnd : v ∉ range q.position)
    (startSize : J.n + J.k = I.n + I.k + 1) (endSize : D.n + D.k = E.n + E.k + 1)
    (positions : V.retention.position = p.position ∘ C.retention.position)
    (oldFree : ∀ j, V.oldFree j = q.free (C.oldFree j))
    (unchanged : Change.preserves V.changes (InputPlace.ofIndex u) (InputPlace.ofIndex v))
    (stored : V.earlier.StoresOrdinary) : Layout V 1 r := by
  apply L.addPassive p q u v freshStart freshEnd startSize endSize positions oldFree unchanged
  · intro i j record x _
    rw [record]
    obtain ⟨eq, read⟩ := Endpoint.inputAt_free V.earlier
    have result := read x (Fin.cast eq j)
    rw [Fin.cast_cast, Fin.cast_eq_self] at result
    exact result
  · intro i j record
    rw [record]
    exact V.boundedOutput_of_store j (stored j)

#print axioms addPassive_of_stores
#print axioms addPassive

end Hilbert16.CleanRoom.Layout
