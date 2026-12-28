import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.PassiveBoundary
import Hilbert16.CleanRoom.PassiveCapacity
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveEnumeration
import Hilbert16.CleanRoom.PassiveInjection
import Hilbert16.CleanRoom.PassiveSegment
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplacementAssignment
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The number of available arguments along the segment

At the end the layout specifies the exogenous arguments.
Each earlier promotion has its own new input at the time
of the change. Count these positions back from the end.
Source: `05-elimination.tex:84–98,233–249,413–418,649–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E}

namespace Segment

def residualPositions (C : Segment X I E) : Prop :=
  ∀ {i a d : ℕ} {r : Space a} {p : Promotion a I.m I.k}
    {v : Option (PacketFormula d (a + 1) I.m I.k)}, C.changes[i]? = some (.promotion d r p v) →
      ∃ j ∉ range C.retention.position, Change.preserves (C.changes.take i) (InputPlace.ofIndex j)
        (InputPlace.residual p.residual)

def capacity (C : Segment X I E) : Prop :=
  X.n + X.k ≤ E.n + I.k ∧
  E.n + I.k ≤ X.n + X.k + (Shape.passiveInputs C.retention.position C.shape).card

end Segment

theorem Layout.capacity (L : Layout C e r) : C.capacity := by
  have size := Fintype.card_congr L.perm
  simp only [Fintype.card_fin] at size
  have enough : e ≤ (Shape.passiveInputs C.retention.position C.shape).card := by
    have mem (i : Fin e) : L.exogenous i ∈ Shape.passiveInputs C.retention.position C.shape :=
      Shape.mem_passiveInputs.mpr ⟨(L.added _).mp (.inr ⟨i, rfl⟩), _, L.passive i⟩
    let pos : Fin e ↪ ↥(Shape.passiveInputs C.retention.position C.shape) :=
      ⟨fun i => ⟨L.exogenous i, mem i⟩, fun _ _ h => L.exogenous.injective (congrArg Subtype.val h)⟩
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_embedding pos
  have free := C.sameFree
  unfold Segment.capacity
  omega

theorem Layout.boundary_capacity (L : Layout C e r)
    (whole : C.noRestriction) (origins : C.residualPositions)
    {j : ℕ} (hj : j ≤ C.changes.length) : (C.atBoundary j).capacity := by
  refine Change.passiveInputs_prefix (old := C.retention.position) (cs := C.changes)
    (fun t => (C.stage t).n) (fun t => (C.atBoundary t).shape_fits) whole origins ?_ hj
  rw [C.stage_last]
  exact L.capacity

theorem Segment.capacity.layout {E : Endpoint source} {B : Segment X I E}
    (cap : B.capacity) (stored : B.earlier.StoresOrdinary) :
    let extra := E.n + I.k - (X.n + X.k)
    let le := Nat.sub_le_iff_le_add'.mpr cap.2
    ∃ (L : Layout B extra (Shape.recordInputs B.retention.position B.shape le).card),
      L.records = Shape.records B.retention.position B.shape le ∧
      L.exogenous = Shape.exogenous B.retention.position B.shape le := by
  intro extra le
  have size : X.n + extra + X.k = E.n + I.k := by
    have := cap.1
    unfold extra
    omega
  have old (j : Fin X.k) : Fin.natAdd I.n (B.retention.free j) ∈ range B.retention.position :=
    ⟨Fin.natAdd X.n j, by simp only [Retention.position, Fin.addCases_right]⟩
  obtain ⟨π, fixed, passive⟩ := Shape.passive_permutation B.retention.position
    B.retention.free.toEmbedding old B.shape_fits size le
  let L : Layout B extra (Shape.recordInputs B.retention.position B.shape le).card := {
    perm := π.trans (finCongr (congrArg (E.n + ·) B.sameFree))
    old := fun j => by
      rw [Equiv.trans_apply, fixed]
      exact Fin.ext rfl
    records := Shape.records B.retention.position B.shape le
    exogenous := Shape.exogenous B.retention.position B.shape le
    added := Shape.partition _ _ _
    disjoint := Shape.disjoint_positions _ _ _
    passive := fun i => by
      rw [Equiv.trans_apply, finCongr_apply, InputPlace.ofIndex_cast B.sameFree]
      exact passive i
    free_records := fun i j eq x _ => by rw [eq]; exact B.read_added_free x j
    bounded_records := fun i j eq => by rw [eq]; exact B.boundedOutput_of_store j (stored j) }
  exact ⟨L, rfl, rfl⟩

#print axioms Layout.capacity
#print axioms Layout.boundary_capacity
#print axioms Segment.capacity.layout

end Hilbert16.CleanRoom
