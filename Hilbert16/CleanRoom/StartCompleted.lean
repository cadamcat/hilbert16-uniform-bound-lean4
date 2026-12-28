import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TransportedBall
/-! # The initial prefix and its selected domain

All unconsumed added inputs are exogenous at the initial prefix.
A room at the end of the segment supplies the required cut ball at the
start. The physical hit gives exactly its original free coordinates.
Source: `05-elimination.tex:84–98,383–400,413–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  (C : Segment X I E) {ρ : ℕ → ℝ} {D : PrefixData I} {pw : ℕ}

theorem startLayout_center (hits : C.Hits) (i : ℕ) :
    C.startLayout.assemble (I.indexAt E C.earlier i) (C.startPoint i) = C.hitAt I C.earlier i :=
  C.startLayout.assemble_transport C.earlier rfl hits (fun _ => C.atZero_input _) i

theorem completed_zero (order : ℕ) (data : D.recordOrder 0 = [] ∧
    D.exogenousOrder 0 = List.ofFn C.retention.extra ∧ D.powers 0 = Powers.start pw)
    (center : ∀ᶠ i in atTop, C.startLayout.assemble (I.indexAt E C.earlier i) (C.startPoint i) =
      C.hitAt I C.earlier i) (room : C.HitRoom I C.earlier ρ pw) :
    C.Completed 0 ρ order D := by
  unfold Completed
  rw [stage_zero]
  dsimp only
  rw [show C.structuralIndex 0 = 0 by simp [structuralIndex], data.1, data.2.1, data.2.2]
  refine ⟨C.atZero, C.earlier, rfl, rfl, by simp [atZero], ?_, _, _, C.startLayout,
    center, List.ofFn_zero, rfl, (C.startLayout_bounds order center room).forward⟩
  intro i
  exact ⟨C.earlier.inside _ (E.anchors.admissible i), C.atZero_input _⟩

theorem completed_zero_of_hits (order : ℕ) (data : D.recordOrder 0 = [] ∧
    D.exogenousOrder 0 = List.ofFn C.retention.extra ∧ D.powers 0 = Powers.start pw)
    (hits : C.Hits) (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (room : RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
      E.field.core.realDomain) :
    C.Completed 0 ρ order D := by
  refine C.completed_zero order data (Eventually.of_forall (C.startLayout_center hits)) ?_
  have eq : C.hitSlice I C.earlier =
      frozenSlice (fun j => C.retention.free j) (C.hitAt I C.earlier) :=
    funext (C.hitSlice_eq C.earlier rfl)
  unfold HitRoom
  rw [eq]
  exact C.earlier.transported_ball (freeD := fun j => C.retention.free j) (fun _ => rfl)
    unit room

#print axioms startLayout_center
#print axioms completed_zero
#print axioms completed_zero_of_hits

end Hilbert16.CleanRoom.Segment
