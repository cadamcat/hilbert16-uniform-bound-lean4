import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FloorRoom
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootInsertion
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TestedPrimitive
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common clock of an initial floor insertion

The selected real regime of the computed primitive test gives
the time shift of both independent blocks and the exact clock
of the retained physical inputs.
Source: `04-calculus.tex:1107–1125`, `05-elimination.tex:593–605,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {pos : P.Positive}
  {record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)}
  (R : FloorPlan (atRoot source pos record))
  (ok : (Refinement.retest source R.extension R.free).isSome)

private theorem before_initial {C : Endpoint source}
    (h : C.Earlier (atRoot source pos record)) : C.path = [] := by
  rcases h with rfl | ⟨p,hp,_⟩
  · rfl
  · change p ∈ ([] : List (Position _ _)) at hp
    cases hp

set_option maxHeartbeats 1500000 in
theorem of_root_test
    (rows : R.primitiveRows (Refinement.core source R.extension R.free ok) (Nat.sub_le _ _))
    (room : R.addedRoom (Refinement.core source R.extension R.free ok).freeDomain id) :
    R.Permitted (Segment.identity (atRoot source pos record)) [] := by
  let eligibleRows := rows.forget
  let X := atRoot source pos record
  let Y := R.initial ok eligibleRows
  let g := R.rootRetention ok eligibleRows
  let u := fun a : ℕ => a + R.firstIndex ok
  have hu : StrictMono u := fun _ _ h => Nat.add_lt_add_right h _
  let v := R.extension.subsequence ∘ u
  refine ⟨Y.Tag,Y.n,Y.d,Y.b,Y.slots,Y.anchors,Y.history,g,
    Refinement.clock source R.extension R.free ok, rfl,
    R.tested_primitive ok eligibleRows, HEq.rfl, HEq.rfl, rows, u,v,id,hu,R.extension.strictMono.comp hu,
    strictMono_id,(fun _ h => by cases h), ?_, ?_, room.along hu⟩
  · intro a
    refine ⟨rfl,?_,rfl,?_,?_⟩
    · rw [Endpoint.indexAt_self]
      rfl
    · intro j _ l same
      have eq : j = l := Fin.ext same
      subst l
      change Y.anchors.point a (Fin.castAdd Y.k j) = _
      erw [R.first_point ok eligibleRows]
      exact Fin.append_left _ _ _
    · intro j _
      change Y.anchors.point a (Fin.natAdd Y.n j) = _
      erw [R.first_point ok eligibleRows]
      exact Fin.append_right _ _ _
  · intro C _ later last
    rw [before_initial later] at last
    cases last

#print axioms of_root_test

end Hilbert16.CleanRoom.FloorPlan
