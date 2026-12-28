import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.CompletedComparedValidChange
import Hilbert16.CleanRoom.Tools.CompletedMarkedCoalescence
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.TrackedRegime
/-! # The corresponding fields at the retained grouped change boundaries -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X X' I I' E D E' : Endpoint source} {B : Segment X I E} {C : Segment X' I' E'}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected corresponding instruction receipts include the old
and new stages before each retained grouped change. A later selection
and cut leave these actual earlier stages unchanged. -/
theorem completed_compared_change_stages {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ}
    (ref : I.ComparedFieldsAt I' x t) (changes : HEq (C.changes.take B.changes.length) B.changes)
    (later : D.Earlier E') (list : D.instructions = I'.instructions ++ E.instructions.drop I.path.length)
    (stages : ∀ j ≤ (E.instructions.drop I.path.length).length,
      let U := E.atStep (I.path.length+j)
      ∃ (y : ℕ → Space (U.n+U.k)) (u : ℕ → ℕ),
        U.ComparedFieldsAt (D.atStep (I'.path.length+j)) y u ∧ RegimeAt U.field.core y) :
    ∀ j ≤ B.changes.length, ∃ (y : ℕ → Space ((B.stage j).n+(B.stage j).k)) (u : ℕ → ℕ),
      (B.stage j).ComparedFieldsAt (C.stage j) y u ∧ RegimeAt (B.stage j).field.core y := by
  obtain ⟨Tag,Z,W,H,rfl,_,_,_,_⟩ := ref
  have listEq := eq_of_heq changes
  intro j hj
  let d := ((B.changes.take j).flatMap Change.instructions).length
  have bound : d ≤ (E.instructions.drop I.path.length).length := by
    have be := B.boundary_le j
    have le : I.path.length ≤ E.path.length := by
      have eq := congrArg List.length B.expands
      simp only [Endpoint.instructions,List.length_map,List.length_append] at eq
      omega
    have be' : I.path.length+d ≤ E.path.length := by
      simpa only [Segment.boundary,Endpoint.instructions,List.length_map,d] using be
    rw [List.length_drop,Endpoint.instructions,List.length_map]
    omega
  obtain ⟨y,u,receipt,regime⟩ := stages d bound
  have oldEq : B.stage j = E.atStep (I.path.length+d) := by
    simp only [Segment.stage,Segment.boundary,Endpoint.instructions,List.length_map,d]
  have priorList : C.changes.take j = B.changes.take j := by
    have eq := congrArg (List.take j) listEq
    rwa [List.take_take,Nat.min_eq_left hj] at eq
  have lenD : D.path.length = H.endpoint.path.length + (E.instructions.drop I.path.length).length := by
    simpa only [Endpoint.instructions,List.length_map,List.length_append] using congrArg List.length list
  have newEq : C.stage j = D.atStep (H.endpoint.path.length+d) := by
    unfold Segment.stage Segment.boundary
    rw [priorList]
    simp only [Endpoint.instructions,List.length_map,d]
    exact later.atStep_le (by rw [lenD]; omega)
  have transfer {U V : Endpoint source} (old : U = B.stage j) (new : V = C.stage j)
      {y : ℕ → Space (U.n+U.k)} {u : ℕ → ℕ} (receipt : U.ComparedFieldsAt V y u)
      (regime : RegimeAt U.field.core y) :
      ∃ (y' : ℕ → Space ((B.stage j).n+(B.stage j).k)) (u' : ℕ → ℕ),
        (B.stage j).ComparedFieldsAt (C.stage j) y' u' ∧ RegimeAt (B.stage j).field.core y' := by
    subst U V
    exact ⟨y,u,receipt,regime⟩
  exact transfer oldEq.symm newEq.symm receipt regime

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected corresponding instruction receipts include the old
and new stages before each retained grouped change. A later selection
and cut leave these actual earlier stages unchanged. -/
theorem completed_compared_change_stages_tracking {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ}
    (ref : I.ComparedFieldsAt I' x t) (changes : HEq (C.changes.take B.changes.length) B.changes)
    (later : D.Earlier E') (list : D.instructions = I'.instructions ++ E.instructions.drop I.path.length)
    (stages : ∀ j ≤ (E.instructions.drop I.path.length).length,
      let U := E.atStep (I.path.length+j)
      ∃ (y : ℕ → Space (U.n+U.k)) (u : ℕ → ℕ),
        U.ComparedFieldsAt (D.atStep (I'.path.length+j)) y u ∧ RegimeAt U.field.core y ∧ StrictMono u ∧ Tracks U.anchors.point U.b y u ∧
        ∃ a : ℕ → ℕ, StrictMono a ∧ y = U.inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ a) :
    ∀ j ≤ B.changes.length, ∃ (y : ℕ → Space ((B.stage j).n+(B.stage j).k)) (u : ℕ → ℕ),
      (B.stage j).ComparedFieldsAt (C.stage j) y u ∧ RegimeAt (B.stage j).field.core y ∧
      StrictMono u ∧ Tracks (B.stage j).anchors.point (B.stage j).b y u ∧
      ∃ a : ℕ → ℕ, StrictMono a ∧ y = (B.stage j).inputAt E (B.stage_earlier j) ∘ E.anchors.point ∘ a := by
  obtain ⟨Tag,Z,W,H,rfl,_,_,_,_⟩ := ref
  have listEq := eq_of_heq changes
  intro j hj
  let d := ((B.changes.take j).flatMap Change.instructions).length
  have bound : d ≤ (E.instructions.drop I.path.length).length := by
    have be := B.boundary_le j
    have le : I.path.length ≤ E.path.length := by
      have eq := congrArg List.length B.expands
      simp only [Endpoint.instructions,List.length_map,List.length_append] at eq
      omega
    have be' : I.path.length+d ≤ E.path.length := by
      simpa only [Segment.boundary,Endpoint.instructions,List.length_map,d] using be
    rw [List.length_drop,Endpoint.instructions,List.length_map]
    omega
  obtain ⟨y,u,receipt,regime,strict,track,a,ha,physical⟩ := stages d bound
  have oldEq : B.stage j = E.atStep (I.path.length+d) := by
    simp only [Segment.stage,Segment.boundary,Endpoint.instructions,List.length_map,d]
  have priorList : C.changes.take j = B.changes.take j := by
    have eq := congrArg (List.take j) listEq
    rwa [List.take_take,Nat.min_eq_left hj] at eq
  have lenD : D.path.length = H.endpoint.path.length + (E.instructions.drop I.path.length).length := by
    simpa only [Endpoint.instructions,List.length_map,List.length_append] using congrArg List.length list
  have newEq : C.stage j = D.atStep (H.endpoint.path.length+d) := by
    unfold Segment.stage Segment.boundary
    rw [priorList]
    simp only [Endpoint.instructions,List.length_map,d]
    exact later.atStep_le (by rw [lenD]; omega)
  have transfer {U V : Endpoint source} (old : U = B.stage j) (new : V = C.stage j)
      {y : ℕ → Space (U.n+U.k)} {u : ℕ → ℕ} (receipt : U.ComparedFieldsAt V y u)
      (regime : RegimeAt U.field.core y) (strict : StrictMono u) (track : Tracks U.anchors.point U.b y u)
      (g : U.Earlier E) (a : ℕ → ℕ) (ha : StrictMono a)
      (physical : y = U.inputAt E g ∘ E.anchors.point ∘ a) :
      ∃ (y' : ℕ → Space ((B.stage j).n+(B.stage j).k)) (u' : ℕ → ℕ),
        (B.stage j).ComparedFieldsAt (C.stage j) y' u' ∧ RegimeAt (B.stage j).field.core y' ∧
        StrictMono u' ∧ Tracks (B.stage j).anchors.point (B.stage j).b y' u' ∧
        ∃ a : ℕ → ℕ, StrictMono a ∧ y' = (B.stage j).inputAt E (B.stage_earlier j) ∘ E.anchors.point ∘ a := by
    subst U V
    exact ⟨y,u,receipt,regime,strict,track,a,ha,physical⟩
  exact transfer oldEq.symm newEq.symm receipt regime strict track (E.atStep_earlier _) a ha physical

#print axioms completed_compared_change_stages_tracking
#print axioms completed_compared_change_stages

end Hilbert16.CleanRoom.Segment
