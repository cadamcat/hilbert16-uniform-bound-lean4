import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedReferenceSegment
/-! # The boundaries of the completed replayed change list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X X' I I' E E' : Endpoint source}
  {B : Segment X I E} {C : Segment X' I' E'}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual instruction-prefix receipts of the completed replay
include the receipt at each grouped change boundary. -/
theorem completed_change_stages {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ} (ref : I.FieldsAt I' x t)
    (changes : HEq C.changes B.changes)
    (stages : ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).FieldsAt (E'.atStep (I'.path.length+j))
          ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
          ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ s) ∧
          ∃ (old : I.Earlier (E.atStep (I.path.length+j))) (new : I'.Earlier (E'.atStep (I'.path.length+j))),
            HEq (I'.inputAt _ new) (I.inputAt _ old)) :
    ∀ j ≤ B.changes.length, ∃ (y : ℕ → Space ((B.stage j).n+(B.stage j).k)) (u : ℕ → ℕ),
      (B.stage j).FieldsAt (C.stage j) y u ∧
      ∃ (h : I.Earlier (B.stage j)) (g : I'.Earlier (C.stage j)),
        HEq (I'.inputAt _ g) (I.inputAt _ h) := by
  obtain ⟨W,H,rfl,_,_,_⟩ := ref
  have list := eq_of_heq changes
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
  obtain ⟨s,hs,cur,h,g,maps⟩ := stages d bound
  have oldEq : B.stage j = E.atStep (I.path.length+d) := by
    simp only [Segment.stage,Segment.boundary,Endpoint.instructions,List.length_map,d]
  have newEq : C.stage j = E'.atStep (H.endpoint.path.length+d) := by
    unfold Segment.stage Segment.boundary
    rw [list]
    simp only [Endpoint.instructions,List.length_map,d]
  have transfer {U V : Endpoint source} (old : U = B.stage j) (new : V = C.stage j)
      {y : ℕ → Space (U.n+U.k)} {u : ℕ → ℕ} (receipt : U.FieldsAt V y u)
      (h : I.Earlier U) (g : H.endpoint.Earlier V)
      (map : HEq (H.endpoint.inputAt V g) (I.inputAt U h)) :
      ∃ (y' : ℕ → Space ((B.stage j).n+(B.stage j).k)) (u' : ℕ → ℕ),
        (B.stage j).FieldsAt (C.stage j) y' u' ∧
        ∃ (h' : I.Earlier (B.stage j)) (g' : H.endpoint.Earlier (C.stage j)),
          HEq (H.endpoint.inputAt _ g') (I.inputAt _ h') := by
    subst U
    subst V
    exact ⟨y,u,receipt,h,g,map⟩
  exact transfer oldEq.symm newEq.symm cur h g maps

#print axioms completed_change_stages

end Hilbert16.CleanRoom.Segment
