import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComparedHistorySolve
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.CompletedComparedStages
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The common comparison and tracking on a literal field replay -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

variable {U V : Endpoint source}

/-- A literal field replay in particular has the real comparison
on every admitted regime and its prescribed actual reference. -/
theorem FieldsAt.compared {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}
    (h : U.FieldsAt V x t) : U.ComparedFieldsAt V x t := by
  obtain ⟨W,H,rfl,free,read,clock⟩ := h
  exact ⟨U.Tag,U.slots,W,H,rfl,free,read,clock,fun _ => Eventually.of_forall fun _ _ => ⟨fun _ => rfl,rfl⟩⟩

theorem FieldsAt.regime {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}
    (h : U.FieldsAt V x t) : RegimeAt U.field.core x := by
  obtain ⟨W,H,rfl,_,read,_⟩ := h
  exact ⟨W,read⟩

theorem SelectedFields.compared {t : ℕ → ℕ} (h : U.SelectedFields V t) :
    U.ComparedFieldsAt V (U.anchors.point ∘ t) t := by
  have copy : U.FieldsAt V (U.anchors.point ∘ t) t := h
  exact copy.compared

/-- Literal corresponding fields have identical real rooms. -/
theorem FieldsAt.common_room {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}
    (h : U.FieldsAt V x t) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ a in atTop, ∀ x ∈ V.field.core.realDomain,
      dist x (V.anchors.point a) < ρ → cast h.compared.space_eq x ∈ U.field.core.realDomain := by
  have copy := h
  obtain ⟨W,H,rfl,_,_,_⟩ := copy
  refine ⟨1,one_pos,Eventually.of_forall fun _ x hx _ => ?_⟩
  change cast (rfl : Space (U.n+U.k) = Space (U.n+U.k)) x ∈ U.field.core.realDomain
  exact hx

end Endpoint

namespace Segment

variable {X X' I I' E E' : Endpoint source} {B : Segment X I E} {C : Segment X' I' E'}

/-- The literal replay has the same fully tracked grouped change
receipts as the corresponding-field replay. Its old regime follows
from the actual fixed fields and its strict clock from the actual
chronological prefix. -/
theorem completed_same_change_stages_tracking {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ}
    (ref : I.FieldsAt I' x t) (changes : HEq C.changes B.changes)
    (stages : ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).FieldsAt (E'.atStep (I'.path.length+j))
          ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
          ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ s) ∧
          ∃ (old : I.Earlier (E.atStep (I.path.length+j))) (new : I'.Earlier (E'.atStep (I'.path.length+j))),
            HEq (I'.inputAt _ new) (I.inputAt _ old)) :
    ∀ j ≤ B.changes.length, ∃ (y : ℕ → Space ((B.stage j).n+(B.stage j).k)) (u : ℕ → ℕ),
      (B.stage j).ComparedFieldsAt (C.stage j) y u ∧ RegimeAt (B.stage j).field.core y ∧
      StrictMono u ∧ Tracks (B.stage j).anchors.point (B.stage j).b y u ∧
      ∃ a : ℕ → ℕ, StrictMono a ∧ y = (B.stage j).inputAt E (B.stage_earlier j) ∘ E.anchors.point ∘ a := by
  have list : E'.instructions = I'.instructions ++ E.instructions.drop I.path.length := by
    obtain ⟨W,H,rfl,_,_,_⟩ := ref
    rw [← C.expands,eq_of_heq changes,← B.expands,show I.path.length = I.instructions.length from (List.length_map _).symm,List.drop_left]
    rfl
  have priorList : HEq (C.changes.take B.changes.length) B.changes := by
    obtain ⟨W,H,rfl,_,_,_⟩ := ref
    rw [eq_of_heq changes]
    exact heq_of_eq (show B.changes.take B.changes.length = B.changes by simp)
  apply completed_compared_change_stages_tracking (B := B) (C := C) ref.compared priorList
    (Or.inl rfl : E'.Earlier E') list
  intro j hj
  obtain ⟨s,hs,copy,_,_,_⟩ := stages j hj
  let U := E.atStep (I.path.length+j)
  let earlier : U.Earlier E := E.atStep_earlier _
  have track := earlier.tracks_anchors
  have strict := (Endpoint.indexAt_strictMono earlier).comp hs
  have near : Tracks U.anchors.point U.b
      (U.inputAt E earlier ∘ E.anchors.point ∘ s) (U.indexAt E earlier ∘ s) :=
    ⟨track.1.comp hs.tendsto_atTop,track.2.1.comp hs.tendsto_atTop,
      fun ε he => hs.tendsto_atTop.eventually (track.2.2 ε he)⟩
  exact ⟨_,_,copy.compared,copy.regime,strict,near,s,hs,rfl⟩

#print axioms Endpoint.FieldsAt.compared
#print axioms Endpoint.FieldsAt.common_room
#print axioms completed_same_change_stages_tracking

end Segment
end Hilbert16.CleanRoom
