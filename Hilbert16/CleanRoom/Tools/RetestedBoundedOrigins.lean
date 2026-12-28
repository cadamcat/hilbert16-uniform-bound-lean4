import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionValid
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedFreeOrigins
/-! # The retained ordinary origin of a matched promotion

The ordinary part of a free insertion has the same positions.
Follow the matched affine rows and the surviving positions of each
coordinate change up to the exact promotion boundary.
Source: `05-elimination.tex:84–98,103–118,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem Shape.keeps_source_of_ordinary {M K : ℕ} (a : Shape M K) {u : InputPlace} {i : ℕ}
    (h : a.keeps u (.ordinary i)) : ∃ j, u = .ordinary j := by
  cases a <;> simp only [Shape.keeps] at h
  case affine =>
    rcases h with ⟨j,_,eq⟩ | ⟨_,_,eq,_,_,_⟩
    · cases eq
    · exact ⟨_,eq⟩
  case promotion => exact ⟨i,h.2.2⟩
  all_goals exact ⟨i,h.2⟩

private theorem follows_source_of_ordinary {M K : ℕ} (cs : List (Shape M K))
    {u : InputPlace} {i : ℕ} (h : Follows Shape.keeps cs u (.ordinary i)) :
    ∃ j, u = .ordinary j := by
  induction cs generalizing u with
  | nil => exact ⟨i,h⟩
  | cons c cs ih =>
    obtain ⟨v,a,b⟩ := h
    obtain ⟨j,rfl⟩ := ih b
    exact c.keeps_source_of_ordinary a

/-- The embedding in an affine retest carries each retained row,
including its two reference coordinates. -/
theorem InputPlace.affine_ordinary_of_retained {l L i j : ℕ} {a b : Space l} {a' b' : Space L}
    {f : Space l ≃L[ℝ] Space l} {g : Space L ≃L[ℝ] Space L} {e : Fin l ↪ Fin L}
    (same : ∀ t, (e t).val = t.val) (rows : RetainedAffine e a b f a' b' g)
    (old : InputPlace.affine a b f (.ordinary i) (.ordinary j)) :
    InputPlace.affine a' b' g (.ordinary i) (.ordinary j) := by
  rcases old with ⟨_,contradiction,_⟩ | ⟨u,v,hi,hj,base,row⟩
  · cases contradiction
  have image := InputPlace.affine_row a' b' g (u := e u) (v := e v)
    ((rows.1 u).1.trans (base.trans (rows.1 v).2.symm)) (fun x => by
      rw [rows.2.1]
      exact DFunLike.congr_fun row (x ∘ e))
  simpa only [same,← hi,← hj] using image

/-- If each matched change keeps the same ordinary rows, then so
does the full prefix, at the exact position of the promotion. -/
theorem Change.preserves_retested_ordinary {M K M' K' : ℕ} {cs : List (Change M K)}
    {ds : List (Change M' K')}
    (pairs : List.Forall₂ (fun c d => ∀ i j,
      Follows Shape.keeps c.shape.toList (.ordinary i) (.ordinary j) →
        Follows Shape.keeps d.shape.toList (.ordinary i) (.ordinary j)) cs ds)
    {i j : ℕ} (old : Change.preserves cs (.ordinary i) (.ordinary j)) :
    Change.preserves ds (.ordinary i) (.ordinary j) := by
  induction pairs generalizing i with
  | nil => exact old
  | @cons c d cs ds head tail ih =>
    have left : (c :: cs).filterMap Change.shape = c.shape.toList ++ cs.filterMap Change.shape := by
      cases h : c.shape <;> simp [h]
    have right : (d :: ds).filterMap Change.shape = d.shape.toList ++ ds.filterMap Change.shape := by
      cases h : d.shape <;> simp [h]
    rw [Change.preserves,left,follows_append] at old
    obtain ⟨w,step,rest⟩ := old
    obtain ⟨u,rfl⟩ := follows_source_of_ordinary _ rest
    rw [Change.preserves,right,follows_append]
    exact ⟨_,head _ _ step,ih rest⟩

namespace Segment

variable {X I E J K : Endpoint source}

/-- A bounded residual keeps the same ordinary origin through a
retained free insertion and the paired prefix. -/
theorem retested_bounded_origin (B : Segment X I E) (C : Segment X J K) (q : Retention I J)
    (start : C.retention = B.retention.compose q) (positions : ∀ i, (q.ordinary i).val = i.val)
    (pairs : List.Forall₂ (fun c d => ∀ i j,
      Follows Shape.keeps c.shape.toList (.ordinary i) (.ordinary j) →
        Follows Shape.keeps d.shape.toList (.ordinary i) (.ordinary j)) B.changes C.changes)
    (t i : ℕ) (origin : ∃ j ∉ range B.retention.position,
      Change.preserves (B.changes.take t) (InputPlace.ofIndex j) (.ordinary i)) :
    ∃ j ∉ range C.retention.position,
      Change.preserves (C.changes.take t) (InputPlace.ofIndex j) (.ordinary i) := by
  have carry (j : Fin I.n) (fresh : Fin.castAdd I.k j ∉ range B.retention.position)
      (trace : Change.preserves (B.changes.take t) (.ordinary j.val) (.ordinary i)) :
      ∃ j ∉ range C.retention.position,
        Change.preserves (C.changes.take t) (InputPlace.ofIndex j) (.ordinary i) := by
    refine ⟨Fin.castAdd J.k (q.ordinary j),?_,?_⟩
    · have place : q.position (Fin.castAdd I.k j) = Fin.castAdd J.k (q.ordinary j) := by
        simp [Retention.position]
      rw [← place,start,Retention.compose_position]
      rintro ⟨a,ha⟩
      exact fresh ⟨a,q.position_injective ha⟩
    · rw [InputPlace.ofIndex_left,positions]
      exact Change.preserves_retested_ordinary (List.forall₂_take t pairs) trace
  obtain ⟨j,fresh,trace⟩ := origin
  induction j using Fin.addCases with
  | left j =>
    rw [InputPlace.ofIndex_left] at trace
    exact carry j fresh trace
  | right j =>
    rw [InputPlace.ofIndex_right] at trace
    obtain ⟨_,contradiction⟩ := follows_source_of_ordinary _ trace
    cases contradiction

#print axioms InputPlace.affine_ordinary_of_retained
#print axioms Segment.retested_bounded_origin

end Segment
end Hilbert16.CleanRoom
