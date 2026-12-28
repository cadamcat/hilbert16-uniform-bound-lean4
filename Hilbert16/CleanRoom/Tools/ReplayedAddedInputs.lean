import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionValid
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
/-! # The prefix replayed in front of a response

A response which starts on a retest of the end of a prefix is preceded by the
prefix replayed on the matching earlier chart of that retest. The inputs which
the retest added are kept by every replayed change: the added ordinary inputs
stand in the passive block in front, and no replayed promotion consumes an
added free input. So every promotion of the response consumes an input which
the composed calculation added, and the composed calculation is admissible.
Source: `05-elimination.tex:100–118,233–269,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The replayed changes keep each input of the added passive block. -/
theorem LiftedRetestedChange.preserves_added_ordinary {e M K M' K' : ℕ}
    {cs : List (Change M K)} {ds : List (Change M' K')}
    (pairs : List.Forall₂ (LiftedRetestedChange source e) cs ds) {x : ℕ} (hx : x < e) :
    Change.preserves ds (.ordinary x) (.ordinary x) := by
  induction pairs with
  | nil => rfl
  | @cons c d cs ds head tail ih =>
    have right : (d :: ds).filterMap Change.shape = d.shape.toList ++ ds.filterMap Change.shape := by
      cases h : d.shape <;> simp [h]
    rw [Change.preserves,right,follows_append]
    refine ⟨.ordinary x,?_,ih⟩
    cases h : d.shape with
    | none => rfl
    | some sh => exact ⟨.ordinary x,head.2.2.2.2.2 x hx sh h,rfl⟩

/-- The replayed changes have as many structural changes as the old ones. -/
theorem LiftedRetestedChange.shape_length {e M K M' K' : ℕ}
    {cs : List (Change M K)} {ds : List (Change M' K')}
    (pairs : List.Forall₂ (LiftedRetestedChange source e) cs ds) :
    (cs.filterMap Change.shape).length = (ds.filterMap Change.shape).length := by
  induction pairs with
  | nil => rfl
  | @cons c d cs ds head tail ih =>
    have iso := head.2.1
    cases hc : c.shape <;> cases hd : d.shape <;> rw [hc,hd] at iso <;>
      simp only [List.filterMap_cons,hc,hd,List.length_cons,ih] <;> simp at iso

namespace Retention

variable {X I E J K : Endpoint source}

private theorem range_heq_cast {a a' c c' : ℕ} (ha : a = a') (hc : c = c')
    {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (h : HEq f g) (y : Fin c) :
    y ∈ range f ↔ Fin.cast hc y ∈ range g := by
  subst ha hc
  rw [eq_of_heq h]
  simp

/-- An index outside the retained positions of the second comparison is outside
those of the composite. -/
theorem not_mem_range_compose_position {p : Retention X I} {q : Retention I J}
    {l : Fin (J.n+J.k)} (h : l ∉ range q.position) : l ∉ range (p.compose q).position := by
  rintro ⟨y,hy⟩
  rw [compose_position] at hy
  exact h ⟨_,hy⟩

end Retention

open Retention in
/-- The inputs which the start of a response added are kept by the prefix
replayed on the matching earlier chart, and they are not retained inputs of the
replayed prefix. Source: `05-elimination.tex:100–118,233–269,793–816`. -/
theorem replayed_added_inputs {X I E J K : Endpoint source}
    (B : Segment X I E) (C : Segment X J K) (p : Retention E K) (q : Retention I J)
    (pass : p.Passive) (insertion : p.sameInsertion q) (start : C.retention = B.retention.compose q)
    (pairs : List.Forall₂ (LiftedReplay source (K.n-E.n) q.free) B.changes C.changes) :
    ∀ j ∉ range p.position, ∃ l ∉ range C.retention.position,
      Change.preserves C.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j) := by
  have kI : I.k = E.k := B.sameFree
  have kJ : J.k = K.k := C.sameFree
  have qpass := insertion.2.2.1
  have size := insertion.2.2.2
  have leJ : I.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  have leK : E.n ≤ K.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  intro j fresh
  rw [start]
  induction j using Fin.addCases with
  | left o =>
    have small : o.val < K.n - E.n := by
      by_contra! big
      apply fresh
      refine ⟨Fin.castAdd E.k ⟨o.val - (K.n - E.n),by omega⟩,?_⟩
      simp only [Retention.position,Fin.addCases_left]
      congr 1
      apply Fin.ext
      rw [pass.1]
      simp only
      omega
    let l : Fin (J.n+J.k) := Fin.castAdd J.k ⟨o.val,by omega⟩
    refine ⟨l,not_mem_range_compose_position ?_,?_⟩
    · rintro ⟨y,hy⟩
      induction y using Fin.addCases with
      | left i =>
        simp only [l,Retention.position,Fin.addCases_left] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_castAdd] at val
        rw [qpass.1] at val
        omega
      | right g =>
        simp only [l,Retention.position,Fin.addCases_right] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_natAdd,Fin.val_castAdd] at val
        omega
    · simp only [l,InputPlace.ofIndex_left]
      exact LiftedRetestedChange.preserves_added_ordinary (pairs.imp fun _ _ h => h.1) small
  | right f =>
    have notFree : f ∉ range p.free := by
      rintro ⟨g,rfl⟩
      exact fresh ⟨Fin.natAdd E.n g,by simp [Retention.position]⟩
    let f' : Fin J.k := Fin.cast kJ.symm f
    have notQ : f' ∉ range q.free := by
      rw [range_heq_cast kI kJ insertion.2.1 f']
      simpa [f'] using notFree
    refine ⟨Fin.natAdd J.n f',not_mem_range_compose_position ?_,?_⟩
    · rintro ⟨y,hy⟩
      induction y using Fin.addCases with
      | left i =>
        simp only [Retention.position,Fin.addCases_left] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_natAdd,Fin.val_castAdd] at val
        omega
      | right g =>
        simp only [Retention.position,Fin.addCases_right] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_natAdd] at val
        exact notQ ⟨g,Fin.ext (by omega)⟩
    · have kept := LiftedResidual.preserves_added_free (pairs.imp fun _ _ h => h.2.1) f' notQ
      simpa [InputPlace.ofIndex,f'] using kept

/-- The prefix replayed on the matching earlier chart of the start of a response,
followed by the response, is an admissible calculation.
Source: `05-elimination.tex:51–55,100–118,233–269,793–816`. -/
theorem replayed_extend_valid {X I E J K E' : Endpoint source}
    (B : Segment X I E) (C : Segment X J K) (S : Segment E K E') (q : Retention I J)
    (pass : S.retention.Passive) (insertion : S.retention.sameInsertion q)
    (start : C.retention = B.retention.compose q)
    (pairs : List.Forall₂ (LiftedReplay source (K.n-E.n) q.free) B.changes C.changes)
    (active : 0 < B.shape.length)
    (first : ∀ j c, C.changes[j]? = some c → C.validChange j c)
    (second : ∀ j c, S.changes[j]? = some c → S.validChange j c) :
    ∀ j c, (C.extend S.suffix).changes[j]? = some c → (C.extend S.suffix).validChange j c := by
  have shapes := LiftedRetestedChange.shape_length (pairs.imp fun _ _ h => h.1)
  apply Segment.extend_valid_retested C S _ first second
    (replayed_added_inputs B C S.retention q pass insertion start pairs)
  unfold Segment.shape at active ⊢
  omega

#print axioms LiftedRetestedChange.preserves_added_ordinary
#print axioms LiftedRetestedChange.shape_length
#print axioms Retention.not_mem_range_compose_position
#print axioms replayed_added_inputs
#print axioms replayed_extend_valid

end Hilbert16.CleanRoom
