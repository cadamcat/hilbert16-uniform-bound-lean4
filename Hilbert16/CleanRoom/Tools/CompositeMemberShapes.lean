import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.KeepsActivePrepend
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.FlagSequences.ExponentTransport
/-! # The shapes of a member read after a replayed prefix

The structural list of the composed block is the list of the continuation
followed by the list of the smaller block. A member made of a prefix whose
shapes extend the continuation's, followed by a member of the smaller family
whose first shapes extend the smaller block's, extends the composed list on
the same number of leading changes. The comparison of the smaller family is
read through the equal flag types with the same node and free embeddings.
Source: `05-elimination.tex:636–673,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The extension of shapes is read through equal flag types with the same
node and free embeddings. -/
theorem Shape.extended.cast_with_insertion {I J I' J' : Endpoint source} {p : Retention I J}
    {p' : Retention I' J'} (im : I.m = I'.m) (ik : I.k = I'.k) (jm : J.m = J'.m) (jk : J.k = J'.k)
    (node : HEq p.node p'.node) (free : HEq p.free p'.free) {a : Shape I.m I.k} {b : Shape J.m J.k}
    (h : Shape.extended p.node p.free a b) :
    Shape.extended p'.node p'.free (cast (congrArg₂ Shape im ik) a) (cast (congrArg₂ Shape jm jk) b) := by
  rcases I with ⟨TagI,MI,KI,NI,dI,FI,bI,YI,BI,HI⟩
  rcases J with ⟨TagJ,MJ,KJ,NJ,dJ,FJ,bJ,YJ,BJ,HJ⟩
  rcases I' with ⟨TagI',MI',KI',NI',dI',FI',bI',YI',BI',HI'⟩
  rcases J' with ⟨TagJ',MJ',KJ',NJ',dJ',FJ',bJ',YJ',BJ',HJ'⟩
  change MI=MI' at im
  change KI=KI' at ik
  change MJ=MJ' at jm
  change KJ=KJ' at jk
  subst MI' KI' MJ' KJ'
  have nodeEq := eq_of_heq node
  have freeEq := eq_of_heq free
  change Shape.extended p'.node p'.free a b
  cases a <;> cases b <;> simp only [Shape.extended] at h ⊢ <;>
    first | exact h | simpa only [← nodeEq, ← freeEq] using h

/-- A list comparison of shapes is read through equal flag types. -/
theorem Shape.extended_list_cast {I J I' J' : Endpoint source} {p : Retention I J}
    {p' : Retention I' J'} (im : I.m = I'.m) (ik : I.k = I'.k) (jm : J.m = J'.m) (jk : J.k = J'.k)
    (node : HEq p.node p'.node) (free : HEq p.free p'.free) {as : List (Shape I.m I.k)}
    {bs : List (Shape J.m J.k)} (h : List.Forall₂ (Shape.extended p.node p.free) as bs) :
    List.Forall₂ (Shape.extended p'.node p'.free)
      (as.map (cast (congrArg₂ Shape im ik))) (bs.map (cast (congrArg₂ Shape jm jk))) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons (h.cast_with_insertion im ik jm jk node free) ih

/-- A member made of a prefix extending the continuation's shapes and a member
of the smaller family extending the smaller block's first shapes extends the
composed block on the same number of leading changes. -/
theorem Segment.shapes_prepend {X D₀ J I' V J₁ K E : Endpoint source} (R : Segment X J I') (B : Segment D₀ I' V)
    (Pre : Segment X J₁ K) (C' : Segment D₀ K E) {p : Retention J J₁} {out : Retention I' K}
    (pre : List.Forall₂ (Shape.extended p.node p.free) R.shape Pre.shape)
    (same : out.sameInsertion p)
    (hD : List.Forall₂ (Shape.extended out.node out.free) B.shape
      ((C'.changes.take B.changes.length).filterMap Change.shape)) :
    List.Forall₂ (Shape.extended p.node p.free) (R.extend B.suffix).shape
      (((Pre.extend C'.suffix).changes.take (Pre.changes.length + B.changes.length)).filterMap Change.shape) := by
  have left : (R.extend B.suffix).shape =
      R.shape ++ B.shape.map (cast (congrArg₂ Shape R.sameFlag.symm R.sameFree.symm)) := by
    unfold Segment.shape
    rw [Segment.extend_changes, List.filterMap_append, Change.filterMap_shape_cast]
    rfl
  have right : ((Pre.extend C'.suffix).changes.take (Pre.changes.length + B.changes.length)).filterMap
      Change.shape = Pre.shape ++ ((C'.changes.take B.changes.length).filterMap Change.shape).map
        (cast (congrArg₂ Shape Pre.sameFlag.symm Pre.sameFree.symm)) := by
    rw [Segment.extend_changes, List.take_length_add_append, ← List.map_take, List.filterMap_append,
      Change.filterMap_shape_cast]
    rfl
  rw [left, right]
  exact List.rel_append pre (Shape.extended_list_cast R.sameFlag.symm R.sameFree.symm Pre.sameFlag.symm
    Pre.sameFree.symm same.1.symm same.2.1.symm hD)

#print axioms Shape.extended.cast_with_insertion
#print axioms Shape.extended_list_cast
#print axioms Segment.shapes_prepend

end Hilbert16.CleanRoom
