import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ChronologicalThicknessShape
import Hilbert16.CleanRoom.Tools.CompositeKeepsActive
import Hilbert16.CleanRoom.Tools.FullPendingList
import Hilbert16.CleanRoom.Tools.PendingLiftedShapes
import Hilbert16.CleanRoom.Tools.PendingPlanLift
/-! # The prescribed thickness on the composed flag types

The complete lower list is lifted with its new initial thickness
and rotation. The flag at the end of the completed regular prefix
is the flag at its start, so the pending permissions retain their
original coordinate types. Source: `05-elimination.tex:653–673,
870–909,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Change

theorem shape_map_cast {m k m' k' : ℕ} (hm : m=m') (hk : k=k') (cs : List (Change m k)) :
    (cs.map (Change.cast hm hk)).filterMap Change.shape =
      (cs.filterMap Change.shape).map (_root_.cast (congrArg₂ Shape hm hk)) := by
  subst m' k'
  rw [show Change.cast (rfl : m=m) (rfl : k=k)=id from funext fun _ => rfl, List.map_id,
    show _root_.cast (rfl : Shape m k=Shape m k)=id from funext fun _ => rfl,List.map_id]

end Change

namespace LiftRequest

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I J K U D E : Endpoint source} {C : Segment Y U D} {L : Layout C e r}
  {R : LiftRequest X K L} {S : Segment X K E} {p : Retention I J} {w : StageWidth J}
  {plan : List (PendingStep I.m I.k)}

private theorem castThickness {m k m' k' l : ℕ} (hm : m=m') (hk : k=k')
    (b : Space l) (u : Space 1) (γ : Space m) (a : ℕ) :
    cast (congrArg₂ Shape hm hk) (.thickness b u γ a : Shape m k) =
      .thickness b u (cast (congrArg Space hm) γ) a := by
  subst m' k'; rfl

private theorem castAffine {m k m' k' l : ℕ} (hm : m=m') (hk : k=k')
    (b c : Space l) (A : Space l ≃L[ℝ] Space l) :
    cast (congrArg₂ Shape hm hk) (.affine b c A : Shape m k) = .affine b c A := by
  subst m' k'; rfl

private theorem castLifted {m k m' k' M K : ℕ} (hm : m=M) (hk : k=K) (hm' : m'=M) (hk' : k'=K)
    {old : Shape m k} {new : Shape m' k'} (h : old.thicknessLifted new) :
    (cast (congrArg₂ Shape hm hk) old).thicknessLifted (cast (congrArg₂ Shape hm' hk') new) := by
  subst m k m' k'; exact h

/-- The selected thickness pays the whole pending list at the
original flag, including the actual structural changes of its lower
member. -/
theorem Chronological.permits_outer_thickness (chron : R.Chronological S)
    {d l : ℕ} {c : Space l} {floor : ThicknessFloor d l K.m K.k}
    (mode : R.mode=.thickness c 0 floor) (exponent : HEq floor.width.exponent w.exponent)
    (um : U.m=J.m) (uk : U.k=J.k) (km : K.m=J.m) (kk : K.k=J.k)
    (lower : List.Forall₂ (PendingStep.permits p w) plan (C.shape.map (cast (congrArg₂ Shape um uk)))) :
    List.Forall₂ (PendingStep.permits p w) (.thickness :: .reorder 0 :: plan.map PendingStep.underThickness)
      ((S.changes.map (Change.cast km kk)).filterMap Change.shape) := by
  obtain ⟨A,tail,rotation,shape,paired⟩ := chron.thickness_shape mode
  have H {old : List (Shape U.m U.k)} {new : List (Shape K.m K.k)}
      (pair : List.Forall₂ Shape.thicknessLifted old new) :
      List.Forall₂ Shape.thicknessLifted (old.map (cast (congrArg₂ Shape um uk)))
        (new.map (cast (congrArg₂ Shape km kk))) := by
    induction pair with
    | nil => exact .nil
    | cons h ht ih => exact .cons (castLifted um uk km kk h) ih
  have lifted := H paired
  have exp : cast (congrArg Space km) floor.width.exponent=w.exponent :=
    eq_of_heq ((cast_heq _ _).trans exponent)
  rw [Change.shape_map_cast km kk,← show S.shape=S.changes.filterMap Change.shape from rfl,shape,List.map_cons,List.map_cons,
    castThickness km kk,castAffine km kk]
  exact .cons exp (.cons rotation (PendingStep.permits_list_under_thickness lower lifted))

#print axioms Change.shape_map_cast
#print axioms Chronological.permits_outer_thickness

end LiftRequest
end Hilbert16.CleanRoom
