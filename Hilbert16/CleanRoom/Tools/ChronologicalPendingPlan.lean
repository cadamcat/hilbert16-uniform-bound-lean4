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
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ChronologicalThicknessShape
import Hilbert16.CleanRoom.Tools.PendingLiftedShapes
import Hilbert16.CleanRoom.Tools.PendingPlanLift
import Hilbert16.CleanRoom.WidthScale
/-! # The prescribed pending list of the actual lifted chart

The new thickness and its rotation precede the previous complete
structural list. The one additional retained parameter makes each
old pending rotation occur after one more fixed input. All previous
active operations and width powers retain their given prescriptions.
Source: `05-elimination.tex:653–673,870–909,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I J D E U : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {p : Retention U I} {w : StageWidth I}
  {plan : List (PendingStep U.m U.k)}

set_option backward.isDefEq.respectTransparency false in
/-- The selected thickness's full structural list is exactly the
prescribed new thickness, the new rotation, and the inherited
lower prescriptions with their additional outer parameter. -/
theorem Chronological.permits_initial_thickness (chron : R.Chronological V)
    {d q : ℕ} {c : Space q} {floor : ThicknessFloor d q I.m I.k}
    (mode : R.mode = .thickness c 0 floor) (exponent : floor.width.exponent=w.exponent)
    (hm : J.m=I.m) (hk : J.k=I.k)
    (lower : List.Forall₂ (PendingStep.permits p w) plan
      (C.shape.map (cast (congrArg₂ Shape hm hk)))) :
    List.Forall₂ (PendingStep.permits p w) (.thickness :: .reorder 0 :: plan.map PendingStep.underThickness) V.shape := by
  obtain ⟨A,tail,rotation,shape,paired⟩ := chron.thickness_shape mode
  have castPair {m k m' k' : ℕ} (hm : m=m') (hk : k=k')
      {a : Shape m k} {b : Shape m' k'} (h : a.thicknessLifted b) :
      (cast (congrArg₂ Shape hm hk) a).thicknessLifted b := by
    subst m' k'
    exact h
  have next : List.Forall₂ Shape.thicknessLifted (C.shape.map (cast (congrArg₂ Shape hm hk))) tail := by
    have H {old : List (Shape J.m J.k)} {new : List (Shape I.m I.k)}
        (h : List.Forall₂ Shape.thicknessLifted old new) :
        List.Forall₂ Shape.thicknessLifted (old.map (cast (congrArg₂ Shape hm hk))) new := by
      induction h with
      | nil => exact List.Forall₂.nil
      | cons h hs ih => exact List.Forall₂.cons (castPair hm hk h) ih
    exact H paired
  rw [shape]
  exact List.Forall₂.cons exponent (List.Forall₂.cons rotation (PendingStep.permits_list_under_thickness lower next))

#print axioms Chronological.permits_initial_thickness

end Hilbert16.CleanRoom.LiftRequest
