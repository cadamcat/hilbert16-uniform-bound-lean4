import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ChronologicalThicknessShape
import Hilbert16.CleanRoom.Tools.PendingLiftedShapes
import Hilbert16.FlagSequences.ExponentTransport
/-! # The prescribed structural list after a new thickness

The actual paired structural histories retain every active operation.
Each previous pending thickness has the same width exponent and
an earlier rotation takes place beyond the additional outer input.
Source: `05-elimination.tex:653–673,870–909,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J I' J' : Endpoint source} {p : Retention I J} {p' : Retention I' J'}
  {w : StageWidth J} {w' : StageWidth J'}

/-- The permission test uses only the chosen node/free embeddings
and the width exponent. Its dependent flag types can be transported
unchanged when reading the actual paired charts. -/
theorem PendingStep.permits.cast_with_insertion
    (im : I.m=I'.m) (ik : I.k=I'.k) (jm : J.m=J'.m) (jk : J.k=J'.k)
    (node : HEq p.node p'.node) (free : HEq p.free p'.free) (width : HEq w.exponent w'.exponent)
    {a : PendingStep I.m I.k} {b : Shape J.m J.k} (h : a.permits p w b) :
    (cast (congrArg₂ PendingStep im ik) a).permits p' w' (cast (congrArg₂ Shape jm jk) b) := by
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
  have expEq := eq_of_heq width
  change a.permits p' w' b
  cases a with
  | thickness =>
    cases b <;> simp only [PendingStep.permits] at h ⊢ <;>
      first | exact h | simpa only [← expEq] using h
  | reorder outer => cases b <;> exact h
  | active change =>
    cases change <;> cases b <;> simp only [PendingStep.permits,Shape.extended] at h ⊢ <;>
      first | exact h | simpa only [← nodeEq,← freeEq] using h

/-- Passing the prescribed list through matching flag types keeps
all its original permissions. -/
theorem PendingStep.permits_list_cast
    (im : I.m=I'.m) (ik : I.k=I'.k) (jm : J.m=J'.m) (jk : J.k=J'.k)
    (node : HEq p.node p'.node) (free : HEq p.free p'.free) (width : HEq w.exponent w'.exponent)
    {steps : List (PendingStep I.m I.k)} {shapes : List (Shape J.m J.k)}
    (h : List.Forall₂ (PendingStep.permits p w) steps shapes) :
    List.Forall₂ (PendingStep.permits p' w')
      (steps.map (cast (congrArg₂ PendingStep im ik))) (shapes.map (cast (congrArg₂ Shape jm jk))) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h hs ih => exact List.Forall₂.cons (h.cast_with_insertion im ik jm jk node free width) ih

/-- Matching the whole lower structural list automatically matches
its lifted pending prescriptions. -/
theorem PendingStep.permits_list_under_thickness
    {steps : List (PendingStep I.m I.k)} {old new : List (Shape J.m J.k)}
    (h : List.Forall₂ (PendingStep.permits p w) steps old)
    (paired : List.Forall₂ Shape.thicknessLifted old new) :
    List.Forall₂ (PendingStep.permits p w) (steps.map PendingStep.underThickness) new := by
  induction h generalizing new with
  | nil => cases paired; exact List.Forall₂.nil
  | cons first tail ih =>
    cases paired with
    | cons lift rest => exact List.Forall₂.cons (first.under_lift lift) (ih rest)

/-- The previously completed active list and the old pending list
are both retained by the actual paired structural replay. -/
theorem PendingStep.permits_active_pending_under_thickness
    {active : List (Shape I.m I.k)} {pending : List (PendingStep I.m I.k)}
    {first rest new : List (Shape J.m J.k)}
    (ha : List.Forall₂ (Shape.extended p.node p.free) active first)
    (hp : List.Forall₂ (PendingStep.permits p w) pending rest)
    (paired : List.Forall₂ Shape.thicknessLifted (first++rest) new) :
    List.Forall₂ (PendingStep.permits p w) (active.map PendingStep.active ++ pending.map PendingStep.underThickness) new := by
  have activeSteps : List.Forall₂ (PendingStep.permits p w) (active.map PendingStep.active) first := by
    clear paired
    induction ha with
    | nil => exact List.Forall₂.nil
    | cons h hs ih => exact List.Forall₂.cons h ih
  have join {a b : List (PendingStep I.m I.k)} {c d : List (Shape J.m J.k)}
      (h : List.Forall₂ (PendingStep.permits p w) a c) (h' : List.Forall₂ (PendingStep.permits p w) b d) :
      List.Forall₂ (PendingStep.permits p w) (a++b) (c++d) := by
    induction h with
    | nil => exact h'
    | cons h hs ih => exact List.Forall₂.cons h ih
  have all := permits_list_under_thickness (join activeSteps hp) paired
  simpa only [List.map_append,List.map_map,Function.comp_def,PendingStep.underThickness] using all

#print axioms PendingStep.permits.cast_with_insertion
#print axioms PendingStep.permits_list_under_thickness
#print axioms PendingStep.permits_active_pending_under_thickness

end Hilbert16.CleanRoom
