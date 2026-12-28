import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ChronologicalPendingPlan
/-! # The whole pending list at the next thickness

The lower active prefix is ordered by its original matched shapes.
The already proved active-boundary test supplies the rest of the
lower list. Their concatenation is the complete list lifted by the
new thickness. Source: `05-elimination.tex:653–673,870–909,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I V J K D E : Endpoint source} {B : Segment Y I V} {C : Segment Y J D}
  {L : Layout C e r} {R : LiftRequest X K L} {S : Segment X K E}
  {p : Retention I J} {s : ℕ → ℕ} {u : StageWidth J} {plan : List (PendingStep I.m I.k)}

/-- Read the completed active matches and the actual pending
suffix as the full paired lower structural list. -/
theorem KeepsActive.permits_all {st : ℕ} (h : KeepsActive B plan p s u C st)
    (first : List.Forall₂ (Shape.extended p.node p.free) B.shape
      ((C.changes.take st).filterMap Change.shape)) :
    List.Forall₂ (PendingStep.permits p u) (B.shape.map PendingStep.active ++ plan) C.shape := by
  have H {old : List (Shape I.m I.k)} {new : List (Shape J.m J.k)}
      (pair : List.Forall₂ (Shape.extended p.node p.free) old new) :
      List.Forall₂ (PendingStep.permits p u) (old.map PendingStep.active) new := by
    induction pair with
    | nil => exact .nil
    | cons h ht ih => exact .cons h ih
  have active := H first
  obtain ⟨_,_,_,_,_,reached⟩ := h
  apply Reached.elim reached
  intro U ⟨_,_,_,_,_,_,_,_,_,finish,quiet,pending,_⟩
  rw [← quiet.pending_shapes] at pending
  have split : C.shape = (C.changes.take st).filterMap Change.shape ++
      (C.changes.drop st).filterMap Change.shape := by
    rw [← List.filterMap_append,List.take_append_drop]
    rfl
  rw [split]
  have append {a b : List (PendingStep I.m I.k)} {c d : List (Shape J.m J.k)}
      (h : List.Forall₂ (PendingStep.permits p u) a c) (h' : List.Forall₂ (PendingStep.permits p u) b d) :
      List.Forall₂ (PendingStep.permits p u) (a++b) (c++d) := by
    induction h with
    | nil => exact h'
    | cons h hs ih => exact .cons h ih
  exact append active pending

#print axioms KeepsActive.permits_all

end Hilbert16.CleanRoom
