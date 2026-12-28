import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.TraceChangeLift
/-! # The shapes of a replayed block

A replayed coordinate change keeps its data on the retained inputs and is
the identity on the added ones; a replayed regular replacement keeps its
regular data. Such a shape is raised from the original one along any
embedding of the nodes and of the free inputs. A continuation of a segment
keeps the changes of the segment in front.
Source: `05-elimination.tex:236–239,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A replayed shape is raised from the original shape along any embeddings
of the nodes and of the free inputs. -/
theorem Shape.Replayed.extended {I J : Endpoint source} (node : Fin I.m ↪o Fin J.m)
    (free : Fin I.k ↪o Fin J.k) {a : Shape I.m I.k} {b : Shape J.m J.k} (h : a.Replayed b) :
    Shape.extended node free a b := by
  cases a <;> cases b <;> first | exact h | exact False.elim h

/-- A replayed list of shapes is raised from the original list. -/
theorem Shape.Replayed.extended_list {I J : Endpoint source} (node : Fin I.m ↪o Fin J.m)
    (free : Fin I.k ↪o Fin J.k) {as : List (Shape I.m I.k)} {bs : List (Shape J.m J.k)}
    (h : List.Forall₂ Shape.Replayed as bs) : List.Forall₂ (Shape.extended node free) as bs :=
  h.imp fun _ _ r => r.extended node free

/-- A continuation keeps the changes of the segment in front. -/
theorem Segment.extend_take {X I E E' : Endpoint source} (V : Segment X I E) (S : Segment E E E') {l : ℕ}
    (hl : l ≤ V.changes.length) : (V.extend S).changes.take l = V.changes.take l := by
  rw [Segment.extend_changes,List.take_append_of_le_length hl]

/-- The shapes of the first changes of a continuation of a replay are raised
from the shapes of the replayed block. -/
theorem Segment.first_of_replayed {X I V J K E : Endpoint source} (B : Segment X I V) (C : Segment X J K)
    (R : Segment X J E) (node : Fin I.m ↪o Fin J.m) (free : Fin I.k ↪o Fin J.k)
    (front : R.changes.take B.changes.length = C.changes)
    (replayed : List.Forall₂ Shape.Replayed B.shape C.shape) :
    List.Forall₂ (Shape.extended node free) B.shape
      ((R.changes.take B.changes.length).filterMap Change.shape) := by
  rw [front]
  exact Shape.Replayed.extended_list node free replayed

/-- Segments without shapes have no shapes in any of their first changes. -/
theorem Segment.first_of_empty {X I V J E : Endpoint source} (B : Segment X I V) (C : Segment X J E)
    (node : Fin I.m ↪o Fin J.m) (free : Fin I.k ↪o Fin J.k) (hB : B.shape = []) (hC : C.shape = []) :
    List.Forall₂ (Shape.extended node free) B.shape
      ((C.changes.take B.changes.length).filterMap Change.shape) := by
  have none : (C.changes.take B.changes.length).filterMap Change.shape = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro sh mem
    obtain ⟨c,hc,hs⟩ := List.mem_filterMap.mp mem
    have whole : sh ∈ C.shape := List.mem_filterMap.mpr ⟨c,List.mem_of_mem_take hc,hs⟩
    rw [hC] at whole
    cases whole
  rw [hB,none]
  exact .nil

#print axioms Shape.Replayed.extended
#print axioms Shape.Replayed.extended_list
#print axioms Segment.extend_take
#print axioms Segment.first_of_replayed
#print axioms Segment.first_of_empty

end Hilbert16.CleanRoom
