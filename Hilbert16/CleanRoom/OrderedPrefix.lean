import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalOpening
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
/-! # The order of changes in partial Taylor lifts

The initial stores and the first substitution remain in place.
Appending one lifted change extends the matching by its actual
structural list. A selection or a store adds no entry to that list.
Source: `05-elimination.tex:48–58,254–269,319–332,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {t : ℕ} {c : Change J.m J.k}

def orderedThrough (R : LiftRequest X I L) (V : Segment X I E) (t : ℕ) : Prop :=
  V.retention = R.retention ∧ V.clock = R.clock ∧
  ∃ (depth : ℕ) (extra perm rest : List (Change I.m I.k)), 0 < depth ∧
    R.mode.reorder perm ∧
    (∀ c ∈ extra, c.Auxiliary) ∧
    V.changes = reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra ++ [Change.select] ++
      R.mode.withStored (I.d + 1 + extra.length) :: perm ++ [.select, .adjust] ++ rest ∧
    List.Forall₂ Shape.lifted ((C.changes.take t).filterMap Change.shape)
      (rest.filterMap Change.shape) ∧
    (R.mode.fresh = 1 → List.Forall₂ (Shape.replayed R.mode.baseValue)
      ((C.changes.take t).filterMap Change.shape) (rest.filterMap Change.shape))

private theorem paired_append {α β : Type} {f : α → β → Prop} {a c : List α} {b d : List β}
    (h : List.Forall₂ f a b) (tail : List.Forall₂ f c d) :
    List.Forall₂ f (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact tail
  | cons hx _ ih => exact List.Forall₂.cons hx ih

theorem orderedThrough.start {depth cnt : ℕ} (pos : 0 < depth)
    (retain : V.retention = R.retention) (clock : V.clock = R.clock)
    {extra perm : List (Change I.m I.k)} (reorder : R.mode.reorder perm)
    (len : extra.length = cnt)
    (stores : ∀ c ∈ extra, c.Auxiliary)
    (changes : V.changes = reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra ++ [Change.select] ++
        R.mode.withStored (I.d + 1 + cnt) :: perm ++ [.select, .adjust]) :
    R.orderedThrough V 0 := by
  refine ⟨retain, clock, depth, extra, perm, [], pos, reorder, stores, ?_, .nil, fun _ => .nil⟩
  rw [List.append_nil, len, changes]

theorem orderedThrough.skip (prev : R.orderedThrough V t)
    (hc : C.changes[t]? = some c) (inactive : c.shape = none) :
    R.orderedThrough V (t + 1) := by
  obtain ⟨keep, clock, depth, extra, perm, rest, pos, reorder, stores, changes, paired⟩ := prev
  refine ⟨keep, clock, depth, extra, perm, rest, pos, reorder, stores, changes, ?_⟩
  simpa only [List.take_add_one, hc, Option.toList_some, List.filterMap_append,
    List.filterMap_cons, inactive, List.filterMap_nil, List.append_nil] using paired

theorem orderedThrough.append (prev : R.orderedThrough V t)
    (hc : C.changes[t]? = some c) (S : Segment E E Z)
    (next : List.Forall₂ Shape.lifted c.shape.toList
      ((S.changes.map (Change.cast V.sameFlag.symm V.sameFree.symm)).filterMap Change.shape))
    (bases : R.mode.fresh = 1 → List.Forall₂ (Shape.replayed R.mode.baseValue) c.shape.toList
      ((S.changes.map (Change.cast V.sameFlag.symm V.sameFree.symm)).filterMap Change.shape)) :
    R.orderedThrough (V.extend S) (t + 1) := by
  obtain ⟨keep, clock, depth, extra, perm, rest, pos, reorder, stores, changes, paired⟩ := prev
  refine ⟨keep, clock, depth, extra, perm,
    rest ++ S.changes.map (Change.cast V.sameFlag.symm V.sameFree.symm), pos, reorder, stores, ?_, ?_⟩
  · rw [V.extend_changes S, changes, List.append_assoc]
  · have eq : [c].filterMap Change.shape = c.shape.toList := by cases h : c.shape <;> simp [h]
    rw [List.take_add_one, hc, Option.toList_some, List.filterMap_append, List.filterMap_append, eq]
    exact ⟨paired_append paired.1 next, fun h => paired_append (paired.2 h) (bases h)⟩

theorem orderedThrough.finish (h : R.orderedThrough V C.changes.length) : R.Chronological V := by
  obtain ⟨keep, clock, depth, extra, perm, rest, pos, reorder, stores, changes, paired⟩ := h
  rw [List.take_length] at paired
  exact chronological_of_opening pos keep clock reorder rfl (fun c h => (stores c h).isStore) changes paired.1

#print axioms orderedThrough.start
#print axioms orderedThrough.skip
#print axioms orderedThrough.append
#print axioms orderedThrough.finish

end Hilbert16.CleanRoom.LiftRequest
