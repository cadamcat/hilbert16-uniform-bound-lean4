import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The common structural list of a thickness family

The reverse block and the scalar stores contribute no entries.
The prescribed thickness and its permutation are fixed before
the member is chosen. Each subsequent structural entry is determined
by the corresponding old change and the new transverse base.
Source: `05-elimination.tex:233–239,254–269,408–418,649–673,970–978`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E U Y J D Z : Endpoint source}
  {V : Segment X I E} {W : Segment X I Z} {C : Segment Y J D} {B : Segment Y J U}
  {L : Layout C e r} {M : Layout B e r} {R : LiftRequest X I L} {S : LiftRequest X I M}

theorem Transverse.reorder.unique {a : Transverse m k e} {p q : List (Change m k)}
    (left : a.reorder p) (right : a.reorder q) : p = q := by
  cases a with
  | promotion => exact Eq.trans left (Eq.symm right)
  | thickness b u t =>
    obtain ⟨A, h, h', rfl⟩ := left
    obtain ⟨B, g, g', rfl⟩ := right
    have same : A = B := by
      ext x i
      refine Fin.lastCases ((h' x).trans (g' x).symm) (fun j => ?_) i
      exact (h x j).trans (g x j).symm
    rw [same]

theorem Transverse.stored_shape (a : Transverse m k e) (j : ℕ) :
    (a.withStored j).shape = a.change.shape := by
  cases a <;> rfl

namespace LiftRequest

theorem orderedThrough.thickness_shape (history : R.orderedThrough V C.changes.length)
    (thick : R.mode.fresh = 1) :
    ∃ (perm : List (Change I.m I.k)) (xs : List (Shape I.m I.k)),
      R.mode.reorder perm ∧
      V.shape = (R.mode.change :: perm).filterMap Change.shape ++ xs ∧
      List.Forall₂ (Shape.replayed R.mode.baseValue) C.shape xs := by
  obtain ⟨_, _, depth, extra, perm, rest, _, reorder, stores, changes, _, paired⟩ := history
  have none : (reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra).filterMap Change.shape = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_
    obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp hs
    rcases List.mem_append.mp hc with left | right
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp left
      cases eq
    obtain ⟨_, _, _, rfl⟩ := (stores _ right).isStore
    cases eq
  rw [List.take_length] at paired
  refine ⟨perm, _, reorder, ?_, paired thick⟩
  rw [Segment.shape, changes, List.filterMap_append, List.filterMap_append, List.filterMap_append,
    List.filterMap_append, none,
    show ([Change.select] : List (Change I.m I.k)).filterMap Change.shape = [] from rfl,
    show ([Change.select, Change.adjust] : List (Change I.m I.k)).filterMap Change.shape = [] from rfl,
    List.nil_append, List.nil_append, List.append_nil]
  simp only [List.filterMap_cons, Transverse.stored_shape]

theorem orderedThrough.same_shape (history : R.orderedThrough V C.changes.length)
    (other : S.orderedThrough W B.changes.length) (thick : R.mode.fresh = 1)
    (same : S.mode = R.mode) (fixed : C.shape = B.shape) : V.shape = W.shape := by
  obtain ⟨p, xs, start, split, left⟩ := history.thickness_shape thick
  obtain ⟨q, ys, start', split', right⟩ := other.thickness_shape (by rw [same, thick])
  rw [same] at start' split' right
  rw [← fixed] at right
  rw [split, split', start.unique start', Shape.replayed.list_unique left right]

#print axioms orderedThrough.thickness_shape
#print axioms orderedThrough.same_shape

end LiftRequest
end Hilbert16.CleanRoom
