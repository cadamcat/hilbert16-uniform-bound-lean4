import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.StoredPrefixReads
/-! # Bounded readings of the added ordinary inputs at the boundaries

An added ordinary input of the start is a bounded reading at a boundary when the
prefix keeps it, as a coordinate of the boundary chart, or when the prefix stores
it once and keeps it until the store. The coordinate changes never turn an
ordinary place into a free one. A segment with its prefix invariant has a layout
at each boundary, so each added ordinary input is there either a record, which is
bounded, or exogenous, which the prefix keeps.
Source: `05-elimination.tex:84–98,334–352,413–418,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

/-- The coordinate changes keep an ordinary place ordinary. -/
theorem Shape.follows_keeps_ordinary {m' k' : ℕ} (ss : List (Shape m' k')) {i : ℕ} {v : InputPlace}
    (h : Follows Shape.keeps ss (.ordinary i) v) : ∃ z, v = .ordinary z := by
  induction ss generalizing i with
  | nil => exact ⟨i, h.symm⟩
  | cons s ss ih =>
    obtain ⟨w, step, rest⟩ := h
    have kind : ∃ z, w = .ordinary z := by
      cases s <;> simp only [Shape.keeps, InputPlace.affine] at step
      all_goals first
        | exact ⟨i, step.2.symm⟩
        | exact ⟨i, step.2.2.symm⟩
        | (rcases step with ⟨l, h₁, _⟩ | ⟨u, v, _, h₂, _⟩
           · cases h₁
           · exact ⟨v.val, h₂⟩)
    obtain ⟨z, rfl⟩ := kind
    exact ih rest

namespace Segment

/-- An added ordinary input kept by the prefix is a coordinate of the boundary chart. -/
theorem boundary_read_of_kept (Q : Segment X I E) (j : ℕ) (i : Fin I.n) (z : Fin (Q.stage j).n)
    (keep : Change.preserves (Q.changes.take j) (.ordinary i.val) (.ordinary z.val)) :
    (Q.atBoundary j).boundedOutput (Fin.castAdd I.k i) := by
  apply (Q.atBoundary j).boundedOutput_coordinate (Fin.castAdd I.k i) z
  intro x _
  apply (Q.atBoundary j).read_retained
  rw [InputPlace.ofIndex_left, InputPlace.ofIndex_left]
  exact keep

/-- An added ordinary input stored by the prefix after being kept until the
store is a bounded reading at every later boundary. -/
theorem boundary_read_of_stored (Q : Segment X I E) {j t : ℕ} (lt : t < j) {d l : ℕ} {z : Fin l}
    (i : Fin I.n) (changeAt : Q.changes[t]? = some (.store (.ordinary z : PacketFormula d l I.m I.k)))
    (keep : Change.preserves (Q.changes.take t) (.ordinary i.val) (.ordinary z.val)) :
    (Q.atBoundary j).boundedOutput (Fin.castAdd I.k i) := by
  have pre : ∃ rest, (Q.atBoundary j).changes = (Q.atBoundary (t + 1)).changes ++ rest := by
    refine ⟨(Q.changes.take j).drop (t + 1), ?_⟩
    change Q.changes.take j = Q.changes.take (t + 1) ++ (Q.changes.take j).drop (t + 1)
    conv_lhs => rw [← List.take_append_drop (t + 1) (Q.changes.take j)]
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have changeAt' : (Q.atBoundary (t + 1)).changes[t]? =
      some (.store (.ordinary z : PacketFormula d l I.m I.k)) := by
    change (Q.changes.take (t + 1))[t]? = _
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self t)]
    exact changeAt
  have keep' : Change.preserves ((Q.atBoundary (t + 1)).changes.take t) (.ordinary i.val) (.ordinary z.val) := by
    change Change.preserves ((Q.changes.take (t + 1)).take t) _ _
    rw [List.take_take, Nat.min_eq_left (Nat.le_succ t)]
    exact keep
  exact boundedOutput_of_kept_store_prefix (Q.atBoundary (t + 1)) (Q.atBoundary j) pre changeAt' i keep'

/-- A segment with its prefix invariant reads every added ordinary input of its
start boundedly at each boundary. -/
theorem boundary_read_of_invariant (C : Segment X I E) {D : PrefixData I} {ρ : ℕ → ℝ} {order : ℕ}
    (inv : PrefixInvariant C D ρ order)
    (fixed : ∀ᶠ a in atTop, ∀ i,
      C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i))
    {j : ℕ} (hj : j ≤ C.changes.length) (i : Fin I.n)
    (added : Fin.castAdd I.k i ∉ range C.retention.position) :
    (C.atBoundary j).boundedOutput (Fin.castAdd I.k i) := by
  obtain ⟨e, r, L, -, -, -⟩ := (C.completed_iff_layout j fixed).mp (inv.2.2.2.1 j hj).1
  rcases (L.added (Fin.castAdd I.k i)).mpr added with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [← hq]
    exact L.bounded_records q i hq
  · have pass := L.passive q
    have kind := pass
    rw [hq, InputPlace.ofIndex_left] at kind
    obtain ⟨z, hz⟩ := Shape.follows_keeps_ordinary _ kind
    have target : ∃ w : Fin (C.stage j).n,
        L.perm (Fin.castAdd X.k (Fin.natAdd X.n q)) = Fin.castAdd _ w := by
      generalize hv : L.perm (Fin.castAdd X.k (Fin.natAdd X.n q)) = v at hz
      induction v using Fin.addCases with
      | left w => exact ⟨w, rfl⟩
      | right y =>
        rw [InputPlace.ofIndex_right] at hz
        cases hz
    obtain ⟨w, hw⟩ := target
    apply (C.atBoundary j).boundedOutput_coordinate _ w
    intro x _
    have read := (C.atBoundary j).read_retained pass x
    rw [hq, hw] at read
    exact read

end Segment

#print axioms Shape.follows_keeps_ordinary
#print axioms Segment.boundary_read_of_kept
#print axioms Segment.boundary_read_of_stored
#print axioms Segment.boundary_read_of_invariant

end Hilbert16.CleanRoom
