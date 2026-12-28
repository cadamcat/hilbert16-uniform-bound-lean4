import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalOpening
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # Dimension and promotion count of a chronological lift

The initial stores contribute no promotion. The transverse step
contributes one precisely in the promotion case. Each later
structural change preserves the count of its center counterpart
and cannot be a restriction to a zero section.
Source: `05-elimination.tex:84–98,233–245,254–269,345–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k m' k' : ℕ}

def Shape.promotes : Shape m k → ℕ
  | .promotion .. => 1
  | _ => 0

theorem Shape.lifted.promotes {a : Shape m k} {b : Shape m' k'} (h : a.lifted b) :
    a.promotes = b.promotes := by
  cases a <;> cases b <;> first | rfl | exact False.elim h

theorem Shape.lifted.unrestricted {a : Shape m k} (l : ℕ) :
    ¬ a.lifted (Shape.restrict (m := m') (k := k') l) := by
  cases a <;> exact fun h => h

theorem Shape.paired_counts {xs : List (Shape m k)} {ys : List (Shape m' k')}
    (h : List.Forall₂ Shape.lifted xs ys) :
    (xs.map Shape.promotes).sum = (ys.map Shape.promotes).sum ∧
      ∀ l, Shape.restrict l ∉ ys := by
  induction h with
  | nil => simp
  | @cons a b xs ys pair _ ih =>
    refine ⟨by simp only [List.map_cons, List.sum_cons, pair.promotes, ih.1], ?_⟩
    intro l mem
    rcases List.mem_cons.mp mem with eq | later
    · subst b
      exact Shape.lifted.unrestricted l pair
    · exact ih.2 l later

theorem Change.promotion_sum (xs : List (Change m k)) :
    ((xs.filterMap Change.shape).map Shape.promotes).sum =
      (xs.filter (fun c => match c with | .promotion .. => true | _ => false)).length := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    rw [List.filterMap_cons]
    cases c <;> simp [Change.shape, Shape.promotes, ih, Nat.add_comm]

variable {T : Type} {n e r e' r' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E}

theorem Segment.promotion_sum (V : Segment X I E) :
    (V.shape.map Shape.promotes).sum = V.promotionCount := by
  unfold shape promotionCount
  rw [Change.promotion_sum]
  apply congrArg List.length
  apply congrArg (fun f => V.changes.filter f)
  funext c
  cases c <;> rfl

theorem Layout.Regular.count (reg : L.Regular) : r = C.promotionCount := by
  obtain ⟨_, _, _, count, _⟩ := reg
  rw [count, Segment.promotionCount]
  apply congrArg List.length
  apply congrArg (fun f => C.changes.filter f)
  funext c
  cases c <;> rfl

theorem Transverse.reorder.counts {mode : Transverse m k e}
    {perm : List (Change m k)} (reorder : mode.reorder perm) (d : ℕ) :
    let first := (mode.withStored d :: perm).filterMap Change.shape
    (first.map Shape.promotes).sum = mode.promoted ∧
      (∀ l, Shape.restrict l ∉ first) ∧ 0 < first.length := by
  cases mode with
  | thickness =>
    obtain ⟨_, _, _, rfl⟩ := reorder
    simp [Transverse.withStored, Change.shape, Transverse.promoted, Shape.promotes]
  | promotion =>
    change perm = [] at reorder
    subst perm
    simp [Transverse.withStored, Change.shape, Transverse.promoted, Shape.promotes]

theorem LiftRequest.Chronological.counts (chron : R.Chronological V) :
    V.promotionCount = C.promotionCount + R.mode.promoted ∧ V.noRestriction ∧ 0 < V.shape.length := by
  obtain ⟨_, _, depth, extra, perm, rest, _, changes, only, reorder, lifted⟩ := chron
  let initial := reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra
  have none : initial.filterMap Change.shape = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_
    obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp hs
    rcases List.mem_append.mp hc with left | right
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp left
      cases eq
    · have h := only _ right
      cases c <;> first | exact False.elim h | cases eq
  obtain ⟨count, whole⟩ := Shape.paired_counts lifted
  have split : ∃ first : List (Shape I.m I.k),
      V.shape = first ++ rest.filterMap Change.shape ∧
      (first.map Shape.promotes).sum = R.mode.promoted ∧
      (∀ l, Shape.restrict l ∉ first) ∧ 0 < first.length := by
    have generic (s : ℕ) (eq : V.changes = initial ++ R.mode.withStored s :: (perm ++ rest)) :
        V.shape = (R.mode.withStored s :: perm).filterMap Change.shape ++ rest.filterMap Change.shape := by
      rw [Segment.shape, eq, List.filterMap_append, none, List.nil_append,
        ← List.cons_append, List.filterMap_append]
    exact ⟨_, generic _ changes, reorder.counts _⟩
  obtain ⟨first, shape, promoted, valid, pos⟩ := split
  refine ⟨?_, ?_, ?_⟩
  · rw [← V.promotion_sum, ← C.promotion_sum, shape, List.map_append, List.sum_append,
      promoted, ← count, Nat.add_comm]
  · intro l mem
    have h : Shape.restrict l ∈ V.shape := List.mem_filterMap.mpr ⟨_, mem, rfl⟩
    rw [shape] at h
    exact (List.mem_append.mp h).elim (valid l) (whole l)
  · rw [shape, List.length_append]
    omega

theorem LiftRequest.keepsAt.count {M : Layout V e' r'} {time : ℕ → ℕ}
    (keep : R.keepsAt M time) (chron : R.Chronological V) (reg : L.Regular) :
    r' = V.promotionCount :=
  keep.2.1.trans ((congrArg (· + R.mode.promoted) reg.count).trans chron.counts.1.symm)

#print axioms Shape.paired_counts
#print axioms Change.promotion_sum
#print axioms Segment.promotion_sum
#print axioms Layout.Regular.count
#print axioms LiftRequest.Chronological.counts
#print axioms LiftRequest.keepsAt.count

end Hilbert16.CleanRoom
