import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundaryCapacity
import Hilbert16.CleanRoom.BoundaryPositions
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveCapacity
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveEnumeration
import Hilbert16.CleanRoom.PassiveSegment
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplacementAssignment
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The common order of the record and exogenous outputs

The number of independent arguments is read from the list of
coordinate replacements. Between two replacements even a change
of Taylor depth does not affect that number or the set of inputs
still available. Thus the same lists work for the whole family.
Source: `05-elimination.tex:408–418,574–588,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k b l : ℕ}

namespace Shape

def afterStep (_ : ℕ) : Shape m k → ℕ
  | .affine (n := p) .. | .block (n := p) ..
  | .promotion (n := p) .. | .restrict p => p
  | .regular (n := p) .. | .scaling (n := p) .. | .thickness (n := p) .. => p + 1

theorem arity {ss : List (Shape m k)} (size : Follows Shape.fits ss n l) :
    ss.foldl afterStep n = l := by
  induction ss generalizing n with
  | nil => exact size
  | cons s ss ih =>
    obtain ⟨p, dims, rest⟩ := size
    have eq : afterStep n s = p := by cases s <;> exact dims.2.symm
    rw [List.foldl_cons, eq]
    exact ih rest

def positions (old : Fin b → Fin (n + k)) (ss : List (Shape m k)) :
    List (Fin (n + k)) × List (Fin (n + k)) :=
  if le : ss.foldl afterStep n + k - b ≤ (passiveInputs old ss).card then
    (List.ofFn (records old ss le), List.ofFn (exogenous old ss le))
  else ([], [])

theorem positions_eq (old : Fin b → Fin (n + k)) (ss : List (Shape m k))
    (size : Follows Shape.fits ss n l) (le : l + k - b ≤ (passiveInputs old ss).card) :
    positions old ss = (List.ofFn (records old ss le), List.ofFn (exogenous old ss le)) := by
  have eq := arity size
  subst l
  unfold positions
  rw [dite_eq_left le]

end Shape

variable {T : Type} {e r : ℕ} {F : FlagSignature m k} {c : Space n}
  {P : RealPacketField T F n c} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E}

theorem Segment.prefix_shape (C : Segment X I E) (j : ℕ) :
    (C.atBoundary j).shape = C.shape.take (C.structuralIndex j) := by
  have split : C.shape = (C.atBoundary j).shape ++
      (C.changes.drop j).filterMap Change.shape := by
    change C.shape = (C.changes.take j).filterMap Change.shape ++ _
    rw [← List.filterMap_append, List.take_append_drop]
    rfl
  rw [split, show C.structuralIndex j = (C.atBoundary j).shape.length from rfl, List.take_left]

theorem Segment.capacity.lists (cap : C.capacity) (stored : C.earlier.StoresOrdinary) :
    ∃ (e r : ℕ) (M : Layout C e r),
      (List.ofFn M.records, List.ofFn M.exogenous) =
        Shape.positions C.retention.position C.shape := by
  obtain ⟨M, recs, extra⟩ := cap.layout stored
  refine ⟨_, _, M, ?_⟩
  rw [recs, extra]
  exact (Shape.positions_eq _ _ C.shape_fits _).symm

namespace PrefixData

variable (D : PrefixData I) (p : Retention X I)

def orderedAt (a : ℕ) : List (Fin (I.n + I.k)) × List (Fin (I.n + I.k)) :=
  if a = 0 ∨ a = D.shape.length then (D.recordOrder a, D.exogenousOrder a)
  else Shape.positions p.position (D.shape.take a)

def ordered : PrefixData I :=
  { D with recordOrder := fun j => (D.orderedAt p j).1,
           exogenousOrder := fun j => (D.orderedAt p j).2 }

theorem ordered_first : (D.ordered p).recordOrder 0 = D.recordOrder 0 ∧
    (D.ordered p).exogenousOrder 0 = D.exogenousOrder 0 := by
  simp [ordered, orderedAt]

theorem ordered_last :
    (D.ordered p).recordOrder D.shape.length = D.recordOrder D.shape.length ∧
    (D.ordered p).exogenousOrder D.shape.length = D.exogenousOrder D.shape.length := by
  simp [ordered, orderedAt]

end PrefixData

theorem Layout.common_replacement (L : Layout C e r) {D : PrefixData I} {p : Retention X I}
    (shape : C.shape = D.shape) (retain : C.retention = p)
    (recs : List.ofFn L.records = D.recordOrder D.shape.length)
    (extra : List.ofFn L.exogenous = D.exogenousOrder D.shape.length)
    (whole : C.noRestriction) (origins : C.residualPositions)
    {s : ℕ} (start : C.structuralIndex s = 0) (stored : (C.earlier_stage s).StoresOrdinary)
    (j : ℕ) (lt : j + 1 < C.changes.length) (change : C.Replaces j) :
    ∃ (e' r' : ℕ) (M : Layout (C.atBoundary (j + 1)) e' r'),
      List.ofFn M.records = (D.ordered p).recordOrder (C.structuralIndex (j + 1)) ∧
      List.ofFn M.exogenous = (D.ordered p).exogenousOrder (C.structuralIndex (j + 1)) := by
  have pos := C.replaces_positive change
  by_cases last : C.structuralIndex (j + 1) = D.shape.length
  · obtain ⟨u, v, M, agree⟩ := L.at_replacement whole origins start stored j lt change
    obtain ⟨same, kept⟩ := agree (last.trans (congrArg List.length shape.symm))
    refine ⟨u, v, M, ?_⟩
    rw [last, (D.ordered_last p).1, (D.ordered_last p).2]
    exact ⟨same.trans recs, kept.trans extra⟩
  obtain ⟨u, v, M, lists⟩ := (L.boundary_capacity whole origins lt.le).lists
    (C.stored_at_positive start stored pos)
  change (_, _) = Shape.positions C.retention.position (C.atBoundary (j + 1)).shape at lists
  rw [retain, C.prefix_shape, shape] at lists
  refine ⟨u, v, M, ?_⟩
  simp only [PrefixData.ordered, PrefixData.orderedAt, pos.ne', last, or_self, ite_false]
  exact ⟨congrArg Prod.fst lists, congrArg Prod.snd lists⟩

#print axioms Shape.positions_eq
#print axioms Segment.prefix_shape
#print axioms Segment.capacity.lists
#print axioms Layout.common_replacement

end Hilbert16.CleanRoom
