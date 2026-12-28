import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayBlocks
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCoordinates
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Lower physical derivatives on the original samples -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)

open ContinuousLinearMap

variable {q d : ℕ}

/-- Physical coordinates and source variations of the center map.
All the input data are fixed before the Taylor replay.
Source: `05-elimination.tex:333–345,367–381,750–767`. -/
structure Lower (E : ScheduledPreparedEndpoint source)
    (p : ScheduledPreparedPosition source (E.n+E.k)) (q : ℕ) where
  rows : Fin q → Fin (p.before.n+p.before.k)
  old : ∀ i, retainedRow p (rows i)
  vary : Space q →L[ℝ] Space (E.n+E.k)
  unit : ‖vary‖ ≤ 1
  frozen : ∀ v i, vary v (Fin.natAdd E.n (E.oldFree i)) = 0

namespace Lower

variable (B : Lower E p q)

def jacobian (a : ℕ) : Space q →L[ℝ] Space q :=
  coordinateSelector B.rows ∘L (fderiv ℝ p.input (E.anchors.point a) ∘L B.vary)

def independent : Space q × ℝ →L[ℝ] Space (E.n+E.k) :=
  B.vary ∘L fst ℝ (Space q) ℝ

theorem unit_independent : ‖B.independent‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact ((B.vary.le_of_opNorm_le B.unit v.1).trans_eq (one_mul _)).trans (le_max_left _ _)

/-- Both thickness and a new exogenous promotion leave the
independent lower input unchanged under direct variation.
Source: `05-elimination.tex:333–345,750–767,818–834`. -/
theorem extend (member : p ∈ E.path) (direction : Space (D.n+D.k))
    (bound : ‖direction‖ ≤ 1) (axis : direction (Fin.castAdd D.k X.axis) = 0)
    (fresh : ∀ i, retainedRow p i → direction (row X i) = 0) :
    ∃ (d : ℕ) (C : R.Coordinates q d), C.Frozen ∧ C.lower = B.rows ∧
      C.direct = direction ∧ C.reference = 0 ∧
      ∀ v, R.pair.input (C.includeInputs v) = B.vary v.1 := by
  classical
  let I := {i // retainedRow p i}
  let l := Fintype.equivFin I
  let records := fun j => (l.symm j).val
  have kept : ∀ j, retainedRow p (records j) := fun j => (l.symm j).property
  have all : ∀ j, retainedRow p j → j ∈ range B.rows ∨ j ∈ range records := by
    intro j h
    exact Or.inr ⟨l ⟨j, h⟩, congrArg Subtype.val (l.symm_apply_apply ⟨j, h⟩)⟩
  have physical : ∀ j, direction (row X (B.rows j)) = 0 := fun j => fresh _ (B.old j)
  let C := R.coordinates direction B.independent B.rows records member bound B.unit_independent
    B.old kept all axis physical
  refine ⟨_, C, ?_, rfl, rfl, funext fun i => fresh _ (kept i), ?_⟩
  · exact R.coordinates_frozen direction B.independent B.rows records member bound B.unit_independent
      B.old kept all axis physical (fun v i => B.frozen v.1 i)
  · exact R.coordinates_project direction B.independent B.rows records member bound B.unit_independent
      B.old kept all axis physical

variable {R} (C : R.Coordinates q d)

theorem at_sample (rows : C.lower = B.rows)
    (indep : ∀ v, R.pair.input (C.includeInputs v) = B.vary v.1) (a : ℕ) :
    let x := R.pair.comparisonPoint a
    C.lowerCenter x ∘L inl ℝ (Space q) ℝ = B.jacobian (R.pair.clock a) ∧
    C.recordCenter x (scheduledCompensation (C.lowerCenter x)) = 0 := by
  intro x
  have off : R.pair.input (C.includeInputs (0, 1)) = 0 :=
    (indep (0, 1)).trans (map_zero _)
  have zero (n : ℕ) (sel : Fin n → Fin (p.before.n+p.before.k)) :
      R.centerBlock x C.includeInputs sel (0, 1) = 0 := by
    simp only [centerBlock, comp_apply, off, map_zero]
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    unfold Coordinates.lowerCenter centerBlock jacobian
    simp only [comp_apply, rows, indep, x, R.pair.comparison_selected]
    rfl
  · have eq : scheduledCompensation (C.lowerCenter x) = (0, 1) := by
      have h : C.lowerCenter x (0, 1) = 0 := zero _ _
      rw [scheduledCompensation, h, map_zero, neg_zero]
    rw [eq]
    exact zero _ _

end Lower

#print axioms Lower.unit_independent
#print axioms Lower.extend
#print axioms Lower.at_sample

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
