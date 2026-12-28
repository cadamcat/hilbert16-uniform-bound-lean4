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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # A physical square with a previously inserted parameter -/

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


namespace Lower

/-- A direction of the pending promotion already present in the
lower chart. Its joint variation with the physical directions stays
in the frozen slice. Source: `05-elimination.tex:333–345,836–861`. -/
structure External (B : Lower E p q) where
  vary : Space q × ℝ →L[ℝ] Space (E.n+E.k)
  unit : ‖vary‖ ≤ 1
  frozen : ∀ v i, vary v (Fin.natAdd E.n (E.oldFree i)) = 0
  restrict : ∀ v, vary (v, 0) = B.vary v

namespace External

variable {B : Lower E p q} (U : B.External)

def full (a : ℕ) := fderiv ℝ p.input (E.anchors.point a) ∘L U.vary
def physical (a : ℕ) := coordinateSelector B.rows ∘L U.full a

theorem lower (a : ℕ) :
    U.physical a ∘L inl ℝ (Space q) ℝ = B.jacobian a := by
  apply ContinuousLinearMap.ext
  intro v
  change coordinateSelector B.rows (fderiv ℝ p.input (E.anchors.point a) (U.vary (v, 0))) = _
  rw [U.restrict]
  rfl

/-- The derivative of the retained entries at fixed lower
physical input is compared to the prescribed coordinate variation.
Only the entries present before the transverse solve are used.
Source: `05-elimination.tex:367–381,836–861,946–968`. -/
def Accurate (direction : Space (p.before.n+p.before.k)) (ρ : ℕ → ℝ) (t : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ i, retainedRow p i →
    ‖U.full a (scheduledCompensation (U.physical a)) i - direction i‖ ≤ K * ρ a ^ t

theorem extend (R : ScheduledComparedLift E D p X ν r s order target)
    (member : p ∈ E.path) (direction : Space (D.n+D.k))
    (bound : ‖direction‖ ≤ 1) (axis : direction (Fin.castAdd D.k X.axis) = 0)
    (physical : ∀ i, direction (row X (B.rows i)) = 0) :
    ∃ (d : ℕ) (C : R.Coordinates q d), C.Frozen ∧ C.lower = B.rows ∧
      C.direct = direction ∧ ∀ v, R.pair.input (C.includeInputs v) = U.vary v := by
  classical
  let I := {i // retainedRow p i}
  let l := Fintype.equivFin I
  let records := fun j => (l.symm j).val
  have kept : ∀ j, retainedRow p (records j) := fun j => (l.symm j).property
  have all : ∀ j, retainedRow p j → j ∈ range B.rows ∨ j ∈ range records := by
    intro j h
    exact Or.inr ⟨l ⟨j, h⟩, congrArg Subtype.val (l.symm_apply_apply ⟨j, h⟩)⟩
  let C := R.coordinates direction U.vary B.rows records member bound U.unit
    B.old kept all axis physical
  exact ⟨_, C, R.coordinates_frozen direction U.vary B.rows records member bound U.unit
    B.old kept all axis physical U.frozen, rfl, rfl,
    R.coordinates_project direction U.vary B.rows records member bound U.unit B.old kept all axis physical⟩

variable {R} (C : R.Coordinates q d)

theorem at_sample (rows : C.lower = B.rows)
    (proj : ∀ v, R.pair.input (C.includeInputs v) = U.vary v) (a : ℕ) :
    let x := R.pair.comparisonPoint a
    C.lowerCenter x = U.physical (R.pair.clock a) ∧
    C.recordCenter x = coordinateSelector C.records ∘L U.full (R.pair.clock a) := by
  intro x
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    unfold Coordinates.lowerCenter centerBlock physical full
    simp only [comp_apply, rows, proj, x, R.pair.comparison_selected]
  · apply ContinuousLinearMap.ext
    intro v
    unfold Coordinates.recordCenter centerBlock full
    simp only [comp_apply, proj, x, R.pair.comparison_selected]

end External

end Lower

#print axioms Lower.External.lower
#print axioms Lower.External.extend
#print axioms Lower.External.at_sample

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
