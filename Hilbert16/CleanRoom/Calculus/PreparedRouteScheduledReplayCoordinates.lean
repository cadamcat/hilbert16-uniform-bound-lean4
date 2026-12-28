import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExtendColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayShift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The physical coordinate choice for the lifted square -/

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

variable (direction : Space (D.n+D.k))
  (J : Space q × ℝ →L[ℝ] Space (E.n+E.k))

variable (lower : Fin q → Fin (p.before.n+p.before.k)) (records : Fin d → Fin (p.before.n+p.before.k))

/-- The selected old physical and record positions exhaust the
old inputs other than the discarded last coordinate. All remaining
positions are supplied by the single new parameter.
Source: `05-elimination.tex:233–245,319–345,367–381`. -/
def coordinates (member : p ∈ E.path) (bounded : ‖direction‖ ≤ 1) (unit : ‖J‖ ≤ 1)
    (old : ∀ j, retainedRow p (lower j)) (kept : ∀ j, retainedRow p (records j))
    (all : ∀ j, retainedRow p j → j ∈ range lower ∨ j ∈ range records)
    (axis : direction (Fin.castAdd D.k X.axis) = 0)
    (physical : ∀ j, direction (row X (lower j)) = 0) : R.Coordinates q d where
  includeInputs := R.liftDirections direction J
  unit := R.pair.unit_extension J _ unit (R.incoming_norm direction bounded)
  lower := lower
  records := records
  old := old
  kept := kept
  direct := direction
  fixed_axis := axis
  fixed_lower := physical
  cover := by
    intro a
    by_cases last : a = Fin.castAdd D.k X.axis
    · exact Or.inl last
    right
    have read (j) (ok : retainedRow p j) (eq : a = row X j) :
        (∃ i, a = row X (lower i)) ∨ (∃ i, a = row X (records i)) := by
      rcases all j ok with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨i, eq⟩
      · exact Or.inr ⟨i, eq⟩
    induction a using Fin.addCases with
    | left i =>
      by_cases small : i.val < extra
      · obtain ⟨l, same, value⟩ := R.lift_extra direction J i small
        exact Or.inr (Or.inr (Or.inl ⟨i, l, rfl, same, small, value⟩))
      have size := X.size
      have atEnd := X.last
      have nz : i.val ≠ X.axis.val := fun eq => last (congrArg (Fin.castAdd D.k) (Fin.ext eq))
      let j : Fin p.before.n := ⟨i.val - extra, by omega⟩
      have ok : retainedRow p (Fin.castAdd p.before.k j) := by
        intro u hu
        obtain rfl : j = u := Fin.castAdd_inj.mp hu
        change i.val - extra + 1 < p.before.n
        omega
      have eq : i = shifted X j := Fin.ext (by change i.val = extra + (i.val - extra); omega)
      have covered := read _ ok (by rw [row, selectIndex, Fin.addCases_left, ← eq])
      exact covered.imp_right Or.inl
    | right i =>
      by_cases selected : i ∈ range X.free
      · obtain ⟨j, rfl⟩ := selected
        have ok : retainedRow p (Fin.natAdd p.before.n j) := by
          intro u hu
          have hv := congrArg Fin.val hu
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
        have covered := read _ ok (by rw [row, selectIndex, Fin.addCases_right])
        exact covered.imp_right Or.inl
      · exact Or.inr (Or.inr (Or.inr ⟨i, rfl, R.lift_free direction J member i selected⟩))

variable (member : p ∈ E.path) (bounded : ‖direction‖ ≤ 1) (unit : ‖J‖ ≤ 1)
  (old : ∀ j, retainedRow p (lower j)) (kept : ∀ j, retainedRow p (records j))
  (all : ∀ j, retainedRow p j → j ∈ range lower ∨ j ∈ range records)
  (axis : direction (Fin.castAdd D.k X.axis) = 0)
  (physical : ∀ j, direction (row X (lower j)) = 0)

theorem coordinates_frozen (fixed : ∀ v i, J v (Fin.natAdd E.n (E.oldFree i)) = 0) :
    (R.coordinates direction J lower records member bounded unit old kept all axis physical).Frozen :=
  R.pair.extension_frozen J _ fixed

theorem coordinates_project (v : Space q × ℝ) :
    R.pair.input ((R.coordinates direction J lower records member bounded unit old kept all axis physical).includeInputs v) =
      J v := R.pair.extended _ _ v

#print axioms coordinates
#print axioms coordinates_frozen
#print axioms coordinates_project

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
