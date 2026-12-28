import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExtendColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayShift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Stationary added input of an extended direction -/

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


theorem extra_input (i : Fin D.n) (lt : i.val < extra) :
    ∃ j : Fin R.result.n, (∀ x, R.complete.map x (Fin.castAdd D.k i) = x (Fin.castAdd R.result.k j)) ∧
      ∀ (J : Space q × ℝ →L[ℝ] Space (E.n+E.k)) v,
        R.pair.extendDirections J 0 v (Fin.castAdd R.result.k j) = 0 := by
  let j : Fin R.result.n := ⟨i.val, by rw [R.size]; omega⟩
  have outside : Fin.castAdd R.result.k j ∉ range (selectIndex R.pair.ordinary R.pair.free) := by
    rintro ⟨l, eq⟩
    induction l using Fin.addCases with
    | left l =>
      have same := congrArg Fin.val eq
      simp only [selectIndex, Fin.addCases_left, Fin.val_castAdd, R.shift, j] at same
      omega
    | right l =>
      have same := congrArg Fin.val eq
      simp only [selectIndex, Fin.addCases_right, Fin.val_natAdd, Fin.val_castAdd] at same
      omega
  refine ⟨j, (R.extra_coordinates i j rfl lt).1, fun J v => ?_⟩
  rw [R.pair.unselected _ _ _ _ outside, Pi.zero_apply, mul_zero]

#print axioms extra_input

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
