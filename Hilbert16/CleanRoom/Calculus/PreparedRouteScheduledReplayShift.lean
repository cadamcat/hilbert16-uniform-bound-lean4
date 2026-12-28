import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExtendColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Assigning the new tangent to the added coordinates -/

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

open Classical in
def incoming : Space (R.result.n+R.result.k) :=
  Fin.append
    (fun i : Fin R.result.n => if h : i.val < D.n then
        direction (Fin.castAdd D.k ⟨i.val, h⟩) else 0)
    (fun i : Fin R.result.k => if h : i ∈ range R.complete.oldFree then
        direction (Fin.natAdd D.n h.choose) else 0)

theorem incoming_norm (bound : ‖direction‖ ≤ 1) : ‖R.incoming direction‖ ≤ 1 := by
  classical
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    simp only [incoming, Fin.append_left]
    split
    · exact (norm_le_pi_norm direction _).trans bound
    · simp
  | right i =>
    simp only [incoming, Fin.append_right]
    split
    · exact (norm_le_pi_norm direction _).trans bound
    · simp

def liftDirections := R.pair.extendDirections J (R.incoming direction)

theorem lift_extra (i : Fin D.n) (lt : i.val < extra) :
    ∃ l : Fin R.result.n, i.val = l.val ∧ ∀ v,
      R.liftDirections direction J v (Fin.castAdd R.result.k l) = v.2 * direction (Fin.castAdd D.k i) := by
  classical
  let l : Fin R.result.n := ⟨i.val, by rw [R.size]; omega⟩
  have outside : Fin.castAdd R.result.k l ∉ range (selectIndex R.pair.ordinary R.pair.free) := by
    rintro ⟨j, eq⟩
    induction j using Fin.addCases with
    | left j =>
      have same := congrArg Fin.val eq
      simp only [selectIndex, Fin.addCases_left, Fin.val_castAdd, R.shift, l] at same
      omega
    | right j =>
      have same := congrArg Fin.val eq
      simp only [selectIndex, Fin.addCases_right, Fin.val_natAdd, Fin.val_castAdd] at same
      omega
  refine ⟨l, rfl, fun v => ?_⟩
  rw [liftDirections, R.pair.unselected _ _ _ _ outside]
  have ok : l.val < D.n := i.isLt
  simp only [incoming, Fin.append_left, ok, dite_true]
  rfl

theorem lift_free (member : p ∈ E.path) (i : Fin D.k) (fresh : i ∉ range X.free)
    (v : Space q × ℝ) :
    R.liftDirections direction J v (Fin.natAdd R.result.n (R.complete.oldFree i)) =
      v.2 * direction (Fin.natAdd D.n i) := by
  classical
  have count := (scheduled_suffix_free member).1
  have outside : Fin.natAdd R.result.n (R.complete.oldFree i) ∉
      range (selectIndex R.pair.ordinary R.pair.free) := by
    rintro ⟨j, eq⟩
    induction j using Fin.addCases with
    | left j =>
      have same := congrArg Fin.val eq
      simp only [selectIndex, Fin.addCases_left, Fin.val_castAdd, Fin.val_natAdd] at same
      omega
    | right j =>
      let l := Fin.cast count j
      simp only [selectIndex, Fin.addCases_right, R.matched count j l rfl] at eq
      exact fresh ⟨l, R.complete.oldFree.injective (Fin.natAdd_injective _ _ eq)⟩
  have h : R.complete.oldFree i ∈ range R.complete.oldFree := ⟨i, rfl⟩
  have eq := R.complete.oldFree.injective h.choose_spec
  rw [liftDirections, R.pair.unselected _ _ _ _ outside]
  simp only [incoming, Fin.append_right, h, dite_true, eq]

#print axioms incoming_norm
#print axioms lift_extra
#print axioms lift_free

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
