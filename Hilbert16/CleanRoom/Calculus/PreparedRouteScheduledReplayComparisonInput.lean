import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
/-! # Selecting the lower and transverse input samples -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledReplayPair

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable (R : ScheduledReplayPair D E)

private theorem single_ball {n : ℕ} (x : Space n) (i : Fin n) {r : ℝ} (pos : 0 < r) :
    x + Pi.single i (r/2) ∈ ball x r := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos pos)]
  exact half_lt_self pos

private theorem single_change {n : ℕ} (x : Space n) (i : Fin n) {r : ℝ} (pos : 0 < r) :
    ∃ y ∈ ball x r, y i ≠ x i ∧ ∀ l, l ≠ i → y l = x l := by
  refine ⟨_, single_ball x i pos, ?_, ?_⟩
  · rw [Pi.add_apply, Pi.single_eq_same]
    exact fun h => (half_pos pos).ne' (add_eq_left.mp h)
  · intro l ne
    rw [Pi.add_apply, Pi.single_eq_of_ne ne, add_zero]

/-- Since arbitrarily small perturbations of every inserted free
coordinate are admitted, each selected original free coordinate
must itself be one of the original free positions.
Source: `05-elimination.tex:233–245,387–400,436–443`. -/
theorem frozen_indices (i : Fin k) : R.free (D.oldFree i) ∈ range E.oldFree := by
  by_contra absent
  obtain ⟨r, hr, tail⟩ := R.maps 1 one_pos
  obtain ⟨a, ha⟩ := tail.exists
  let j := Fin.natAdd E.n (R.free (D.oldFree i))
  let x := E.anchors.point a
  obtain ⟨y, close, diff, fixed⟩ := single_change x j hr
  have short : y ∈ E.sourceBall r a := by
    refine ⟨close, fun l => ?_⟩
    have ne : Fin.natAdd E.n (E.oldFree l) ≠ j :=
      fun eq => absent ⟨l, Fin.natAdd_injective _ _ eq⟩
    exact fixed _ ne
  have atX : x ∈ E.sourceBall r a := ⟨mem_ball_self hr, fun _ => rfl⟩
  have eq := ((ha short).2 i).trans ((ha atX).2 i).symm
  rw [select_free, select_free] at eq
  exact diff eq

theorem frozen_covered (j : Fin k) : ∃ i, R.free (D.oldFree i) = E.oldFree j := by
  choose f keep using R.frozen_indices
  have inj : Function.Injective f := by
    intro i l eq
    exact D.oldFree.injective (R.free.injective
      ((keep i).symm.trans ((congrArg E.oldFree eq).trans (keep l))))
  obtain ⟨i, rfl⟩ := Finite.surjective_of_injective inj j
  exact ⟨i, (keep i).symm⟩

/-- Use the actual lower samples in the selected slots, leaving
every extra input at its calibrated reference value. -/
def comparisonPoint (a : ℕ) :=
  fill R.ordinary R.free (E.anchors.point a) (D.anchors.point (R.clock a))

theorem comparison_selected (a : ℕ) :
    R.input (R.comparisonPoint a) = D.anchors.point (R.clock a) :=
  select_fill R.ordinary.injective R.free.injective _ _

theorem comparison_other (a : ℕ) (i : Fin (E.n+E.k))
    (fresh : i ∉ range (selectIndex R.ordinary R.free)) :
    R.comparisonPoint a i = E.anchors.point a i := by
  classical
  unfold comparisonPoint fill
  split
  · exact (fresh (by assumption)).elim
  · rfl

theorem comparison_near : E.NearSamples id R.comparisonPoint := by
  intro ε pos
  filter_upwards [R.maps.near_samples ε pos] with a on
  refine ⟨mem_ball.mpr ((dist_pi_lt_iff pos).mpr ?_), fun j => ?_⟩
  · intro l
    by_cases h : l ∈ range (selectIndex R.ordinary R.free)
    · obtain ⟨i, rfl⟩ := h
      change dist (R.input (R.comparisonPoint a) i) (R.input (E.anchors.point a) i) < ε
      rw [R.comparison_selected, dist_comm]
      exact (dist_le_pi_dist _ _ i).trans_lt (mem_ball.mp on.1)
    · rw [R.comparison_other _ _ h]
      exact (dist_self _).trans_lt pos
  · obtain ⟨i, eq⟩ := R.frozen_covered j
    rw [id_eq, ← eq, ← select_free R.ordinary R.free (R.comparisonPoint a) (D.oldFree i),
      ← select_free R.ordinary R.free (E.anchors.point a) (D.oldFree i)]
    exact (congrFun (R.comparison_selected a) _).trans (on.2 i).symm

theorem comparison_limit : Tendsto R.comparisonPoint atTop E.sourceFilter :=
  R.comparison_near.tendsto_source strictMono_id

#print axioms frozen_indices
#print axioms frozen_covered
#print axioms comparison_selected
#print axioms comparison_other
#print axioms comparison_near
#print axioms comparison_limit

end Hilbert16.CleanRoom.Route.ScheduledReplayPair
