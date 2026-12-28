import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessRead
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The field tolerance on the first-order thickness graph -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledThicknessOpening

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {M : ℕ}
  (U : ScheduledThicknessOpening D w ((M+1) • ν) 0)

def baseExponent (U : ScheduledThicknessOpening D w ((M+1) • ν) 0) :=
  raiseExponent U.solved.chart.oldNode (raiseExponent U.retest.paired.node ν)

theorem base_pos (positive : 0 < ν) : 0 < U.baseExponent := by
  have pos := raiseExponent_strictMono U.retest.paired.node positive
  change raiseExponentAdd U.retest.paired.node 0 < _ at pos
  rw [map_zero] at pos
  have h := raiseExponent_strictMono U.solved.chart.oldNode pos
  change raiseExponentAdd U.solved.chart.oldNode 0 < U.baseExponent at h
  rwa [map_zero] at h

theorem exponent_eq : U.exponent = (M+1) • U.baseExponent := by
  let f := raiseExponentAdd U.solved.chart.oldNode
  let g := raiseExponentAdd U.retest.paired.node
  change f (g ((M+1) • ν)) = (M+1) • f (g ν)
  rw [map_nsmul, map_nsmul]

theorem width_power (x : Space (U.solved.result.n+U.solved.result.k)) :
    U.solved.result.field.monomial U.exponent x =
      U.solved.result.field.monomial U.baseExponent x ^ (M+1) := by
  rw [U.exponent_eq, scheduled_monomial_power]

/-- The extra power absorbs both the bounded coordinate and
a fixed bounded unit with positive limit in the realization.
The estimate holds on an ordinary neighborhood.
Source: `05-elimination.tex:636–658,710–729,870–898`. -/
theorem first_small (formation : ScheduledPreparedFormationOn source)
    (uncut : D.NoCut) (positive : 0 < ν) (transverse : ScheduledTransverse D w)
    {u : Space (U.solved.result.n+U.solved.result.k) → ℝ} {a : ℝ} (pos : 0 < a)
    (limit : Tendsto u U.solved.result.sourceFilter (𝓝 a)) :
    ∀ᶠ x in U.solved.result.sourceFilter,
      |(U.solved.result.slots (U.solved.slot (U.retest.paired.slot w))).value x| ≤
        (u x * U.solved.result.field.monomial U.baseExponent x)^M := by
  obtain ⟨j, _, eq⟩ := U.parameter transverse
  have small := ((U.uncut uncut).monomial_decay formation (U.base_pos positive)).1
  have bounded := (tendsto_pi_nhds.mp U.solved.result.source_ordinary j).abs.mul small
  rw [mul_zero] at bounded
  have low := (limit.pow M).eventually (le_mem_nhds (half_lt_self (pow_pos pos M)))
  have high := bounded.eventually (ge_mem_nhds (half_pos (pow_pos pos M)))
  filter_upwards [(U.uncut uncut).source_inside, high, low] with x hx h h'
  have hm : 0 < U.solved.result.field.monomial U.baseExponent x := Real.exp_pos _
  rw [eq x hx, zero_add, U.width_power, abs_mul, abs_of_pos (pow_pos hm _), pow_succ, mul_pow,
    mul_comm (_ ^ M) _, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.trans h') (pow_pos hm _).le

#print axioms base_pos
#print axioms exponent_eq
#print axioms width_power
#print axioms first_small

end Hilbert16.CleanRoom.Route.ScheduledThicknessOpening
