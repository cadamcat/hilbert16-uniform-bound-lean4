import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleInstances
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleSlope
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleValues
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessPull
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessRead
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # Size of the new parameter variation at the physical hit -/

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

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest ContinuousLinearMap

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {M : ℕ}
    (U : ScheduledThicknessOpening D w ((M+1) • ν) 0)

def added : Fin (U.retest.result.n+U.retest.result.k) := Fin.castAdd U.retest.result.k U.axis

theorem stationary (old : D.NoCut) :
    ∀ᶠ a in atTop, ∀ d, fderiv ℝ (D.slots w).value (D.anchors.point (U.selected a))
        (U.retest.paired.project (U.pushed a d)) = 0 →
      let E := U.retest.result
      fderiv ℝ (ScheduledRatio.amplitude E (raiseExponent U.retest.paired.node ((M+1) • ν))
        (fun t => 0 + t U.axis)) (U.solved.chart.map (U.image a)) (U.pushed a d) = 0 := by
  let G := U.ratioGraph
  let p := U.retest.paired
  have good := U.retest.history.noCut old
  have send := (G.inputs good).comp (G.result.near_self.tendsto_source strictMono_id)
  filter_upwards [send.eventually (p.source_readings U.retest.history.1 old good)] with a read d eq
  have atPoint := read.self_of_nhds
  let y := U.solved.chart.map (U.image a)
  have germ : (U.retest.result.slots (p.slot w)).value =ᶠ[𝓝 y] (D.slots w).value ∘ p.project :=
    read.mono fun _ h => h.value w
  have f : DifferentiableAt ℝ (D.slots w).value (p.project y) :=
    ((D.slots w).analytic _ ((D.chain.rawReady.2.2.2 w).symm.subset atPoint.original)).differentiableAt
  have slope := G.slope_zero (.thickness 0 U.axis) (G.result.anchors.admissible a) d
  rw [ScheduledRatioGraph.slope, sub_apply, sub_eq_zero] at slope
  refine slope.symm.trans ?_
  change fderiv ℝ (U.retest.result.slots (p.slot w)).value y (U.pushed a d) = 0
  have hit : p.project y = D.anchors.point (U.selected a) := U.hit a
  change fderiv ℝ (D.slots w).value _ (p.project (U.pushed a d)) = 0 at eq
  rw [p.project_eq] at f germ hit eq
  rw [germ.fderiv_eq, fderiv_comp _ f (ContinuousLinearMap.differentiableAt _),
    ContinuousLinearMap.fderiv, comp_apply, hit]
  exact eq

theorem added_value (a : ℕ) :
    U.solved.chart.map (U.image a) U.added = scheduledSamples D w (U.selected a) /
      D.field.monomial ν (D.anchors.point (U.selected a)) ^ (M+1) := by
  rw [U.input_sample]
  have eq := U.calibration (U.solved.chart.subsequence a)
  rw [zero_add, scheduled_monomial_power] at eq
  exact eq

/-- Two powers of the inverse thickness suffice to bound the
variation of the extra coordinate. The transverse sample is
negligible relative to every fixed power of the floor.
Source: `05-elimination.tex:710–729,936–968`. -/
theorem added_response (formation : ScheduledPreparedFormationOn source) (old : D.NoCut)
    (pos : 0 < ν) :
    ∀ᶠ a in atTop, ∀ d, ‖U.retest.paired.project (U.pushed a d)‖ ≤ 1 →
      fderiv ℝ (D.slots w).value (D.anchors.point (U.selected a))
        (U.retest.paired.project (U.pushed a d)) = 0 →
      |U.pushed a d U.added| ≤ |scheduledSamples D w (U.selected a)| /
        (D.field.monomial ν (D.anchors.point (U.selected a)) ^ (M+1)) ^ 2 := by
  have good := U.retest.history.noCut old
  have send := (U.ratioGraph.inputs good).comp (U.solved.result.near_self.tendsto_source strictMono_id)
  have on := U.derivative_bound formation old (scheduled_positive_power (D := D) pos M)
  filter_upwards [send.eventually on, U.stationary old] with a ha test d unit eq
  refine (ha _ unit (test d eq)).trans_eq ?_
  have positive : 0 < D.field.monomial ν (D.anchors.point (U.selected a)) := Real.exp_pos _
  have width := (U.width _ (U.solved.result.anchors.admissible a)).symm.trans (U.sample_power a)
  change |U.solved.chart.map (U.image a) U.added| /
    U.retest.result.field.monomial (raiseExponent U.retest.paired.node ((M+1) • ν))
      (U.solved.chart.map (U.solved.result.anchors.point a)) = _
  rw [U.added_value, width, abs_div, abs_of_pos (pow_pos positive _), ← div_mul_eq_div_div, sq]


#print axioms stationary
#print axioms added_value
#print axioms added_response

end Hilbert16.CleanRoom.Route.ScheduledThicknessOpening
