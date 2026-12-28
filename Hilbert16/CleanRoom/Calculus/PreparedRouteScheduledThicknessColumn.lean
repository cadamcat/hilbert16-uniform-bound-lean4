import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleInstances
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleValues
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # The extra column on a first-order thickness graph -/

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

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} (U : ScheduledThicknessOpening D w ν 0)

/-- At fixed physical inputs the old transverse reading is
stationary. The parameter derivative in the new graph is
bounded by the size of the parameter divided by the width.
Source: `05-elimination.tex:710–729,936–968`. -/
theorem derivative_bound (formation : ScheduledPreparedFormationOn source) (old : D.NoCut)
    (pos : 0 < ν) :
    let E := U.retest.result
    let W := E.field.monomial (raiseExponent U.retest.paired.node ν)
    ∀ᶠ x in E.sourceFilter, ∀ v : Space (E.n+E.k),
      ‖U.retest.paired.project v‖ ≤ 1 →
      fderiv ℝ (ScheduledRatio.amplitude E (raiseExponent U.retest.paired.node ν)
        (fun t => 0 + t U.axis)) x v = 0 →
      |v (Fin.castAdd E.k U.axis)| ≤ |x (Fin.castAdd E.k U.axis)| / W x := by
  intro E W
  let g := U.retest.paired
  let j := Fin.castAdd E.k U.axis
  let L : Space (E.n+E.k) →L[ℝ] ℝ := .proj j
  have good := U.retest.history.noCut old
  have mono := D.affineWidth_analytic ν 0 0
  rw [ScheduledPreparedEndpoint.affineWidth_zero] at mono
  have small := (old.monomial_decay formation pos).2.norm
  rw [norm_zero] at small
  have on := (g.project_source U.retest.history.1).eventually (small.eventually (ge_mem_nhds one_pos))
  filter_upwards [g.source_readings U.retest.history.1 old good, on] with x reads bound v unit stationary
  have same : W =ᶠ[𝓝 x] D.field.monomial ν ∘ g.project := reads.mono fun _ h => h.monomial ν
  have smooth := (mono _ reads.self_of_nhds.original).differentiableAt
  have cost : ‖fderiv ℝ W x v‖ ≤ 1 := by
    erw [g.project_eq] at same smooth bound unit
    rw [same.fderiv_eq, fderiv_comp _ smooth (ContinuousLinearMap.differentiableAt _),
      ContinuousLinearMap.fderiv, comp_apply]
    exact ((ContinuousLinearMap.le_of_opNorm_le _ bound _).trans_eq (one_mul _)).trans unit
  have diff : DifferentiableAt ℝ W x :=
    (smooth.comp x (g.project_analytic x).differentiableAt).congr_of_eventuallyEq same
  have formula := (L.hasFDerivAt.const_add (0:ℝ)).mul diff.hasFDerivAt
  have eq : fderiv ℝ (ScheduledRatio.amplitude E (raiseExponent g.node ν)
      (fun t => 0 + t U.axis)) x = _ := formula.fderiv
  rw [eq] at stationary
  simp only [add_apply, smul_apply, smul_eq_mul, zero_add] at stationary
  change L x * fderiv ℝ W x v + W x * L v = 0 at stationary
  have h : W x * L v = -(L x * fderiv ℝ W x v) := by linarith only [stationary]
  have wp : 0 < W x := Real.exp_pos _
  change |L v| ≤ |L x| / W x
  rw [le_div_iff₀ wp, mul_comm, ← abs_of_pos wp, ← abs_mul, h, abs_neg, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) cost


#print axioms derivative_bound

end Hilbert16.CleanRoom.Route.ScheduledThicknessOpening
