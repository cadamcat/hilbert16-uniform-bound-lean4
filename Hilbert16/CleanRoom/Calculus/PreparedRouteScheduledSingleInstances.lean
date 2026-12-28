import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRatios
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleSlope
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessRead
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthGraph
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Conditioning of the two first-order substitutions -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest Hilbert16.OneRateLayers

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {c : ℝ} {q : ℕ}

namespace ScheduledThicknessOpening

variable (U : ScheduledThicknessOpening D w ν c)

def ratioGraph : ScheduledRatioGraph U.retest.result (U.retest.paired.slot w)
    (raiseExponent U.retest.paired.node ν) (fun x => c + x U.axis) :=
  let G := U.solved
  ⟨G.result, G.chart, G.anchors, G.graph, G.initial, G.index, G.hit, G.fixed, G.uncut,
    G.size, G.count, G.scale, G.node, G.free, G.ordinary, G.slot, G.name, G.root, G.reads,
    G.position, G.plain, G.equation⟩

/-- A thickness change costs precisely one inverse power of
the prescribed width, even on a slice fixing all old free entries.
Source: `05-elimination.tex:636–658,710–729`. -/
theorem inverse (formation : ScheduledPreparedFormationOn source) (uncut : D.NoCut)
    (positive : 0 < ν) (z : Fin D.n) (last : z.val+1 = D.n) (B : ScheduledRatioGraph.Slice D z q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in U.solved.result.sourceFilter,
      let L := U.ratioGraph.jacobian U.retest.paired z B x
      L.IsInvertible ∧ ‖L.inverse‖ ≤ C * (U.solved.result.field.monomial U.exponent x)⁻¹ := by
  have good := U.retest.history.noCut uncut
  have strict := raiseExponent_strictMono U.retest.paired.node positive
  change raiseExponentAdd U.retest.paired.node 0 < _ at strict
  rw [map_zero] at strict
  have balance : U.retest.result.n+U.retest.result.k = D.n+D.k+1 := by
    rw [U.size, U.inputs]
    omega
  have direct := ScheduledRatioGraph.slope_direct U.retest.paired U.ratioGraph U.retest.history.1
    uncut good U.fresh_direction (c := 1) (by
      filter_upwards [U.parameter_derivative uncut] with x hx
      rw [one_mul, hx]
      exact le_abs_self _)
  obtain ⟨C, hC, bound⟩ := U.ratioGraph.inverse_estimate U.retest.paired z B U.retest.history.2.1
    last balance U.fresh_direction (.thickness c U.axis) formation good strict one_pos direct
  refine ⟨C, hC, ?_⟩
  filter_upwards [(U.uncut uncut).source_inside, bound] with x hx h
  exact ⟨h.1, h.2.trans_eq (congrArg (fun w : ℝ => C * w⁻¹) (U.width x hx).symm)⟩

#print axioms inverse

end ScheduledThicknessOpening

namespace ScheduledPromotionReplay.Calibrated.Solution

variable {l : ℕ} {O : OrdinaryFlag D.F l} {values : ℕ → ℝ}
  {R : ScheduledPromotionReplay D O values} {U : R.Calibrated} (G : U.Solution w)

def ratioGraph : ScheduledRatioGraph R.result (R.paired.slot w) R.actualExponent U.factor :=
  ⟨G.result, G.chart, G.anchors, G.graph, G.initial, G.index, G.hit, G.fixed, G.uncut,
    G.size, G.count, G.scale, G.node, G.free, G.ordinary, G.slot, G.name, G.root, G.reads,
    G.position, G.plain, fun x hx => (G.equation x hx).trans (by unfold factor; ring)⟩

theorem width (x : Space (G.result.n + G.result.k)) (hx : x ∈ G.result.field.core.realDomain) :
    G.result.field.monomial G.exponent x = R.result.field.monomial R.actualExponent (G.chart.map x) := by
  simp only [RealPacketField.monomial, exponent, raiseExponent, exponentCoordinates_ofCoordinates,
    extendScaleCoefficient_sum]
  exact congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun j _ =>
    congrArg (exponentCoordinates R.result.m R.actualExponent j * ·) (G.chart.current_scale x hx j))

/-- The selected promotion has a power-bounded inverse for
the same physical square in both residual cases.
Source: `05-elimination.tex:103–183,627–635,710–729`. -/
theorem inverse (formation : ScheduledPreparedFormationOn source) (uncut : D.NoCut)
    (prior : ScheduledRebasedStart R.extension R.result)
    (z : Fin D.n) (last : z.val+1 = D.n) (B : ScheduledRatioGraph.Slice D z q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in G.result.sourceFilter,
      let L := G.ratioGraph.jacobian R.paired z B x
      L.IsInvertible ∧ ‖L.inverse‖ ≤ C * (G.result.field.monomial G.exponent x)⁻¹ := by
  obtain ⟨ξ, replace⟩ := R.replacement
  have good := R.history.noCut uncut
  obtain ⟨c, hc, d⟩ := U.parameter_derivative replace uncut prior
  have direct := ScheduledRatioGraph.slope_direct R.paired G.ratioGraph R.history.1 uncut good replace.fresh d
  obtain ⟨C, hC, bound⟩ := G.ratioGraph.inverse_estimate R.paired z B R.history.2.1 last R.balance
    replace.fresh (.promotion (lateralSign R.sign) R.constant U.weights)
    formation good R.actualExponent_positive hc direct
  refine ⟨C, hC, ?_⟩
  filter_upwards [(G.uncut good).source_inside, bound] with x hx h
  exact ⟨h.1, h.2.trans_eq (congrArg (fun w : ℝ => C * w⁻¹) (G.width x hx).symm)⟩

#print axioms width
#print axioms inverse

end ScheduledPromotionReplay.Calibrated.Solution


end Hilbert16.CleanRoom.Route
