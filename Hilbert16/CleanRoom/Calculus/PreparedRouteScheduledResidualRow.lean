import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWeights
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.CleanRoom.Tools.PrimitiveOrdinaryRebase
/-! # The real affine rows at a residual direction -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledPromotionReplay

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  (R : ScheduledPromotionReplay E O w)

/-- Read the added ordinary arguments at the present inputs and
hold the other ordinary arguments at their limiting values. -/
def rowInput (x : Space (R.result.n + R.result.k)) (i : Fin R.extension.ordinaryCount) : ℝ :=
  if h : i.val < R.extension.ordinaryCount - r then
    x (Fin.castAdd R.result.k (Fin.castLE R.added_count ⟨i.val, h⟩))
  else R.extension.flag.ordinaryLimit i

theorem rowInput_continuous : Continuous R.rowInput := by
  apply continuous_pi
  intro i
  by_cases h : i.val < R.extension.ordinaryCount - r
  · simp only [rowInput, dite_eq_left h]
    exact continuous_apply _
  · simp only [rowInput, dite_eq_right h]
    exact continuous_const

theorem rowInput_additions (x : Space (R.result.n + R.result.k)) :
    FloorPlan.additions R.extension (R.rowInput x) = R.newInputs x := by
  funext t
  rw [FloorPlan.additions_apply, rowInput, dite_eq_left (show
    (Fin.castLE (Nat.sub_le R.extension.ordinaryCount r) t).val < R.extension.ordinaryCount - r from t.isLt)]
  rfl

theorem rowInput_tendsto :
    Tendsto R.rowInput R.result.sourceFilter (𝓝 R.extension.flag.ordinaryLimit) := by
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases h : i.val < R.extension.ordinaryCount - r
  · let j := Fin.castLE R.added_count ⟨i.val, h⟩
    have old : i ∉ range R.extension.retainedOrdinary := by
      rintro ⟨l, rfl⟩
      rw [R.eligible.2.2.1] at h
      omega
    have fresh := R.history.2.1.fresh (i := j) (by
      change i.val < R.result.n - E.n
      rw [R.size, Nat.add_sub_cancel]
      exact h)
    have limit := tendsto_pi_nhds.mp R.result.source_ordinary j
    rw [R.history.2.1.2 j fresh] at limit
    rw [R.eligible.2.2.2.1 i old]
    exact limit.congr fun x => (dite_eq_left h).symm
  · simp only [rowInput, dite_eq_right h]
    exact tendsto_const_nhds

/-- Identify the actual background with any analytic model of the
inserted row on the expansion flag. This uses equality on the open
flag chart before evaluating at the current arguments.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–155`. -/
theorem current_row_model (uncut : E.NoCut) (prior : ScheduledRebasedStart R.extension R.result)
    (i : Fin R.extension.scaleCount) (fresh : i ∉ range R.extension.oldNode)
    (dep : i ∉ range R.extension.signature.freeNode)
    {g : Space R.extension.ordinaryCount → ℝ} (an : AnalyticAt ℝ g R.extension.flag.ordinaryLimit)
    (model : ∀ u z, R.extension.flag.backgroundValue i (Fin.append u z) = g u) :
    ∀ᶠ x in R.result.sourceFilter,
      (fun y => R.result.field.core.realBackgroundFunction y (R.scaleIndex i)) =ᶠ[𝓝 x] g ∘ R.rowInput := by
  obtain ⟨h, analytic, chart, _, room⟩ := R.current_row uncut prior i fresh dep
  have zero : FloorPlan.additions R.extension R.extension.flag.ordinaryLimit = 0 :=
    tendsto_nhds_unique (((FloorPlan.additions R.extension).continuous.tendsto _).comp
      R.extension.flag.ordinary_converges)
      (FloorPlan.additions_converge R.extension R.eligible.2.2.1 R.eligible.2.2.2.1)
  have same : h ∘ FloorPlan.additions R.extension =ᶠ[𝓝 R.extension.flag.ordinaryLimit] g := by
    have atBase : AnalyticAt ℝ h (FloorPlan.additions R.extension R.extension.flag.ordinaryLimit) := by
      rwa [zero]
    apply FloorPlan.germ_of_flag R.extension.flag (atBase.comp ((FloorPlan.additions R.extension).analyticAt _)) an
    filter_upwards [chart] with u hu z hz
    exact (hu z hz).symm.trans (model u z)
  filter_upwards [R.result.source_eventually.mpr room,
    R.rowInput_tendsto.eventually same.eventually_nhds] with x actual eq
  refine actual.trans ?_
  filter_upwards [(R.rowInput_continuous.tendsto x).eventually eq] with y hy
  change h (FloorPlan.additions R.extension (R.rowInput y)) = g (R.rowInput y) at hy
  rw [R.rowInput_additions] at hy
  exact hy

#print axioms rowInput_tendsto
#print axioms current_row_model

end Hilbert16.CleanRoom.Route.ScheduledPromotionReplay
