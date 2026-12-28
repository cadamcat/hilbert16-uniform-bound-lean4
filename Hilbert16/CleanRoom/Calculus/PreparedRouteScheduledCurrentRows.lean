import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBackgroundProjection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitialInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitialProjection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWeights
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebasedGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebasedRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The inserted background germs at the promoted inputs -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledPromotionReplay

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers Hilbert16.Retest
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open private ScheduledRebasedRows.free_of_same_shape from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebasedGerms
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  (R : ScheduledPromotionReplay E O w)

theorem added_count : R.extension.ordinaryCount - r ≤ R.result.n := by
  rw [R.size]
  exact Nat.le_add_right _ _

/-- The newly added ordinary inputs are placed first. -/
def newInputs : Space (R.result.n + R.result.k) →L[ℝ] Space (R.extension.ordinaryCount - r) :=
  coordinateSelector (fun j => Fin.castAdd R.result.k (Fin.castLE R.added_count j))

theorem newInputs_anchor (a : ℕ) :
    R.newInputs (R.result.anchors.point a) =
      FloorPlan.additions R.extension (R.extension.flag.ordinary (R.selected a)) := by
  funext j
  exact R.addedOrdinary a (Fin.castLE R.added_count j)
    (Fin.castLE (Nat.sub_le R.extension.ordinaryCount r) j) rfl j.isLt

/-- On the retested product all new dependent rows are still functions
of just the newly added ordinary block, with the germs chosen by the
numerical promotion at its current backgrounds.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–155,233–239`. -/
theorem current_row (uncut : E.NoCut) (prior : ScheduledRebasedStart R.extension R.result)
    (i : Fin R.extension.scaleCount) (fresh : i ∉ range R.extension.oldNode)
    (dep : i ∉ range R.extension.signature.freeNode) :
    ∃ h : Space (R.extension.ordinaryCount - r) → ℝ, AnalyticAt ℝ h 0 ∧
      (∀ᶠ u in 𝓝 R.extension.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ R.extension.flag.chart →
        R.extension.flag.backgroundValue i (Fin.append u z) = h (FloorPlan.additions R.extension u)) ∧
      (∀ᶠ a in atTop, R.extension.flag.sequence.background (R.selected a) i =
        h (R.newInputs (R.result.anchors.point a))) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in atTop, ∀ x ∈ R.result.sourceBall δ a,
        (fun y => R.result.field.core.realBackgroundFunction y (R.scaleIndex i)) =ᶠ[𝓝 x] h ∘ R.newInputs := by
  obtain ⟨U, g, C, flag, expr, test, legal, served, start, rows⟩ := prior
  have good := R.history.noCut uncut
  have proj := R.result.chain.initial_input R.graph good R.history.fixesFirst
  change Nonempty (R.result.InitialProjection R.result.chain.initial (R.result.n - E.n)) at proj
  rw [start] at proj
  obtain ⟨J⟩ := proj
  let j := Fin.cast rows.scales.symm i
  have dep' := ScheduledRebasedRows.free_of_same_shape rows.scales rows.frees rows.signature (j := j) rfl dep
  have added : Refinement.Added U test.field.core := test.tested.2.2.property.2.2.2.1.2
  obtain ⟨h, an, chart, samples, values⟩ := rows.row_germ added i j fresh dep rfl
  refine ⟨h, an, chart, ?_, ?_⟩
  · filter_upwards [R.grows.tendsto_atTop.eventually samples] with a ha
    rw [R.newInputs_anchor]
    exact ha
  have small := J.pullback_germ good values
  obtain ⟨δ, hδ, room⟩ := small
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [room] with a here x hx
  filter_upwards [here x hx] with y data
  have read := J.background (R.scale_count.trans rows.scales.symm)
    (R.free_count.trans rows.frees.symm) (R.signature.trans rows.signature.symm)
    y data.1 (R.scaleIndex i) j rfl dep'
  have head : rows.front (packetOrdinaryInput (J.input y)) = R.newInputs y := by
    funext t
    have size := R.size
    exact (J.passive y (Fin.castLE R.added_count t) (Fin.castLE rows.size t) rfl
      (by change t.val < R.result.n - E.n; omega)).symm
  exact read.trans ((data.2 (J.input y) (J.inside data.1) rfl).trans (congrArg h head))

#print axioms newInputs_anchor
#print axioms current_row

end Hilbert16.CleanRoom.Route.ScheduledPromotionReplay
