import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWeights
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebasedRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestReselection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedCopy
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Exact calibration of a promotion after previous corrections -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers Hilbert16.Retest
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}

theorem ScheduledRebasedStart.of_initial {D Y : ScheduledPreparedEndpoint source}
    {S : FlagSaturation O} (prior : ScheduledRebasedStart S D) (same : Y.chain.initial = D.chain.initial) :
    ScheduledRebasedStart S Y := by
  obtain ⟨U, g, C, flag, expr, test, legal, served, start, rows⟩ := prior
  exact ⟨U, g, C, flag, expr, test, legal, served, same.trans start, rows⟩

/-- Move the selection of a common calibrated tail to the initial
test. All old projected inputs and every additional coordinate are
retained on the same resulting sequence.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–155,233–239`. -/
theorem ScheduledPromotionReplay.select_calibrated (R : ScheduledPromotionReplay E O w)
    (graph : E.GraphRecipe) (clock : R.clock = R.extension.subsequence) (old : R.RetainedScales)
    (prior : ScheduledRebasedStart R.extension R.result)
    (eq : ∀ᶠ a in atTop, ∀ i, R.result.field.scale (R.result.anchors.point a) (R.scaleIndex i) =
      R.extension.flag.sequence.scale (R.selected a) i) :
    ∃ Q : ScheduledPromotionReplay E O w, Q.clock = Q.extension.subsequence ∧
      ScheduledRebasedStart Q.extension Q.result ∧
      (∀ a i, Q.result.field.scale (Q.result.anchors.point a) (Q.scaleIndex i) =
        Q.extension.flag.sequence.scale (Q.selected a) i) ∧ Nonempty Q.Calibrated := by
  obtain ⟨N, late⟩ := eventually_atTop.mp eq
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  obtain ⟨C, J, chart, points, indices, init, fixed, whole⟩ :=
    R.paired.chronological_reselect R.history ScheduledPreparedRetention.stable_leading ht
  let p := R.paired.selectedCopy J chart
  have hits : p.ExactSamples (R.clock ∘ R.selected ∘ t) := by
    refine ⟨fun a => ?_, fun a => (congrFun indices a).trans (R.samples.clock (t a)), fun a => ?_⟩
    · change R.paired.project (C.point a) = _
      rw [points]
      exact R.samples.hit (t a)
    · change p.AtPoint (C.point a)
      rw [points]
      have h := R.samples.read (t a)
      refine ⟨h.target, h.original, ?_, h.scale, h.value⟩
      change J.rootMap.map _ = _
      rw [chart]
      exact h.map
  have ord (a : ℕ) (i : Fin R.result.n) (j : Fin R.extension.ordinaryCount)
      (same : i.val = j.val) (fresh : i.val < R.extension.ordinaryCount - r) :
      C.point a (Fin.castAdd R.result.k i) = R.extension.flag.ordinary (R.selected (t a)) j := by
    rw [points]
    exact R.addedOrdinary (t a) i j same fresh
  have free (a : ℕ) (i : Fin R.result.k) (j : Fin R.extension.freeCount)
      (same : i.val = j.val) (fresh : i ∉ range R.paired.free) :
      C.point a (Fin.natAdd R.result.n i) =
        R.extension.flag.sequence.scale (R.selected (t a)) (R.extension.signature.freeNode j) := by
    rw [points]
    exact R.addedFree (t a) i j same fresh
  let Q : ScheduledPromotionReplay E O w :=
    ⟨R.extension, R.free, R.eligible, R.exponent, R.constant, R.remainder, R.residual,
      R.strict_order, R.sign, R.clock, R.strict, R.signed, J.endpoint, p, R.selected ∘ t, R.grows.comp ht,
      whole.graphRecipe graph, fun h => fixed id
          (R.result.chain.fixedFreeAlong_comp (v := id) (t := t) (R.fixed h) ht),
      whole, hits, R.nodes, R.frees, R.scale_count, R.free_count, R.signature, R.size, R.balance, ord, free⟩
  have all (a : ℕ) (i : Fin Q.extension.scaleCount) :
      Q.result.field.scale (Q.result.anchors.point a) (Q.scaleIndex i) =
        Q.extension.flag.sequence.scale (Q.selected a) i := by
    change R.result.field.scale (C.point a) (R.scaleIndex i) = _
    rw [points]
    exact late (t a) (Nat.le_add_left _ _) i
  exact ⟨Q, clock, prior.of_initial init, all,
    Q.calibrated (fun a => old (t a)) (fun a i _ _ _ => all a i)⟩

/-- At the current physical inputs the signed strict monomial and its
bounded remainder recover the selected values exactly. -/
theorem ScheduledCurrentRetest.calibrate (h : ScheduledCurrentRetest E)
    (graph : E.GraphRecipe) (uncut : E.NoCut)
    (w : ℕ → ℝ) (zero : Tendsto w atTop (𝓝 0)) (ne : ∀ᶠ a in atTop, w a ≠ 0) :
    ∃ R : ScheduledPromotionReplay E (packetOrdinaryFlag E.field.core E.anchors) w,
      R.clock = R.extension.subsequence ∧ ScheduledRebasedStart R.extension R.result ∧
      (∀ a i, R.result.field.scale (R.result.anchors.point a) (R.scaleIndex i) =
        R.extension.flag.sequence.scale (R.selected a) i) ∧ Nonempty R.Calibrated := by
  obtain ⟨R, clock, old, prior⟩ := h.promote w zero ne
  exact R.select_calibrated graph clock old prior (R.current_scales uncut old prior)

#print axioms ScheduledPromotionReplay.select_calibrated
#print axioms ScheduledCurrentRetest.calibrate

end Hilbert16.CleanRoom.Route
