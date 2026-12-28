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
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRoutePromotionRoot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebasedRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The signed expansion of an ordinary coordinate at current backgrounds -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers Hilbert16.Retest
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {w : ℕ → ℝ}

/-- Once the selected initial test is known, the same class of
retests is available after every later graph with that initial test.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–239,387–400`. -/
theorem ScheduledRootRecords.current_retest_rebased {recipe : RootCertificate.Recipe P A}
    (records : ScheduledRootRecords recipe) (uniform : UniformRootLaws P.core) (positive : P.Positive)
    (laws : ScheduledPreparedRouteLaws (recipe.certificate uniform))
    {a d e : ℕ} {G : FlagSignature a d} {O : OrdinaryFlag G e} {S : FlagSaturation O}
    {D : ScheduledPreparedEndpoint (recipe.certificate uniform)}
    (prior : ScheduledRebasedStart S D) (graph : D.GraphRecipe) (uncut : D.NoCut) :
    ScheduledCurrentRetest D := by
  obtain ⟨U, g, C, flag, expr, test, legal, served, start, _⟩ := prior
  obtain ⟨Tag, m', k', n', d', F', b', Y, B, free, H⟩ := D
  have sig := H.initial_signature
  change H.initial = scheduledRetestedStart test legal served at start
  rw [start] at sig
  obtain ⟨scale, count, shape, names⟩ := sig
  change U.scaleCount = m' at scale
  change U.freeCount = k' at count
  subst m' k'
  change HEq U.signature F' at shape
  change HEq g free at names
  cases eq_of_heq shape
  cases eq_of_heq names
  exact records.current_retest_nested uniform positive test legal served laws H start graph uncut

/-- Select the expansion at the current packet before replaying the
graph. The numerical expansion and the retained scales are then on
the same physical indices even when earlier free residuals moved.
Source: `05-elimination.tex:103–155,233–239,387–400`. -/
theorem ScheduledCurrentRetest.promote (h : ScheduledCurrentRetest E)
    (w : ℕ → ℝ) (zero : Tendsto w atTop (𝓝 0)) (ne : ∀ᶠ a in atTop, w a ≠ 0) :
    ∃ R : ScheduledPromotionReplay E (packetOrdinaryFlag E.field.core E.anchors) w,
      R.clock = R.extension.subsequence ∧ R.RetainedScales ∧ ScheduledRebasedStart R.extension R.result := by
  obtain ⟨Q, balance, ⟨residual⟩⟩ :=
    prepared_chain_root_promotion_exists (P := E.field) (A := E.anchors) id strictMono_id w zero ne
  obtain ⟨W⟩ := h Q.extension Q.free Q.eligible
  obtain ⟨scales, frees, shape⟩ := W.start.signature
  have dim := W.size
  have more : E.n ≤ Q.extension.ordinaryCount := by
    simpa using Fintype.card_le_of_injective Q.extension.retainedOrdinary Q.extension.retainedOrdinary.injective
  let R : ScheduledPromotionReplay E (packetOrdinaryFlag E.field.core E.anchors) w :=
    ⟨Q.extension, Q.free, Q.eligible, Q.exponent, Q.constant, Q.remainder, residual, Q.exponent_pos,
      Q.sign, Q.extension.subsequence, Q.extension.strictMono,
      fun a => (congrArg w (congrFun Q.original_indices a)).trans (Q.signed a),
      W.result, W.paired, W.selected, W.strict, W.graph, W.fixed, W.history, W.samples,
      W.nodes, W.frees, scales, frees, shape, by omega, by omega, W.addedOrdinary, W.addedFree⟩
  exact ⟨R, rfl, fun a i => ScheduledPromotionReplay.anchor_scale E.field E.anchors _ i, W.start⟩

#print axioms ScheduledRootRecords.current_retest_rebased
#print axioms ScheduledCurrentRetest.promote

end Hilbert16.CleanRoom.Route
