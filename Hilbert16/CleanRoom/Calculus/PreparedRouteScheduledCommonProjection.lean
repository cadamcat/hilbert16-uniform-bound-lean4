import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonCoordinates
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonPull
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitialInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledProjectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWeights
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthProjection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Copying a promotion at the corresponding earlier equation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledSameChart

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

private theorem fixed_correction {l : ℕ} (X : D.Correction)
    (held : ScheduledPreparedPosition.AllSteps D.path (Instruction.FixesFirst l)) :
    ScheduledPreparedPosition.AllSteps X.result.path (Instruction.FixesFirst l) := by
  simp only [ScheduledPreparedEndpoint.Correction.result, ScheduledPreparedEndpoint.adjustCoordinates,
    ScheduledPreparedEndpoint.selectAnchors, ScheduledPreparedEndpoint.path,
    ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
  exact ⟨⟨held, True.intro⟩, True.intro⟩

variable {Z : E.Correction} {w : ℕ → ℝ}
    (R : ScheduledPromotionReplay Z.result (packetOrdinaryFlag Z.result.field.core Z.result.anchors) w)
    (U : ScheduledSameChart R.result D)
    {r : ScheduledPreparedRetention E D} {s : ℕ → ℕ}
    {compare : ScheduledPreparedRetention.SlotComparison source}

set_option maxHeartbeats 1000000 in
/-- Evaluate the signed width of the physical reference on the
other copy of its earlier equation. The changes of reference
take place before obtaining the scale identity.
Source: `05-elimination.tex:103–155,233–239,836–849`. -/
theorem projection (prior : ScheduledRebasedStart R.extension R.result)
    (old : E.NoCut) (graph : D.GraphRecipe) (whole : r.Chronological s compare)
    (same : R.paired.sameInsertion r)
    (Y : D.Correction) {t : ℕ → ℕ} (ht : StrictMono t)
    (align : ∀ a, U.input (Y.result.anchors.point a) = R.result.anchors.point (t a)) :
    ∃ B : ScheduledWidthProjection R.result Y.result,
      (∀ i, (B.node i).val = i.val) ∧ (∀ i, (B.ordinary i).val = i.val) ∧
      (∀ i, (B.free i).val = i.val) ∧ B.input = U.input ∧ B.entry = U.position := by
  let L := R.extension.ordinaryCount - Z.result.n
  have left : R.result.n - Z.result.n = L := by rw [R.size, Nat.add_sub_cancel]
  have right : D.n - E.n = L := same.2.2.2.trans left
  have size : L ≤ R.result.n := R.added_count
  have size' : L ≤ Y.result.n := by
    change L ≤ D.n
    exact right.symm.le.trans (Nat.sub_le _ _)
  have old' := R.history.noCut (Z.uncut old)
  have good := whole.noCut old
  have active := Y.uncut good
  have hold := R.history.fixesFirst
  rw [left] at hold
  have copy := whole.fixesFirst
  rw [right] at copy
  have init := Y.initial.trans U.initial
  have send := (U.correction Y).moves ht align
  have previous := U.scale_germs R.history.2.1 same R.history.1 whole.1 old old' good Y send
  have read : ∀ᶠ x in Y.result.sourceFilter, ∀ᶠ y in 𝓝 x, ∀ i ∈ range R.extension.oldNode,
      ∀ (e : Fin R.result.m) (b : Fin Y.result.m), e.val = i.val → b.val = i.val →
        Y.result.field.scale y b = R.result.field.scale (U.input y) e := by
    filter_upwards [previous] with x h
    filter_upwards [h] with y hy i hi e b he hb
    obtain ⟨j, rfl⟩ := hi
    have oldIndex : (R.paired.node j).val = (R.extension.oldNode j).val :=
      congrArg Fin.val (R.scaleIndex_old j).symm
    exact hy j e b (he.trans oldIndex.symm) (hb.trans oldIndex.symm)
  have scales := prior.common_scales init old' active (R.result.chain.initial_input R.graph old' hold)
    (Y.result.chain.initial_input (Y.graph graph) active (fixed_correction Y copy))
    size size' U.input send U.input.continuous (fun x i j eq _ => U.ordinary x i j eq)
    (fun x i j eq => U.free x i j eq) read
  have agree : ∀ᶠ x in Y.result.sourceFilter, ∀ᶠ y in 𝓝 x, ∀ i : Fin R.result.m,
      Y.result.field.scale y (scheduledCast U.scales i) = R.result.field.scale (U.input y) i :=
    scales.mono fun _ h => h.mono fun _ hy i => hy i _ rfl
  exact ⟨⟨scheduledCast U.scales, scheduledCast U.size, scheduledCast U.count, send, agree⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩


#print axioms projection

end Hilbert16.CleanRoom.Route.ScheduledSameChart
