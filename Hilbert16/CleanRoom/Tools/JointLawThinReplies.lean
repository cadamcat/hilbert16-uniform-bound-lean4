import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedNumericalSlack
import Hilbert16.CleanRoom.Calculus.PreparedPersistentRateThreshold
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.ReplyKeepsJoins
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawRetainOrdinary
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvance
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
import Hilbert16.CleanRoom.Tools.JointLawStartAdvanceAt
import Hilbert16.CleanRoom.Tools.JointLawThinnerRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.Family
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Differentiated
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Evaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.LabelGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Uniform
import Hilbert16.RequestRooms.AngularRooms
/-! # Replies with late starts and thin first rooms

A common far threshold of a family has a column on each member, at or after its cut, past which the threshold is ready,
and a second threshold which is ready only past that column. The family started at these columns is a start advance of
it; the planned reply on the advanced family, narrowed to thin first rooms with buffers above eight, is read as a reply on
the family. Its rooms start past the columns, so the threshold is ready on them, and past the anchors of the paths, where
a further threshold is ready, the first rooms reach below the real ray only to a part of the reciprocal of the rate and
of the depth of the chart.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,276–277`; `04-calculus.tex:46–77,95–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.InversePackets.DatumEstimates.ControlledResponse
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Each member has a column at or after its cut past which a common far threshold is ready, and one more threshold is
ready only past these columns. Source: `04-calculus.tex:46–77`. -/
theorem exists_slackColumns (A : ControlledPacketTests F b R ι) {Θ : RateThreshold m} (common : CommonFar A Θ) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i, ∃ s : ℝ, (A.test i).workingAnchor - R.backstep ≤ s ∧
      (∀ u, s < u → Θ.Ready (A.test i).path u) ∧
      ∀ u, (A.test i).workingAnchor - R.backstep < u → H.Ready (A.test i).path u → s < u := by
  obtain ⟨K₁, common₁, slack⟩ := common.ready_with_left_slack
  obtain ⟨K₂, common₂, first⟩ := common₁.first_persistent_column
  refine ⟨K₂, common₂, fun i => ?_⟩
  obtain ⟨s₀, cut, -, least, persist⟩ := first i
  rcases eq_or_lt_of_le cut with same | later
  · refine ⟨s₀, cut, fun u past => ?_, fun u late _ => by rw [← same]; exact late⟩
    obtain ⟨s, -, -, before, ready⟩ := slack i (s₀ - 1) u (by rw [same]; exact past) (by linarith)
      (persist u past.le).2
    exact ready u before.le
  · obtain ⟨s, cutS, -, before, ready⟩ := slack i (s₀ - 1) s₀ later (by linarith) (persist s₀ le_rfl).2
    exact ⟨s, cutS.le, fun u past => ready u past.le, fun u late held => before.trans_le (least u late.le held)⟩

/-- Past the cut of a member of a tuned family the depth of a chart at its real inputs is continuous. -/
theorem depth_continuousOn {Tag' : Type} {K : PacketCore Tag' F n b} (depth : RayDepth K) (T : PacketTest F n b R)
    (tuned : TunedFreeRules T.path) :
    ContinuousOn (fun u => depth.value T.path.freeLog u (packetRealSourcePath T u))
      (Ioi (T.workingAnchor - R.backstep)) := by
  have pair : ContinuousOn (fun u : ℝ => (u, packetRealSourcePath T u)) (Ioi (T.workingAnchor - R.backstep)) :=
    fun u past => (continuousAt_id.prodMk
      (realTestPath_analyticAt_backstep T ⟨0, T.path.smallestNode.pos⟩ rfl past).continuousAt).continuousWithinAt
  refine (depth.continuous T.path tuned).comp pair fun u past l => ?_
  have start : T.path.start < u := T.path_backstep.trans_lt past
  change 0 < packetRealSourcePath T u (Fin.natAdd n l)
  simp only [packetRealSourcePath, Fin.append_right, Complex.exp_re, T.path.freeLog_real u start l, Real.cos_zero,
    mul_one]
  exact Real.exp_pos _

set_option maxHeartbeats 2000000 in
/-- A planned reply on a carried family in the angular rooms, started past columns where a common far threshold is
ready and narrowed to thin first rooms with buffers above eight, is a reply on the family which keeps its joins. The
threshold is ready past
the starts of its rooms; the reply grows at every request below the working request of the plan, has started its rooms
on the forward targets of one common far threshold, and absorbs the losses of its sources. The depth is asked positive
only a distance shorter than the backstep past the cuts, where the threshold is ready that distance earlier; the first
rooms are thin past the anchors of the paths and the working anchors of the reply.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,276–277`; `04-calculus.tex:46–77,95–127`. -/
theorem exists_thinReply {chart : FamilyCarrier C} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {growth : PacketRequest m n k b → ℝ} (reply : CarriedForwardReplies chart plan growth)
    {Tag' : Type} {K : PacketCore Tag' F n b} (depth : RayDepth K) (Q : PacketRequest m n k b)
    (A : ControlledPacketTests F b (plan Q).working ι) (angular : A.InAngularRooms) (carried : chart.Carries A)
    (taylor : OrdinaryTaylorControl A (plan Q).working.taylorOrder) (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    {Θ : RateThreshold m} (common : CommonFar A Θ) {c : ℝ} (short : c < (plan Q).working.backstep)
    (positive : ∀ i u, (A.test i).path.anchor ≤ u → (A.test i).geometry.commonStart + c < u →
      Θ.Ready (A.test i).path (u - c) →
      0 < depth.value (A.test i).path.freeLog u (packetRealSourcePath (A.test i) u)) :
    ∃ O : FlagPacketResponse A seed, O.KeepsJoins ∧
      O.family.InAngularRooms ∧ chart.Carries O.family ∧
      Nonempty (OrdinaryTaylorControl O.family (plan Q).working.taylorOrder) ∧
      (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧ PlannedCuts (plan Q) O ∧
      (∀ L, L.Refines (plan Q).working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧
      (∀ i, 9 ≤ (O.family.test i).geometry.bufferPower) ∧
      (∀ i u, (O.family.test i).geometry.commonStart < u → Θ.Ready (A.test i).path u) ∧
      ((∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far) ∧ ResponseSourceLosses O) ∧
      ∀ i sign (j : Fin m), j.val = 0 → ∀ u, (A.test i).path.anchor ≤ u → (O.family.test i).workingAnchor ≤ u →
        -(min (1 / (A.test i).path.rate j u)
          (depth.value (A.test i).path.freeLog u (packetRealSourcePath (A.test i) u)) / (1 + Real.exp u)) ≤
          ((O.family.test i).geometry.room sign j).lower u := by
  obtain ⟨H, commonH, columns⟩ := exists_slackColumns A common
  choose s cutS readyS pastS using columns
  have after (i : ι) : (A.test i).geometry.commonStart ≤ s i := by
    rw [(A.test i).geometry_backstep]
    exact cutS i
  obtain ⟨B, seeds, advance, angularB, ⟨taylorB⟩, sameThreshold, startB, anchorB, -, ordinaryB⟩ :=
    exists_flagStartAdvance A angular seed ⟨taylor⟩ H commonH s after pastS
  have firstStart (i : ι) : (A.test i).geometry.commonStart ≤ (B.test i).geometry.commonStart := by
    rw [startB i]
    exact after i
  have heldB : chart.Carries B := carried.on_paths id advance.sameInputs firstStart
    (fun i => (advance.sidePower i).trans_le (carried.side_power i)) ⟨taylorB⟩
  obtain ⟨O, cuts, keepsO, grows, H₀, commonH₀, targetsO, lossesO⟩ := reply Q ι B ⟨angularB, heldB⟩ seeds
  obtain ⟨T⟩ := narrowedResponse_exists O
  have startT (i : ι) : s i ≤ (T.family.test i).geometry.commonStart := by
    rw [T.start i, ← startB i]
    exact le_max_right _ _
  -- the depth of the thin first rooms, read from the anchor of the path and the working anchor of the advanced family
  let first (i : ι) : Fin m := ⟨0, (A.test i).path.smallestNode.pos⟩
  let τ (i : ι) : ℝ := max (A.test i).path.anchor (s i + (plan Q).working.backstep)
  let δ (i : ι) (u : ℝ) : ℝ := min (1 / (A.test i).path.rate (first i) u)
    (depth.value (A.test i).path.freeLog (max u (τ i)) (packetRealSourcePath (A.test i) (max u (τ i)))) /
      (1 + Real.exp u)
  have past (i : ι) {u : ℝ} (late : (T.family.test i).geometry.commonStart < u) :
      (A.test i).workingAnchor - (plan Q).working.backstep < u :=
    (cutS i).trans_lt ((startT i).trans_lt late)
  have rate (i : ι) {u : ℝ} (late : (T.family.test i).geometry.commonStart < u) :
      0 < (A.test i).path.rate (first i) u :=
    (A.test i).geometry.rates_positive true (first i) u (by
      rw [(A.test i).geometry.common_start, (A.test i).geometry_backstep]
      exact past i late)
  have deep (i : ι) {u : ℝ} (_late : (T.family.test i).geometry.commonStart < u) :
      0 < depth.value (A.test i).path.freeLog (max u (τ i)) (packetRealSourcePath (A.test i) (max u (τ i))) := by
    have far : s i + (plan Q).working.backstep ≤ max u (τ i) := (le_max_right _ _).trans (le_max_right _ _)
    exact positive i _ ((le_max_left _ _).trans (le_max_right _ _)) (by linarith [after i])
      (readyS i _ (by linarith))
  have positiveδ (i : ι) (u : ℝ) (late : (T.family.test i).geometry.commonStart < u) : 0 < δ i u :=
    div_pos (lt_min (one_div_pos.mpr (rate i late)) (deep i late)) (by positivity)
  have continuousδ (i : ι) : ContinuousOn (δ i) (Ioi (T.family.test i).geometry.commonStart) := by
    have inside : Ioi (T.family.test i).geometry.commonStart ⊆
        Ioi ((A.test i).workingAnchor - (plan Q).working.backstep) := fun u late => past i late
    have speed : Continuous ((A.test i).path.rate (first i)) :=
      ((A.test i).path.referenceLog_smooth (first i)).continuous_deriv (by simp)
    have inverse : ContinuousOn (fun u => 1 / (A.test i).path.rate (first i) u)
        (Ioi (T.family.test i).geometry.commonStart) :=
      continuousOn_const.div speed.continuousOn fun u late => (rate i late).ne'
    have value : ContinuousOn (fun u => depth.value (A.test i).path.freeLog (max u (τ i))
        (packetRealSourcePath (A.test i) (max u (τ i)))) (Ioi (T.family.test i).geometry.commonStart) :=
      (depth_continuousOn depth (A.test i) (carried.tunedRules i)).comp (continuous_id.max continuous_const).continuousOn
        fun u late => show _ < max u (τ i) from (inside late).trans_le (le_max_left _ _)
    refine isOpen_Ioi.continuousOn_iff.mpr fun u late => ?_
    have near : Ioi (T.family.test i).geometry.commonStart ∈ 𝓝 u := Ioi_mem_nhds late
    exact ((inverse.continuousAt near).min (value.continuousAt near)).div
      (continuous_const.add Real.continuous_exp).continuousAt (by positivity)
  obtain ⟨T', buffers, thin⟩ := Hilbert16.CleanRoom.JointGrowth.NarrowedResponse.exists_thinner T 9 δ continuousδ
    positiveδ
  obtain ⟨U⟩ := T'.uniformBounds_exists O.bounds.toUniformPacketBounds
  obtain ⟨bounds⟩ := T'.differentiatedBounds_exists O.bounds U
  let after := T'.toFlagResponse bounds
  let joined := advance.response after
  obtain ⟨parameters, paid, inside⟩ := angularB
  have angles := T'.angular_of_keepsJoins parameters paid (fun i => (inside i).2.1) (fun i => (inside i).1) keepsO
  have anchorsB (i : ι) : (A.test i).workingAnchor ≤ (B.test i).workingAnchor := by
    rw [anchorB i]
    linarith [cutS i]
  have later (i : ι) : (A.test i).workingAnchor ≤ (joined.family.test i).workingAnchor :=
    (anchorsB i).trans (T'.anchor_later i)
  have startT' (i : ι) : s i ≤ (T'.family.test i).geometry.commonStart := by
    rw [T'.start i, ← startB i]
    exact le_max_right _ _
  refine ⟨joined, advance.response_keepsJoins after (T'.toFlagResponse_keepsJoins bounds keepsO), angles,
    carried.on_response joined later ⟨T'.taylor taylorB⟩, ⟨T'.taylor taylorB⟩,
    fun i => (T'.ordinary i).trans (ordinaryB i), later,
    ⟨fun t ht => (bounds.transition_cuts t ht).trans (cuts.1 t ht),
      fun l sign j t ht at_child => (bounds.background_cuts l sign j t ht at_child).trans (cuts.2 l sign j t ht at_child)⟩,
    fun L ext => T'.labelGrowth L _ (grows L ext), buffers,
    fun i u late => readyS i u ((startT' i).trans_lt late),
    ⟨advance.response_targets sameThreshold after commonH₀ (T'.targets bounds targetsO),
      advance.response_losses after (T'.numerical_losses bounds lossesO)⟩,
    fun i sign j zero u anchorU working => ?_⟩
  have same : j = first i := Fin.ext zero
  subst same
  have late := (joined.family.test i).commonStart_lt_workingAnchor.trans_le working
  have workingT := T'.anchor_later i
  rw [anchorB i] at workingT
  have τle : τ i ≤ u := max_le anchorU (workingT.trans working)
  have h := thin i sign (first i) rfl u late
  change -(min (1 / (A.test i).path.rate (first i) u) (depth.value (A.test i).path.freeLog (max u (τ i))
    (packetRealSourcePath (A.test i) (max u (τ i)))) / (1 + Real.exp u)) ≤ _ at h
  rw [max_eq_left τle] at h
  exact h

#print axioms exists_slackColumns
#print axioms depth_continuousOn
#print axioms exists_thinReply

end Hilbert16.CleanRoom.JointGrowth
