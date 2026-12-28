import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.ReplyKeepsJoins
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectPlan
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledThinShift
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvance
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
import Hilbert16.CleanRoom.Tools.JointLawThinReplies
import Hilbert16.CleanRoom.Tools.JointLawUniformLeftSlack
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The thin response on a reserved working family

The chosen column pays the threshold for positive depth and for left
slack. Evaluate the depth only beyond the new working anchor, extending
it constantly to the earlier cut. The readback then keeps the selected
joins, the actual reserve and all the working bounds.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,276–277`;
`04-calculus.tex:34–77,95–127,223–241,663–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.DirectWindowPlan

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : ScheduledScalarData V.carrier C growth}
  (B : DirectWindowPlan P near) {ι : Type} {R : PacketRequest m n k b}

theorem depthExtension (A : ControlledPacketTests F b R ι) (carried : V.carrier.Carries A)
    (depth : RayDepth V.chart) (s : ι → ℝ)
    (after : ∀ i, (A.test i).workingAnchor - R.backstep ≤ s i)
    (positive : ∀ i u, (A.test i).path.anchor ≤ u → s i + R.backstep ≤ u →
      0 < depth.value (A.test i).path.freeLog u (packetRealSourcePath (A.test i) u)) :
    ∃ δ : ι → ℝ → ℝ, (∀ i, Continuous (δ i)) ∧ (∀ i u, 0 < δ i u) ∧
      ∀ i (j : Fin m), j.val = 0 → ∀ u, (A.test i).path.anchor ≤ u → s i + R.backstep ≤ u →
        δ i u = min (1 / (A.test i).path.rate j u)
          (depth.value (A.test i).path.freeLog u (packetRealSourcePath (A.test i) u)) / (1 + Real.exp u) := by
  let first (i : ι) : Fin m := ⟨0, (A.test i).path.smallestNode.pos⟩
  let τ (i : ι) := max (A.test i).path.anchor (s i + R.backstep)
  let t (i : ι) (u : ℝ) := max u (τ i)
  let value i u := depth.value (A.test i).path.freeLog (t i u) (packetRealSourcePath (A.test i) (t i u))
  have late (i u) : (A.test i).workingAnchor - R.backstep < t i u :=
    (after i).trans_lt ((lt_add_of_pos_right _ R.backstep_positive).trans_le
      ((le_max_right _ _).trans (le_max_right _ _)))
  have deep (i u) : 0 < value i u :=
    positive i _ ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  have rate (i u) : 0 < (A.test i).path.rate (first i) (t i u) :=
    (A.test i).geometry.rates_positive true (first i) _ (by
      rw [(A.test i).geometry.common_start, (A.test i).geometry_backstep]
      exact late i u)
  refine ⟨fun i u => min (1 / (A.test i).path.rate (first i) (t i u)) (value i u) /
    (1 + Real.exp u), fun i => ?_, fun i u =>
      div_pos (lt_min (one_div_pos.mpr (rate i u)) (deep i u)) (by positivity), ?_⟩
  · have cont : Continuous (t i) := continuous_id.max continuous_const
    have speed : Continuous ((A.test i).path.rate (first i)) :=
      ((A.test i).path.referenceLog_smooth (first i)).continuous_deriv (by simp)
    have inverse := (continuous_const (y := (1 : ℝ))).div (speed.comp cont) (fun u => (rate i u).ne')
    have real : Continuous (value i) := (depth_continuousOn depth (A.test i) (carried.tunedRules i)).comp_continuous
      cont (fun u => late i u)
    exact (inverse.min real).div (continuous_const.add Real.continuous_exp) (by intro u; positivity)
  · intro i j zero u anchor working
    have eq : j = first i := Fin.ext zero
    have time : t i u = u := max_eq_left (max_le anchor working)
    simp only [value, eq, time]

set_option maxHeartbeats 3500000 in
theorem thinReply (Q : PacketRequest m n k b)
    (A : ControlledPacketTests F b (B.firstPlan Q).working ι)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (admitted : FamilyAdmittedAt V.carrier A (B.reserve Q))
    {c : ℝ} (short : c < (B.firstPlan Q).working.backstep)
    {Θ : RateThreshold m} (common : CommonFar A Θ)
    (positive : ∀ i u, (A.test i).path.anchor ≤ u → (A.test i).geometry.commonStart + c < u →
      Θ.Ready (A.test i).path (u - c) →
      0 < B.service.depth.value (A.test i).path.freeLog u (packetRealSourcePath (A.test i) u)) :
    ∃ O : FlagPacketResponse A seed,
      SlackThinRooms B.service.depth O.family ∧ FamilyAdmittedAt V.carrier O.family (B.reserve Q) ∧
      Nonempty (OrdinaryTaylorControl O.family (B.firstPlan Q).working.taylorOrder) ∧
      (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧
      PlannedCuts (B.firstPlan Q) O ∧
      (∀ L, L.GrowthExtension Q → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧ O.KeepsJoins := by
  let W := (B.firstPlan Q).working
  obtain ⟨G, shape, slack⟩ := uniformLeftSlack F b (LeftSlack.blockShape_of_saturated B.regime.flag_saturated)
  obtain ⟨H, numerical, columns⟩ := exists_slackColumns A (common.append (show CommonFar A G from shape))
  choose s after ready past using columns
  obtain ⟨δ, continuous, pos, exactDepth⟩ := depthExtension (V := V) A admitted.2.1 B.service.depth s after
    (fun i u anchor working => positive i u anchor (by rw [(A.test i).geometry_backstep]; linarith [after i])
      (fun e h => ready i (u - c) (by linarith) e (List.mem_append_left _ h)))
  obtain ⟨X, angular, carried, flags, advance, ordinary, path, start, anchor, buffer, thin⟩ :=
    thinAtColumn A (B.reserve_nonnegative Q) admitted seed s after numerical past δ continuous pos
  let Y := P.reading (B.first Q) X
  have startY (i) : (Y.test i).geometry.commonStart = s i := start i
  have pathY (i) : (Y.test i).path = (A.test i).path := path i
  have anchorY (i) : (Y.test i).workingAnchor = s i + W.backstep := anchor i
  have active : FamilyAdmittedAt V.carrier Y (B.reserve Q) := by
    let fit := W.refines_familyAdmission (B.reserve_nonnegative Q)
    exact ⟨ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular,
      CarriedFamily.weaken carried fit (fun _ => rfl),
      PreparedBefore.ofLiteral (B.reserve_nonnegative Q) X ⟨angular, carried⟩ fit⟩
  have narrow : SlackThinRooms B.service.depth Y := by
    refine ⟨buffer, slack Y (fun i => (V.carrier_carries.mp active.2.1).tunedRules i) ?_,
      ⟨[]⟩, fun e he => (List.not_mem_nil he).elim, ?_⟩
    · intro i u later
      rw [startY i] at later
      rw [pathY i]
      exact fun e h => ready i u later e (List.mem_append_right _ h)
    · intro i sign j zero u anchorAt working _
      rw [pathY i] at anchorAt
      have late : s i < u := (start i).symm.trans_lt ((Y.test i).commonStart_lt_workingAnchor.trans_le working)
      rw [anchorY i] at working
      have ordinaryY : (Y.test i).ordinary = (A.test i).ordinary := ordinary i
      refine le_trans ?_ (thin i sign j zero u late)
      rw [exactDepth i j zero u anchorAt working]
      unfold packetRealSourcePath
      rw [pathY i, ordinaryY]
  obtain ⟨O, _, _, family, cuts, grows, _⟩ := P.reply (B.first Q) ι X angular carried flags
  refine ⟨advance.response O, ?_, ?_, ?_, ?_, ?_, cuts, fun L ext => grows L (ext.refines.trans (B.paid Q).refines),
    advance.response_keepsJoins O (O.keepsJoins_of_family_eq family)⟩
  · exact family.symm ▸ narrow
  · exact family.symm ▸ active
  · exact family.symm ▸ active.2.1.taylor
  · intro i
    change (O.family.test i).ordinary = _
    rw [family]
    exact ordinary i
  · intro i
    change _ ≤ (O.family.test i).workingAnchor
    exact (sub_le_iff_le_add.mp (after i)).trans_eq ((anchorY i).symm.trans
      (congrArg (fun Z => (ControlledPacketTests.test Z i).workingAnchor) family.symm))

#print axioms depthExtension
#print axioms thinReply

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.DirectWindowPlan
