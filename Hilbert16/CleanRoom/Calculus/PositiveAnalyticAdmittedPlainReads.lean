import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.PlainWindowBandReads
import Hilbert16.CleanRoom.Calculus.PlainWindowReadAssembly
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticTrialFloor
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.SelectedBoundedBandReads
import Hilbert16.CleanRoom.Calculus.SelectedBoundedReplyRead
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowDatumAdmissionExact
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # Plain analytic band reads on admitted trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R Q : PacketRequest m n k b}
  {D : PacketData K} {continuation : RoomComplexPathSupply K D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {power lead : ℝ}

/-- Read the native zero-weight band at the literal working cut of the
admitted trial. The trial lead pays the selected datum's reserve and
the angular lead together.
Source: `03-separation.tex:91–147` and `04-calculus.tex:42–77,540–605,795–855`. -/
theorem plainWindowBandReadsIn_single_of_admittedBoundedReply
    (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm)
    (into : R.Refines (D.plan Q).working) {cut : CleanupTruncations K R}
    (reply : RepliesAfterUsing .bounded D continuation mark Q R cut lead) (full : FullForwardData D)
    (carries : ∀ {ι : Type} {A : ControlledPacketTests F b
      ((D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)) ι},
      ChartCarries C power A → D.carrier.Carries A)
    (shape : LeftSlack.BlockShape F) {order jets : ℕ} {near₀ : Set (ComplexSpace n)} {side back : ℝ}
    (back0 : 0 ≤ back)
    (families : WindowServesStartsAt C mark order power near₀ jets
      ((D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)) side back) :
    let W := (D.plan Q).working
    PlainWindowBandReadsIn C mark order power (fun _ : Fin 1 => K) R side back
      (fun j => W.maximumJoinEpsilon j / 4) jets (W.ordinary.larger ∩ near₀) (max lead 0 + D.familyReserve Q) := by
  classical
  intro W
  let reserve := D.familyReserve Q
  have reserve0 : 0 ≤ reserve := D.familyReserve_nonnegative Q
  let reference := W.familyAdmission reserve reserve0
  have refines : W.Refines reference := W.refines_familyAdmission reserve0
  have longer := (refines_iff.mp into).1.backstep
  intro n₁ b₁ R₁ ι A sides joins jet taylor shorter angular _ explicit inner less powers near X fit
  have fitsAngles (j : Fin m) : 4 * R₁.maximumJoinEpsilon j ≤ reference.maximumJoinEpsilon j := by
    change 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j
    linarith only [joins j]
  obtain ⟨first, commonFirst, admits⟩ := families A sides fitsAngles jet taylor
    ((shorter.trans_le longer).trans_le (le_add_of_nonneg_right reserve0))
    angular explicit inner less powers X (fit.trans inter_subset_right) (fit.trans inter_subset_left)
  let initial := {i // X.ServedWith first back i}
  obtain ⟨served, _, exactStart⟩ := admits initial Subtype.val fun a => a.property
  obtain ⟨floorGate, floorCommon, floorAt⟩ :=
    exists_floor_of_servedTrials (A.reindex (Subtype.val : initial → ι)) served.actual shape served.free_log
  let paid := {a : initial // (A.test a.val).workingAnchor - R₁.backstep < X.start a.val ∧
    floorGate.Ready (A.test a.val).path (X.start a.val) ∧
    (served.actual.test a).workingAnchor - W.backstep < (X.point a.val).re}
  let earlier := served.reindex (Subtype.val : paid → initial)
  let reading := earlier.atReadingCut (reserve0 := reserve0) refines (fun a => a.property.2.2)
  have floor : FloorAfterStarts reading.actual := by
    intro a v past
    exact floorAt a.val (X.start a.val.val) a.property.1 (served.started a.val) a.property.2.1 v
      (((earlier.actual.test a).commonStart_le_weakenCut refines).trans_lt past)
  let seed (a : paid) : PacketFlagEvaluation K (reading.actual.test a) :=
    Seed.onFrame background logarithm (reading.seed a) ((reading.seed a).lift true C.firstBand)
  have carried := earlier.chartCarries (fun a => (explicit a.val.val).rulesTo) fun a l =>
    FreePath.monotoneOn_freeReferenceLog _ (explicit a.val.val).rulesTo.tuned.follows l
  obtain ⟨admission, _⟩ :=
    earlier.admits_atReadingCut D Q (fun a => a.property.2.2) (carries carried)
  obtain ⟨controls, within⟩ := ControlledPacketTests.exists_windowControls reading.angular
    admission.2.1.tuned floor reading.buffers reading.taylor
  have marks (a : paid) : (seed a).lift = mark (reading.actual.test a).path.freeLog :=
    (reading.lifts a).trans (congrArg mark (reading.free_log a)).symm
  obtain ⟨O, keeps, bounds, _⟩ := reply.on_boundedFamily full reading.actual seed within admission marks
    reading.threshold_rateGap
  obtain ⟨M, _, M0, _, estimates⟩ := bandReads_of_selectedAngularBoundsUsing (fixed := true) keeps bounds
  let start : RateThreshold m := ⟨first.comparisons ++ floorGate.comparisons⟩
  refine ⟨start, M, commonFirst.append (show CommonFar A floorGate from floorCommon), M0, fun ε ε0 => ?_⟩
  obtain ⟨late, _, _, commonLate, read⟩ := estimates 0 ε ε0
  let far : RateThreshold m := ⟨first.comparisons ++ late.comparisons⟩
  refine ⟨far, commonFirst.append commonLate, fun i ready step stepFit leads before _ => ?_⟩
  obtain ⟨readyFirst, readyLate⟩ := (RateThreshold.ready_append first late).mp ready
  have leadsFirst : X.LeadsBy first step i := leads.weaken fun e he => List.mem_append_left _ he
  have cutStart : (A.test i).workingAnchor - R₁.backstep < X.start i :=
    leads.1.trans_le (sub_le_self _ (back0.trans stepFit))
  let a₀ : initial := ⟨i, WindowFrameTrials.ServedWith.of_leads readyFirst stepFit leadsFirst⟩
  have earlierStart : (served.actual.test a₀).geometry.commonStart = X.start i := exactStart step stepFit a₀ leadsFirst
  have workingCut : (served.actual.test a₀).workingAnchor - W.backstep = X.start i + reserve := by
    rw [(served.actual.test a₀).geometry_backstep] at earlierStart
    change (served.actual.test a₀).workingAnchor - (W.backstep + reserve) = X.start i at earlierStart
    linarith only [earlierStart]
  have lateCut : (served.actual.test a₀).workingAnchor - W.backstep < (X.point i).re := by
    rw [workingCut]
    linarith only [before, le_max_right lead 0]
  let a : paid := ⟨a₀, cutStart, fun e he => leads.2.2.1 e (List.mem_append_right _ he), lateCut⟩
  have target := reading.target_of_ready commonLate a readyLate
  have leadReady : (reading.actual.test a).workingAnchor - (W.backstep - lead) < (X.point i).re := by
    change (served.actual.test a₀).workingAnchor - (W.backstep - lead) < (X.point i).re
    linarith only [workingCut, before, le_max_left lead 0]
  have targetAtLead : ForwardTargetFrom reading.actual (W.backstep - lead) late a (X.point i) :=
    ⟨leadReady.le, target.2.1, target.2.2⟩
  obtain ⟨rep, band, _⟩ :=
    read a (X.sign i) (X.band i) (X.point i) (reading.clearPoint a) leadReady targetAtLead
  have tags : (seed a).lift = mark (A.test i).path.freeLog := reading.lifts a
  have place : (reading.actual.test a).input (X.point i) = X.input i := reading.input_point a
  have logs : (fun l => (reading.actual.test a).path.referenceLog (F.freeNode l) (X.point i).re) =
      fun l => (A.test i).path.referenceLog (F.freeNode l) (X.point i).re :=
    funext fun l => reading.logarithm_eq a _
  rw [← tags, ← place, ← logs]
  exact ⟨rep, band⟩

/-- The sum paid by the trial span covers each operand's lead and reserve. -/
theorem admittedProbeLead_le_total (lead reserve : Fin s → ℝ) (reserve0 : ∀ a, 0 ≤ reserve a) (e : Fin s) :
    max (lead e) 0 + reserve e ≤ ∑ a, (|lead a| + reserve a) :=
  (add_le_add (max_le (le_abs_self (lead e)) (abs_nonneg (lead e))) le_rfl).trans
    (Finset.single_le_sum (f := fun a => |lead a| + reserve a)
      (fun a _ => add_nonneg (abs_nonneg (lead a)) (reserve0 a)) (Finset.mem_univ e))

/-- The finite admitted probe reads give one plain-band estimate on the
common ordinary window and at the marked targets of the analytic trials.
Source: `03-separation.tex:91–147` and `04-calculus.tex:197–205,540–605,795–855`. -/
theorem plainWindowBandReadsIn_of_admittedNativeProbes {operands : Fin s → PacketCore Tag F n b}
    {order : ℕ} {join : Fin m → ℝ}
    (datum : ∀ e, PacketData (operands e))
    (continuation : ∀ e, RoomComplexPathSupply (operands e) (datum e))
    (probe prepared : Fin s → PacketRequest m n k b)
    (near : Fin s → Set (ComplexSpace n)) (jets : Fin s → ℕ) (side back lead : Fin s → ℝ)
    (opened : ∀ e, IsOpen (near e)) (contains : ∀ e, Blueprint.complexify b ∈ near e)
    (background : ∀ e, (operands e).background = C.background) (logarithm : ∀ e, (operands e).logarithm = C.logarithm)
    (into : ∀ e, (probe e).Refines ((datum e).plan (prepared e)).working)
    (time : ∀ e, R.backstep ≤ (probe e).backstep) (words : ∀ e, R.derivatives ⊆ (probe e).derivatives)
    (angles : ∀ e j, 4 * join j ≤ ((datum e).plan (prepared e)).working.maximumJoinEpsilon j)
    (full : ∀ e, FullForwardData (datum e))
    (carries : ∀ e {κ : Type} {fam : ControlledPacketTests F b
      (((datum e).plan (prepared e)).working.familyAdmission ((datum e).familyReserve (prepared e))
        ((datum e).familyReserve_nonnegative (prepared e))) κ},
      ChartCarries C power fam → (datum e).carrier.Carries fam)
    (cuts : ∀ e, CleanupTruncations (operands e) (probe e))
    (reply : ∀ e, RepliesAfterUsing .bounded (datum e) (continuation e) mark (prepared e) (probe e) (cuts e) (lead e))
    (shape : LeftSlack.BlockShape F) (back0 : ∀ e, 0 ≤ back e)
    (service : ∀ e, WindowServesStartsAt C mark order power (near e) (jets e)
      (((datum e).plan (prepared e)).working.familyAdmission ((datum e).familyReserve (prepared e))
        ((datum e).familyReserve_nonnegative (prepared e))) (side e) (back e)) :
    let room := ⋂ e, (((datum e).plan (prepared e)).working.ordinary.larger ∩ near e)
    IsOpen room ∧ Blueprint.complexify b ∈ room ∧
      PlainWindowBandReadsIn C mark order power operands R (∑ e, |side e|) (∑ e, |back e|) join (∑ e, jets e)
        room (∑ e, (|lead e| + (datum e).familyReserve (prepared e))) := by
  let W (e : Fin s) := ((datum e).plan (prepared e)).working
  let U (e : Fin s) := (W e).ordinary.larger ∩ near e
  let reserve (e : Fin s) := (datum e).familyReserve (prepared e)
  have sumLe (f : Fin s → ℝ) (e : Fin s) : f e ≤ ∑ a, |f a| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun a _ => abs_nonneg (f a)) (Finset.mem_univ e))
  refine ⟨isOpen_iInter_of_finite (fun e => (W e).ordinary.larger_open.inter (opened e)),
    mem_iInter.mpr (fun e => ⟨(W e).ordinary.closure_inside (subset_closure (W e).ordinary.contains_germ),
      contains e⟩), ?_⟩
  apply plainWindowBandReadsIn_of_members
  intro e
  have single : PlainWindowBandReadsIn C mark order power (fun _ : Fin 1 => operands e) (probe e)
      (side e) (back e) (fun j => (W e).maximumJoinEpsilon j / 4) (jets e) (U e) (max (lead e) 0 + reserve e) :=
    plainWindowBandReadsIn_single_of_admittedBoundedReply (background e) (logarithm e) (into e)
      (reply e) (full e) (fun carried => carries e carried) shape (back0 e) (service e)
  have atRequest : PlainWindowBandReadsIn C mark order power (fun _ : Fin 1 => operands e) R
      (side e) (back e) (fun j => (W e).maximumJoinEpsilon j / 4) (jets e) (U e) (max (lead e) 0 + reserve e) := by
    intro n₁ b₁ Q κ ref sideRoom joins jet taylor shorter angular tuned explicit inner less powers near X box
    obtain ⟨start, M, common, M0, estimates⟩ :=
      single ref sideRoom joins jet taylor (shorter.trans_le (time e)) angular tuned explicit inner less powers X box
    refine ⟨start, M, common, M0, fun ε positive => ?_⟩
    obtain ⟨far, common, read⟩ := estimates ε positive
    refine ⟨far, common, fun a ready step backStep leads before q => ?_⟩
    obtain ⟨rep, band⟩ := read a ready step backStep leads before q
    exact ⟨rep, band.ofWords (words e)⟩
  have leadBound := admittedProbeLead_le_total lead reserve
    (fun a => (datum a).familyReserve_nonnegative (prepared a)) e
  intro n₁ b₁ Q κ
  exact PlainWindowBandReadsIn.mono atRequest (sumLe side e) (sumLe back e) leadBound
    (fun j => (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by simpa only [mul_comm] using angles e j))
    (Finset.single_le_sum (fun a _ => Nat.zero_le (jets a)) (Finset.mem_univ e)) (iInter_subset U e)
    (n₁ := n₁) (b₁ := b₁) (Q := Q) (κ := κ)

#print axioms admittedProbeLead_le_total
#print axioms plainWindowBandReadsIn_single_of_admittedBoundedReply
#print axioms plainWindowBandReadsIn_of_admittedNativeProbes

end Hilbert16.CleanRoom.PositiveAnalytic
