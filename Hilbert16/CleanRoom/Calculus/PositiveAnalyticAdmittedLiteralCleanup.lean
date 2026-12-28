import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmittedCleanup
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNativeCleanup
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticTrialFloor
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindowCleanup
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedTrialRates
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowDatumCleanupReply
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowPreparedTrialServing
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # Cleaned transitions throughout the admitted analytic window -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R S : PacketRequest m n k b} {ι κ : Type}

/-- The selected trials serve every owning fringe above one threshold.
The actual input and the path at the new reading point are those of
the original family. The reference keeps its lower collar.
Source: `04-calculus.tex:42–77,95–109,494–537,839–855`. -/
theorem exists_reading_of_admittedLiteralWindowTrials
    (family : ControlledPacketTests F b R ι)
    {context : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power side : ℝ}
    {D : PacketData C} {prepared : ChildCut m k b}
    (carriedOn : ∀ {ι : Type} {fam : ControlledPacketTests F b
      (prepared.working.familyAdmission (prepared.reserve) (prepared.nonnegative)) ι},
      ChartCarries context power fam → D.carrier.Carries fam)
    {near room : Set (ComplexSpace n)} {order jets : ℕ}
    {reserve : ℝ} {nonnegative : 0 ≤ reserve} (P : AnalyticLiteralReference family reserve nonnegative)
    (member : κ → ι) (X : WindowFrameTrials context near order (P.reference.reindex member))
    (base : RateThreshold m) (baseCommon : CommonFar family base)
    (cover : ∀ i sign j z, (family.test i).InWindow base z.re → 0 < signedHeight sign z →
      z ∈ usablePacketBand (family.test i) sign j →
      ∃ a : κ, member a = i ∧ X.point a = z ∧ X.sign a = sign ∧ X.band a = j)
    (input : ∀ a, X.input a = (family.test (member a)).input (X.point a))
    {span step serviceLead angularLead : ℝ} (span0 : 0 ≤ span) (step0 : 0 ≤ step)
    (leadStep : serviceLead ≤ step) (serviceEarly : serviceLead < span)
    (angularEarly : max angularLead 0 + prepared.reserve < span)
    (enough : span + step + 1 < reserve) (shorter : R.backstep + reserve < prepared.working.backstep)
    (start : ∀ a, X.start a = (X.point a).re - span)
    (slow : X.tests.SlowAbout (fun a => (P.reference.test (member a)).path.anchor) (fun a => X.start a - step))
    (ordinary : ∀ a u, X.start a - step < u → X.tests.reference a u ∈ context.ordinaryDomain)
    (ray : ∀ a, FreeRay context (P.reference.test (member a)).path (X.start a - step))
    (shape : LeftSlack.BlockShape F)
    (service : WindowServesStartsAt context mark order power room jets
      (prepared.working.familyAdmission (prepared.reserve) (prepared.nonnegative))
      side serviceLead)
    (sideFit : side ≤ R.minimumSideWeight) (joinFit : ∀ j, 4 * R.maximumJoinEpsilon j ≤ prepared.working.maximumJoinEpsilon j)
    (jetFit : jets ≤ R.jetOrder) (taylorFit : jets ≤ R.taylorOrder)
    {inner : ℝ} (powerFit : inner < power) (powers : ∀ i, (family.test i).geometry.sidePower ≤ inner)
    (inRoom : X.box ⊆ room) (inWorking : X.box ⊆ prepared.working.ordinary.larger) :
    ∃ (I : Type) (index : I → ι)
      (ref : ControlledPacketTests F b (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)) I)
      (trials : WindowFrameTrials context near order ref)
      (reading : WindowFrameServing context mark power prepared.working trials)
      (gate : RateThreshold m), CommonFar family gate ∧
      (∀ sign j i, ∀ z ∈ (family.test i).admittedRegion gate sign j .fringe,
        ∃ a : I, index a = i ∧ trials.point a = z ∧ trials.sign a = sign ∧ trials.band a = j) ∧
      (∀ a, trials.input a = (family.test (index a)).input (trials.point a)) ∧
      (∀ a, ref.test a = P.reference.test (index a)) ∧
      prepared.Admits D reading.actual ∧ FloorAfterStarts reading.actual ∧
      ∀ a, (reading.actual.test a).geometry.commonStart + angularLead < (trials.point a).re := by
  let PReq := R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)
  have angular : (P.reference.reindex member).InAngularRooms :=
    P.angular.elim fun p h => ⟨p, h.1, fun a => h.2 (member a)⟩
  have explicit (a : κ) : ExplicitPath (P.reference.test (member a)).path
      ((P.reference.test (member a)).workingAnchor - PReq.backstep) := by
    rw [← (P.reference.test (member a)).geometry_backstep, P.cut (member a)]
    exact P.explicit (member a)
  have shorterAdmission : R.backstep + reserve <
      (prepared.working.familyAdmission (prepared.reserve) (prepared.nonnegative)).backstep :=
    shorter.trans_le (le_add_of_nonneg_right (prepared.nonnegative))
  obtain ⟨far, common, choose⟩ := service (P.reference.reindex member) sideFit joinFit jetFit taylorFit shorterAdmission
    angular explicit inner powerFit (fun a => (P.sidePower (member a)).trans_le (powers (member a))) X inRoom inWorking
  have short : span + step < PReq.backstep := by
    change span + step < R.backstep + reserve
    linarith only [enough, R.backstep_positive]
  have earlier (a : κ) : (P.reference.test (member a)).geometry.commonStart + (span + step) +
      LeftSlack.margin PReq (span + step) < (family.test (member a)).workingAnchor - R.backstep := by
    rw [P.cut (member a)]
    linarith only [enough, LeftSlack.margin_le_one (R := PReq) (c := span + step)]
  obtain ⟨gate, named, ready⟩ := X.serves_before_workingCut_of_explicit (A := family.reindex member)
    shape span0 step0 serviceEarly short earlier (fun a => (explicit a).rulesTo)
    (fun a e _ => P.rateAgreement (member a) e) start slow ordinary ray common common
  let I := {a : κ // (family.test (member a)).InWindow gate (X.point a).re}
  have leads (a : I) := ready a.val a.property.1 a.property.2
  obtain ⟨served₀, _, exactCut⟩ := choose I Subtype.val fun a =>
    WindowFrameTrials.ServedWith.of_leads (leads a).2.2 leadStep (leads a).1
  let original := (family.reindex member).reindex (Subtype.val : I → κ)
  let reference := (P.reference.reindex member).reindex (Subtype.val : I → κ)
  obtain ⟨floorGate, floorNumerical, floorFrom⟩ :=
    exists_floor_of_servedTrials reference served₀.actual shape served₀.free_log
  have spanShort : span < PReq.backstep := by linarith only [short, step0]
  have earlierFloor (a : I) : (reference.test a).geometry.commonStart + span + LeftSlack.margin PReq span <
      (original.test a).workingAnchor - R.backstep := by
    change (P.reference.test (member a.val)).geometry.commonStart + span + LeftSlack.margin PReq span <
      (family.test (member a.val)).workingAnchor - R.backstep
    rw [P.cut (member a.val)]
    linarith only [enough, step0, LeftSlack.margin_le_one (R := PReq) (c := span)]
  obtain ⟨gate₂, numerical₂, ready₂⟩ := ready_before_workingCut_of_explicit original reference shape span0 spanShort
    earlierFloor (fun a => (explicit a.val).rulesTo)
    (fun a e _ => P.rateAgreement (member a.val) e) floorGate floorNumerical
  let J := {a : I // gate₂.Ready (family.test (member a.val)).path (X.point a.val).re}
  let rawServed := served₀.reindex (Subtype.val : J → I)
  have floor : FloorAfterStarts rawServed.actual := by
    intro a u past
    have q : (original.test a.val).workingAnchor - R.backstep ≤ (X.point a.val.val).re := a.val.property.1
    have refStart : (reference.test a.val).workingAnchor - PReq.backstep < X.start a.val.val := by
      have early := earlierFloor a.val
      rw [← (reference.test a.val).geometry_backstep, start a.val.val]
      linarith only [early, q, LeftSlack.margin_pos (R := PReq) spanShort]
    have atStart : floorGate.Ready (reference.test a.val).path (X.start a.val.val) := by
      rw [start a.val.val]
      exact ready₂ a.val _ q a.property
    exact floorFrom a.val _ refStart (served₀.started a.val) atStart u past
  obtain ⟨reading, admitted, readingFloor, leadReady⟩ :=
    reading_of_admittedServedWindow (D := D) (Q := prepared) rawServed angularEarly
      (fun a => exactCut step leadStep a.val (leads a.val).1) (fun a => start a.val.val)
      (fun a => (explicit a.val.val).rulesTo) (fun carried => carriedOn carried) floor
  let gates : RateThreshold m := ⟨gate.comparisons ++ gate₂.comparisons⟩
  let serviceGate : RateThreshold m := ⟨base.comparisons ++ gates.comparisons⟩
  have serviceNamed : CommonFar family serviceGate :=
    baseCommon.append ((show CommonFar family gate from named).append (show CommonFar family gate₂ from numerical₂))
  refine ⟨J, fun a => member a.val.val, _, _, reading, serviceGate, serviceNamed, ?_,
    fun a => input a.val.val, fun _ => rfl, admitted, readingFloor, leadReady⟩
  intro sign j i z atTarget
  obtain ⟨baseReady, gatesReady⟩ := (RateThreshold.ready_append base gates).mp atTarget.2.2
  obtain ⟨gateReady, floorReady⟩ := (RateThreshold.ready_append gate gate₂).mp gatesReady
  have bandRoom : z ∈ ((family.test i).geometry.room sign j).fringe := atTarget.1
  have upward : 0 < signedHeight sign z := by
    have small := ((family.test i).geometry.room sign j).collar_small z.re bandRoom.1.1
    linarith only [small.1, small.2, bandRoom.2.1]
  obtain ⟨a, rfl, rfl, hsgn, hband⟩ := cover i sign j z ⟨atTarget.2.1, baseReady⟩ upward
    (BandRoom.fringe_subset_belowSide _ bandRoom)
  exact ⟨⟨⟨a, atTarget.2.1, gateReady⟩, floorReady⟩, rfl, rfl, hsgn, hband⟩

#print axioms exists_reading_of_admittedLiteralWindowTrials

/-- Read the native cleaned transition at every admitted owning-fringe
point of the analytic window. The selected trial admits the working
reply at the same marked point and the two numerical gates supply
the trial service and its consecutive floor.
Source: `04-calculus.tex:42–77,95–109,494–537,839–855`. -/
theorem cleanedTransition_of_admittedLiteralWindowTrials
    (family : ControlledPacketTests F b R ι) {evaluation : ∀ i, PacketEvaluation C (family.test i)}
    (bounds : DifferentiatedPacketBounds family evaluation) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) (next : t.band.val + 1 < m)
    {context : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power side : ℝ}
    {D : PacketData C} {continuation : RoomComplexPathSupply C D} {prepared : PacketRequest m n k b}
    (full : FullForwardData D)
    (background : C.background = context.background) (logarithm : C.logarithm = context.logarithm)
    (carriedOn : ∀ {ι : Type} {fam : ControlledPacketTests F b
      ((D.plan prepared).working.familyAdmission (D.familyReserve prepared) (D.familyReserve_nonnegative prepared)) ι},
      ChartCarries context power fam → D.carrier.Carries fam)
    {near room : Set (ComplexSpace n)} {order jets : ℕ}
    {reserve : ℝ} {nonnegative : 0 ≤ reserve} (P : AnalyticLiteralReference family reserve nonnegative)
    (member : κ → ι) (X : WindowFrameTrials context near order (P.reference.reindex member))
    (base : RateThreshold m) (baseCommon : CommonFar family base)
    (cover : ∀ i sign j z, (family.test i).InWindow base z.re → 0 < signedHeight sign z →
      z ∈ usablePacketBand (family.test i) sign j →
      ∃ a : κ, member a = i ∧ X.point a = z ∧ X.sign a = sign ∧ X.band a = j)
    (input : ∀ a, X.input a = (family.test (member a)).input (X.point a))
    {span step serviceLead angularLead : ℝ} (span0 : 0 ≤ span) (step0 : 0 ≤ step)
    (leadStep : serviceLead ≤ step) (serviceEarly : serviceLead < span)
    (angularEarly : max angularLead 0 + D.familyReserve prepared < span)
    (enough : span + step + 1 < reserve) (shorter : R.backstep + reserve < (D.plan prepared).working.backstep)
    (start : ∀ a, X.start a = (X.point a).re - span)
    (slow : X.tests.SlowAbout (fun a => (P.reference.test (member a)).path.anchor) (fun a => X.start a - step))
    (ordinary : ∀ a u, X.start a - step < u → X.tests.reference a u ∈ context.ordinaryDomain)
    (ray : ∀ a, FreeRay context (P.reference.test (member a)).path (X.start a - step))
    (shape : LeftSlack.BlockShape F)
    (service : WindowServesStartsAt context mark order power room jets
      ((D.plan prepared).working.familyAdmission (D.familyReserve prepared) (D.familyReserve_nonnegative prepared))
      side serviceLead)
    (sideFit : side ≤ R.minimumSideWeight) (joinFit : ∀ j, 4 * R.maximumJoinEpsilon j ≤ (D.plan prepared).working.maximumJoinEpsilon j)
    (jetFit : jets ≤ R.jetOrder) (taylorFit : jets ≤ R.taylorOrder)
    {inner : ℝ} (powerFit : inner < power) (powers : ∀ i, (family.test i).geometry.sidePower ≤ inner)
    (inRoom : X.box ⊆ room) (inWorking : X.box ⊆ (D.plan prepared).working.ordinary.larger)
    (asked : t ∈ S.transitions) (zero : t.prefixValues = 0)
    (terms : (sourceCleanupCut C S t asked zero).terms = (bounds.transition t ht).truncation.terms)
    (words : R.derivatives ⊆ S.derivatives)
    (respond : RepliesAfterUsing .bounded D continuation mark prepared S (sourceCleanupCut C S) angularLead)
    (germGate : RateThreshold m) (germCommon : CommonFar family germGate)
    (germs : ∀ i sign j z, z ∈ ((family.test i).geometry.room sign j).domain →
      germGate.Ready (family.test i).path z.re →
      SameGerms C sign j ((evaluation i).lift sign j) (mark (family.test i).path.freeLog sign j)
        ((family.test i).input z)) :
    ∃ (M : ℝ) (gate : RateThreshold m), 0 ≤ M ∧
      (∀ c ∈ gate.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1) ∧
      Cleanup.CleanedTransition family evaluation t (bounds.transition t ht).truncation.terms M gate := by
  obtain ⟨I, index, ref, trials, reading, gate, common, place, inputs, tests, admitted, floor, late⟩ :=
    exists_reading_of_admittedLiteralWindowTrials (D := D) (prepared := ChildCut.ofDatum D prepared) family carriedOn P member X base baseCommon cover input
      span0 step0 leadStep serviceEarly angularEarly enough shorter start slow ordinary ray shape service
      sideFit joinFit jetFit taylorFit powerFit powers inRoom inWorking
  let seed := fun a => Seed.onFrame background logarithm (reading.seed a)
    ((reading.seed a).lift true context.firstBand)
  have oldMark (a : I) : (seed a).lift = mark (family.test (index a)).path.freeLog := by
    have same : (ref.test a).path = (family.test (index a)).path := by rw [tests, P.path]
    exact (reading.lifts a).trans (congrArg (fun x : FreePath F => mark x.freeLog) same)
  have lower (a : I) (here : trials.point a ∈
      ((family.test (index a)).geometry.room (trials.sign a) (trials.band a)).fringe) :
      ((ref.test a).geometry.room (trials.sign a) (trials.band a)).good (trials.point a).re -
        ((ref.test a).geometry.room (trials.sign a) (trials.band a)).collarWidth (trials.point a).re <
      signedHeight (trials.sign a) (trials.point a) := by
    rw [tests]
    exact referenceLowerCollar_of_literalRead P.fit (P.literal (index a)) here
  obtain ⟨O, kept, cleaned⟩ := reading.exists_cleaned_reply_of_admission respond full floor admitted seed (fun _ => rfl)
  refine cleanedTransition_of_markedWindowTrials family bounds ht next reading index O kept
    asked zero terms words cleaned gate common (place t.sign t.band) inputs oldMark
    germGate germCommon germs lower late ?_
  intro a e _ past
  rw [tests]
  exact P.rateAgreement (index a) e past

#print axioms cleanedTransition_of_admittedLiteralWindowTrials

end Hilbert16.CleanRoom.PositiveAnalytic
