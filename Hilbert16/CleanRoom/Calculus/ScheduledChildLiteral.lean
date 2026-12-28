import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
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
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmittedLiteralCleanup
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNativeCleanup
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildResponse
import Hilbert16.CleanRoom.Calculus.ScheduledChildTargets
import Hilbert16.CleanRoom.Calculus.ScheduledChildTransfer
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Negative child estimates on the admitted analytic window

Read the selected gap reply at the trial for each point of the
owning fringe, with its normalizing join cost unchanged.
Source: `04-calculus.tex:42–77,95–109,494–537,839–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R S : PacketRequest m n k b} {ι κ : Type}

set_option maxHeartbeats 3000000 in
theorem childDecay_of_admittedLiteralWindowTrials
    (family : ControlledPacketTests F b R ι) {evaluation : ∀ i, PacketEvaluation C (family.test i)}
    (bounds : DifferentiatedPacketBounds family evaluation) (sign : Bool) (j : Fin m) (next : j.val + 1 < m)
    {budget : ℝ} (ht : (⟨sign, j, 0, budget⟩ : TransitionRequest m) ∈ R.transitions)
    (terms : (bounds.transition _ ht).truncation.terms = (sourcePrefixTruncation C.tree sign j 0 budget).terms)
    {context : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power side : ℝ}
    {D : PacketData C} {prepared : ChildCut m k b}
    (background : C.background = context.background) (logarithm : C.logarithm = context.logarithm)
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
    (inRoom : X.box ⊆ room) (inWorking : X.box ⊆ prepared.working.ordinary.larger)
    (words : R.derivatives ⊆ S.derivatives) {rate : ℝ}
    (respond : ChildJetReply D mark prepared S rate angularLead)
    (germGate : RateThreshold m) (germCommon : CommonFar family germGate)
    (germs : ∀ i sign j z, z ∈ ((family.test i).geometry.room sign j).domain →
      germGate.Ready (family.test i).path z.re →
      SameGerms C sign j ((evaluation i).lift sign j) (mark (family.test i).path.freeLog sign j)
        ((family.test i).input z)) :
    ∃ (M : ℝ) (gate : RateThreshold m), 0 ≤ M ∧
      (∀ c ∈ gate.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1) ∧
      Cleanup.ZeroSubtreeChildDecay family evaluation ⟨sign, j, 0, 0⟩
        (sourcePrefixTruncation C.tree sign j 0 0).terms rate M gate := by
  obtain ⟨I, index, ref, trials, reading, gate, common, place, inputs, tests, admitted, floor, late⟩ :=
    exists_reading_of_admittedLiteralWindowTrials (D := D) (prepared := prepared) family carriedOn P member X base baseCommon cover input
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
  obtain ⟨controls, within⟩ := ControlledPacketTests.exists_windowControls reading.angular
    admitted.2.1.tuned floor reading.buffers reading.taylor
  have marks (a : I) : (seed a).lift = mark (reading.actual.test a).path.freeLog :=
    (reading.lifts a).trans (congrArg mark (reading.free_log a)).symm
  obtain ⟨O, kept, jets⟩ := respond reading.actual seed within admitted marks reading.threshold_rateGap
  refine childDecay_of_markedWindowTrials family bounds sign j next ht terms reading index O kept
    words jets gate common (place sign j) inputs oldMark germGate germCommon germs lower late ?_
  intro a
  rw [tests, P.path]

#print axioms childDecay_of_admittedLiteralWindowTrials

end Hilbert16.CleanRoom.PositiveAnalytic
