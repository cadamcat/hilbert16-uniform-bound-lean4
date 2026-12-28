import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LegacyFamilyAdmission
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAnsweredDatum
import Hilbert16.CleanRoom.Tools.JointLawAnsweredLifts
import Hilbert16.CleanRoom.Tools.JointLawAnsweredReplies
import Hilbert16.CleanRoom.Tools.JointLawAnsweredSamples
import Hilbert16.CleanRoom.Tools.JointLawAnsweredStates
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexInputPreparation
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexNativePreparation
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexSupplyAssembly
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawFiniteNativeReady
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawNativeSampleInput
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawRetainedContinuation
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSupplyWithExistingHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.RequestUnion
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The complex continuation of an answered scalar

A ready input of the new scalar pays the ready input of the context for the same output. Its replies and its lifts
are read on the admitted evaluations of the context, and its lifted families are admitted with their histories.
Source: `03-separation.tex:78–112,132–172,187–205,1211–1287`; `04-calculus.tex:34–77,90–158,223–241,663–713,751–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

namespace AnsweredSetup

variable {Ctx : PacketData C} {P : ScalarAnswers Ctx.carrier Out growth} (S : AnsweredSetup Ctx P)
  (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (level : order = Ctx.coherenceOrder) (coherence : PacketCoherence Out order S.plan) (V : RoomComplexPathSupply C Ctx)

/-- The requests of the context whose evaluations are kept at a request of the new scalar. -/
def Reads (Q q : PacketRequest m n k b) : Prop :=
  PaysFiniteRequest Q q ∧ q.retainedJoins = Q.retainedJoins ∧
    (Ctx.plan q).working.taylorOrder ≤ (S.plan Q).working.taylorOrder

/-- The evaluated families of the new scalar which have an admitted evaluation of the context on the same inputs.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:93–122,223–241,663–713`. -/
def offers : DatumEvaluationRooms Out (S.datum regime prepare order coherence) where
  accepts Q _ A E := ∃ q, S.Reads Q q ∧ Nonempty (NativeSampleInput V q A fun i => S.same.symm.flag (E i).flag)

/-- What a ready input pays for the context. -/
def PaysContext (R Q : PacketRequest m n k b) : Prop :=
  PaysFiniteRequest (S.plan R).working Q ∧
    ∀ q, PaysFiniteRequest Q q → q.retainedJoins = Q.retainedJoins →
      V.ready (nativeAnchorDemand (S.answerPlan R).working) q

/-- The ready inputs of the new scalar. Source: `03-separation.tex:91–112,132–172,187–205,1211–1218`;
`04-calculus.tex:46–77,223–241,663–713`. -/
def preparation : FiniteComplexInputPreparation (S.datum regime prepare order coherence) (S.PaysContext V) :=
  FiniteComplexInputPreparation.choose fun R => by
    let base := finiteComplexInputPreparation (S.datum regime prepare order coherence)
    let N := nativeAnchorDemand (S.answerPlan R).working
    obtain ⟨q₀, ready₀⟩ := V.ready_exists N
    have joinsN : N.retainedJoins = R.retainedJoins := S.joins R
    have joins₀ : q₀.retainedJoins = R.retainedJoins := (V.ready_input_joins N q₀ ready₀).trans joinsN
    let demands := [q₀, (S.plan R).working]
    obtain ⟨keeps, pays⟩ := appendFiniteDemand_pays (base.demand R) demands
    have joins : (appendFiniteDemand (base.demand R) demands).retainedJoins = R.retainedJoins := by
      refine (appendFiniteDemand_retainedJoins demands fun U held => ?_).trans (base.joins R)
      rw [base.joins R]
      rcases List.mem_cons.mp held with rfl | held
      · exact joins₀.le
      · rw [List.mem_singleton.mp held]
        exact (S.plan_joins R).le
    refine ⟨appendFiniteDemand (base.demand R) demands, (base.pays R).trans keeps, joins, fun Q paid same => ?_⟩
    refine ⟨(base.prepared R Q (keeps.trans paid) same).1,
      (pays _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))).trans paid, fun q further kept => ?_⟩
    have all := ((pays q₀ List.mem_cons_self).trans paid).trans further
    exact V.ready_enlarge N q₀ q ready₀ all.refines (kept.trans (same.trans joins₀.symm)) all.buffers all.safe all.collar

variable {V}

include level in
/-- The lifts of the new scalar at the listed atoms.
Source: `03-separation.tex:78–112,142–172,187–205,1211–1287`; `04-calculus.tex:34–77,90–158,223–241,663–713,751–817`. -/
theorem sampleLifts {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready) (atMarks : ReadsAtMarks Ctx.carrier mark Out)
    (contextRooms : ∀ R ι (A : ControlledPacketTests F b (Ctx.plan R).working ι), Ctx.familyRooms R ι A →
      A.InAngularRooms ∧ Ctx.carrier.Carries A)
    (main : TerminalMarksFree Out.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l)) :
    (S.preparation regime prepare coherence V).SampleLifts (S.sampleRooms regime prepare order coherence)
      (evaluationRoomsWithExistingHistories (S.offers regime prepare coherence V)) := by
  intro R Q ready ι A E accepted _ room _ atoms jets μ
  obtain ⟨plan, native⟩ := ((S.preparation regime prepare coherence V).readiness ready).2
  rcases accepted with ⟨q, ⟨pays, joins, enough⟩, ⟨offer⟩⟩ | existing
  · obtain ⟨angular, carried⟩ := (S.sampleRooms regime prepare order coherence).family_of _ _ A room
    obtain ⟨K, H, names, lift⟩ := S.lifts_of_offer regime prepare level coherence marked atMarks contextRooms main
      backgrounds (S.offers regime prepare coherence V) (native q pays joins) enough A angular
      ((S.chart_carries Q A).mp carried) E offer atoms jets μ
    exact ⟨K, H, names, fun points anchor small far domain inside occurs nonreal incident ordinary =>
      lift points ⟨anchor, small, far, domain, inside, occurs, nonreal, incident, ordinary⟩⟩
  · let paid := plan.trans (plannedRequest_pays (S.plan Q))
    let B := fullRoomWeakenFamily A paid.refines A.commonBound le_rfl
    obtain ⟨angular, held⟩ := (S.sampleRooms regime prepare order coherence).family_of _ _ A room
    have admission : (S.datum regime prepare order coherence).Admits R B :=
      (familyAdmittedAt_zero _ B).mpr
        ⟨ControlledPacketTests.InAngularRooms.of_refines paid.refines (fun _ => rfl) angular,
          CarriedFamily.weaken held paid.refines fun _ => rfl⟩
    obtain ⟨K, lift⟩ := existing.accepted_lifts (R := R) (S.sampleRooms regime prepare order coherence)
      (S.offers regime prepare coherence V) paid admission
      ((S.plan_joins Q).trans (ready.2.trans (S.plan_joins R).symm)) (fun _ h => (List.not_mem_nil h).elim) jets atoms
    exact ⟨K, A.threshold, fun e held => ⟨e, held, rfl⟩,
      fun points anchor _ far _ inside _ _ _ _ => lift points anchor far inside⟩

/-- The replies of the new scalar at a ready input. Source: `03-separation.tex:91–112,132–147,187–205`;
`04-calculus.tex:46–77,95–127,223–241,663–713`. -/
theorem controlledReplies (forward : FullForwardData Ctx) (admissions : Ctx.WorkingAdmissions)
    (reads : ∀ Q, ∃ q, PaysFiniteRequest Q q ∧ q.retainedJoins = Q.retainedJoins ∧
      (Ctx.plan q).working.Refines ((S.plan Q).working.withItems (Ctx.plan q).working)) :
    (S.preparation regime prepare coherence V).ControlledReplies
      (S.sampleRooms regime prepare order coherence)
      (evaluationRoomsWithExistingHistories (S.offers regime prepare coherence V)) := by
  intro R Q ready ι A seed _ room taylor
  obtain ⟨_, native⟩ := ((S.preparation regime prepare coherence V).readiness ready).2
  obtain ⟨q, pays, joins, fits⟩ := reads Q
  obtain ⟨angular, carried⟩ := (S.sampleRooms regime prepare order coherence).family_of _ _ A room
  obtain ⟨O, offer, rooms, held, taylor', ordinary, anchors, cuts, grows, keeps⟩ :=
    S.reply_with_offer forward (native q pays joins) admissions fits A angular ((S.chart_carries Q A).mp carried) taylor seed
  exact ⟨O, Or.inl ⟨q, ⟨pays, joins, fits.2.2.2.2.2.2.2.2.2.1⟩, offer⟩, ⟨rooms, O.family, rfl, (S.chart_carries Q O.family).mpr held⟩, taylor', ordinary, anchors, cuts,
    fun L ext => grows L (ext.refines.trans (S.plan Q).refines), keeps⟩

include level in
/-- The datum of the new scalar has complex path lifts, once its context has them at the marks of the free paths and the
scalar is read there.
Source: `03-separation.tex:78–112,132–172,187–205,1211–1287`;
`04-calculus.tex:34–77,90–158,223–241,663–713,751–817`. -/
theorem complexPaths {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} (retained : RetainedContinuation Ctx mark)
    (forward : FullForwardData Ctx) (admissions : Ctx.WorkingAdmissions)
    (reads : ∀ Q, ∃ q, PaysFiniteRequest Q q ∧ q.retainedJoins = Q.retainedJoins ∧
      (Ctx.plan q).working.Refines ((S.plan Q).working.withItems (Ctx.plan q).working))
    (atMarks : ReadsAtMarks Ctx.carrier mark Out)
    (main : TerminalMarksFree Out.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l)) :
    Nonempty (RoomComplexPathSupply Out (S.datum regime prepare order coherence)) := by
  obtain ⟨V, marked⟩ := retained.continued
  exact ⟨(S.preparation regime prepare coherence V).toRoomComplexPathSupply _ _
    (S.controlledReplies regime prepare coherence forward admissions reads)
    (S.sampleLifts regime prepare level coherence marked atMarks retained.angular main backgrounds)⟩

#print axioms preparation
#print axioms sampleLifts
#print axioms controlledReplies
#print axioms complexPaths

end AnsweredSetup

end Hilbert16.CleanRoom.JointGrowth
