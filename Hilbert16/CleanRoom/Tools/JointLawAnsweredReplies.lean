import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LegacyFamilyAdmission
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ReplyKeepsJoins
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawAdmittedNativeSampleCut
import Hilbert16.CleanRoom.Tools.JointLawAngularResponse
import Hilbert16.CleanRoom.Tools.JointLawAnsweredDatum
import Hilbert16.CleanRoom.Tools.JointLawAnsweredLifts
import Hilbert16.CleanRoom.Tools.JointLawAnsweredStates
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendMonomial
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawCutoffCoverage
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawNativeSampleInput
import Hilbert16.CleanRoom.Tools.JointLawNativeSampleReadback
import Hilbert16.CleanRoom.Tools.JointLawNativeSampleReadbackLifts
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawRetainOrdinary
import Hilbert16.CleanRoom.Tools.JointLawRetunedSampleDeterminations
import Hilbert16.CleanRoom.Tools.JointLawRetunedSampleTest
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvance
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
import Hilbert16.CleanRoom.Tools.JointLawVisibleNativeSampleAdvance
import Hilbert16.CleanRoom.Tools.JointLawVisibleNativeSampleAngular
import Hilbert16.CleanRoom.Tools.JointLawVisibleNativeSampleSource
import Hilbert16.FlagPaths.TaylorPoly
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.Family
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Differentiated
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Evaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.LabelGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Uniform
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # Replies of an answered scalar on admitted evaluations of the context

The context first answers a family on the same inputs. Its rooms give the tests on which the new scalar is
answered, and its evaluation stays available for the interpolation at samples of these tests.
Source: `03-separation.tex:91–112,132–172,187–205,1211–1218`; `04-calculus.tex:34–77,95–158,223–241,663–713`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open Hilbert16.InversePackets.DatumEstimates.ControlledResponse Hilbert16.CleanRoom.RateFamilyPreparation
open private requestAtPositiveBackstep from Hilbert16.CleanRoom.Tools.JointLawRetunedSampleTest
open private alignedInputEvaluation_jet from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- A plan whose controls lie in a request keeps this at its own backstep. -/
theorem controls_atOwnBackstep {native W : PacketRequest m n k b} (fit : native.Refines (W.withItems native)) :
    native.Refines ((requestAtPositiveBackstep W native.backstep native.backstep_positive).withItems native) := by
  obtain ⟨labels, joins, words, uses, side, epsilon, transitions, normalizations, jet, taylor, _, small, large, domain⟩ := fit
  exact ⟨labels, joins, words, uses, side, epsilon, transitions, normalizations, jet, taylor, le_rfl, small, large, domain⟩

namespace AnsweredSetup

variable {Ctx : PacketData C} {P : ScalarAnswers Ctx.carrier Out growth} (S : AnsweredSetup Ctx P)

set_option maxHeartbeats 2000000 in
/-- The answer of a working request on an angular family, together with an admitted evaluation of the context on the
same inputs; the answer keeps the joins of the family.
Source: `03-separation.tex:91–112,132–172,187–205,1211–1218`;
`04-calculus.tex:34–77,95–158,223–241,663–713`. -/
theorem reply_with_offer {V : RoomComplexPathSupply C Ctx} (forward : FullForwardData Ctx)
    {N Q q : PacketRequest m n k b} (ready : V.ready N q) (admissions : Ctx.WorkingAdmissions)
    (fits : (Ctx.plan q).working.Refines ((S.plan Q).working.withItems (Ctx.plan q).working)) {ι : Type}
    (A : ControlledPacketTests F b (S.plan Q).working ι) (angular : A.InAngularRooms) (held : Ctx.carrier.Carries A)
    (taylor : OrdinaryTaylorControl A (S.plan Q).working.taylorOrder)
    (seed : ∀ i, PacketFlagEvaluation Out (A.test i)) :
    ∃ O : FlagPacketResponse A seed,
      Nonempty (NativeSampleInput V q O.family fun i => S.same.symm.flag (O.evaluation i).flag) ∧
      O.family.InAngularRooms ∧ Ctx.carrier.Carries O.family ∧
      Nonempty (OrdinaryTaylorControl O.family (S.plan Q).working.taylorOrder) ∧
      (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧ PlannedCuts (S.plan Q) O ∧
      (∀ L, L.Refines (S.plan Q).working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧
      O.KeepsJoins := by
  obtain ⟨K, rates, regular⟩ :=
    rateGapOrdinaryGrowth_of_first_vertical A (firstVerticalComparison_of_derivativeTaylor A)
  let base := rateGapInput A K rates regular
  have numerical : CommonFar base base.threshold := rateGapInput_rates A rates regular
  have shorter : (Ctx.plan q).working.backstep ≤ (S.plan Q).working.backstep := fits.2.2.2.2.2.2.2.2.2.2.1
  let contextSeed (i : ι) : PacketFlagEvaluation C (base.test i) := S.same.symm.flag (seed i)
  -- the admitted evaluation of the context and its rooms on the original path
  obtain ⟨X⟩ := admittedNativeReply_on_shorter_sample_cut V ready admissions shorter (controls_atOwnBackstep fits)
    base angular ⟨held.tuned, held.side_power, held.references, held.taylor⟩ forward taylor numerical contextSeed
  obtain ⟨B₀⟩ := X.visibleSource shorter
  obtain ⟨B, rooms⟩ := B₀.inAngularRooms angular
  have advance : FlagSourceStartAdvance contextSeed B.flags X.guard := B.advance
  obtain ⟨Btaylor⟩ := B.taylor _ taylor
  have firstStart (i : ι) : (base.test i).geometry.commonStart ≤ (B.family.test i).geometry.commonStart :=
    (X.start i).trans (B.starts i).symm.le
  have heldB : Ctx.carrier.Carries B.family := held.on_paths id advance.sameInputs firstStart
    (fun i => (advance.sidePower i).trans_le (held.side_power i)) ⟨Btaylor⟩
  have input (i : ι) : (base.test i).input = (B.family.test i).input :=
    funext fun z => (advance.sameInputs i).input_eq z
  have read (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (here : z ∈ ((B.family.test i).geometry.room sign j).domain) :=
    (B.flags i).determinations_at_equal_input (contextSeed i) sign j (B.marks i sign j)
      (congrFun (input i) z).symm here (advance.inside i sign j here)
  let outFlags (i : ι) : PacketFlagEvaluation Out (B.family.test i) :=
    Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubroomsWithValues (T := base.test i) (seed i) (input i)
      (advance.inside i) (fun sign j l z here => (congrFun (read i sign j z here).2 l).symm)
      (fun sign j l z here => ((read i sign j z here).1 l).symm)
  have outAdvance : FlagSourceStartAdvance (A := base) (B := B.family) seed outFlags X.guard :=
    { advance.toSourceFamilyStartAdvance with
      cutoffDomain := fun _ _ => Set.Subset.rfl
      cutoffJet := fun i c word => congrFun (alignedInputEvaluation_jet (input i) ((seed i).cutoff c) Set.Subset.rfl) word
      lifts := fun _ _ _ => rfl }
  -- the answer on these rooms
  obtain ⟨O, cuts, keepsO, grows, _⟩ := S.replies Q ι B.family rooms heldB outFlags
  obtain ⟨T⟩ := narrowedResponse_exists O
  obtain ⟨U⟩ := T.uniformBounds_exists O.bounds.toUniformPacketBounds
  obtain ⟨bounds⟩ := T.differentiatedBounds_exists O.bounds U
  let after := T.toFlagResponse bounds
  let joined := outAdvance.response after
  let response := restoreResponse (rates := rates) (growth := regular) joined
  have keepsAfter : after.KeepsJoins := T.toFlagResponse_keepsJoins bounds keepsO
  have keepsJoined : joined.KeepsJoins := outAdvance.response_keepsJoins after keepsAfter
  have keepsResponse : response.KeepsJoins :=
    ⟨fun i j => keepsJoined.1 i j, fun i sign j u past original => keepsJoined.2 i sign j u past original⟩
  obtain ⟨parameters, paid, inside⟩ := rooms
  have angles := T.angular_of_keepsJoins parameters paid (fun i => (inside i).2.1) (fun i => (inside i).1) keepsO
  have starts (i : ι) : (B.family.test i).geometry.commonStart ≤ (response.family.test i).geometry.commonStart := by
    change (B.family.test i).geometry.commonStart ≤ (after.family.test i).geometry.commonStart
    rw [(B.family.test i).geometry_backstep, (after.family.test i).geometry_backstep]
    exact sub_le_sub_right (T.anchor_later i) _
  have retained : ∀ e ∈ B.family.threshold.comparisons, ∃ t ∈ response.family.threshold.comparisons, e.1 = t.1 := by
    intro e used
    obtain ⟨t, paid, equal⟩ := after.retained_threshold_expressions e used
    exact ⟨t, List.mem_append_left _ paid, equal⟩
  have offer : NativeSampleReadback V q response.family fun i => S.same.symm.flag (response.evaluation i).flag :=
    B.readback.recut after.same_inputs retained
      (fun i => (congrArg OrdinaryTest.real_reference (T.ordinary i)).symm) starts after.domain_subset
      (fun i sign j u past original =>
        ⟨keepsAfter.2 i sign j u past original, (after.contours i sign j u past original).2⟩)
      (fun i sign j => (after.lifts i sign j).trans (B.marks i sign j).symm)
  have anchors (i : ι) : (A.test i).workingAnchor ≤ (B.family.test i).workingAnchor := by
    have first := firstStart i
    rw [(base.test i).geometry_backstep, (B.family.test i).geometry_backstep] at first
    exact (sub_le_sub_iff_right _).mp first
  have later (i : ι) : (A.test i).workingAnchor ≤ (response.family.test i).workingAnchor :=
    (anchors i).trans (T.anchor_later i)
  exact ⟨response, ⟨offer.sampleInput⟩, angles, held.on_response response later ⟨T.taylor Btaylor⟩, ⟨T.taylor Btaylor⟩,
    fun i => (T.ordinary i).trans (B.ordinary i), later,
    ⟨fun t ht => (bounds.transition_cuts t ht).trans (cuts.1 t ht),
      fun l sign j t ht at_child => (bounds.background_cuts l sign j t ht at_child).trans (cuts.2 l sign j t ht at_child)⟩,
    fun L small => restoreResponse_growth joined L _ (T.labelGrowth L _ (grows L small)), keepsResponse⟩

#print axioms controls_atOwnBackstep
#print axioms reply_with_offer

end AnsweredSetup

end Hilbert16.CleanRoom.JointGrowth
