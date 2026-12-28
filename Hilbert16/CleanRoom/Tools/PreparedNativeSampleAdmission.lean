import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawClockFreeComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreePath
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreeRules
import Hilbert16.CleanRoom.Tools.JointLawRetunedSampleTest
import Hilbert16.CleanRoom.Tools.PreparedNativeSampleInput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The earlier admission of a native sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {ι : Type}

/-- Including the larger backstep in the earlier selection also pays any
smaller nonnegative admission at the same working request. -/
theorem PacketRequest.familyAdmission_refines_of_le (R : PacketRequest m n k b)
    {small large : ℝ} (nonnegative : 0 ≤ small) (larger : 0 ≤ large) (le : small ≤ large) :
    (R.familyAdmission small nonnegative).Refines (R.familyAdmission large larger) := by
  refine ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
    fun _ h => h, Set.Subset.rfl, le_rfl, le_rfl, ?_, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩
  change R.backstep + small ≤ R.backstep + large
  linarith

/-- One actual earlier reference pays both admissions. The intermediate
restriction has exactly the same literal reading. -/
theorem FamilyAdmittedAt.of_largerLiteral {chart : FamilyCarrier C} {R : PacketRequest m n k b}
    {small large : ℝ} (nonnegative : 0 ≤ small) (larger : 0 ≤ large) (le : small ≤ large)
    (B : ControlledPacketTests F b (R.familyAdmission large larger) ι)
    (angular : B.InAngularRooms) (held : chart.Carries B) :
    FamilyAdmittedAt chart (B.weaken (R.refines_familyAdmission larger) rfl) small := by
  let fit := R.familyAdmission_refines_of_le nonnegative larger le
  let cut := R.refines_familyAdmission nonnegative
  let wide := R.refines_familyAdmission larger
  let mid := B.weaken fit rfl
  have angularMid : mid.InAngularRooms := ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular
  have heldMid : chart.Carries mid := CarriedFamily.weaken held fit (fun _ => rfl)
  exact ⟨ControlledPacketTests.InAngularRooms.of_refines wide (fun _ => rfl) angular,
    CarriedFamily.weaken held wide (fun _ => rfl),
    ⟨nonnegative, ⟨⟨mid, ⟨angularMid, heldMid⟩, fun i => ((B.test i).weaken_trans cut fit).symm⟩⟩⟩⟩

#print axioms PacketRequest.familyAdmission_refines_of_le
#print axioms FamilyAdmittedAt.of_largerLiteral

end Hilbert16.Blueprint

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The selected native entrance accepts a literal family whose actual
reference pays the datum's reserve or a longer one. -/
theorem SupplyRooms.selected_on_larger_admission (rooms : SupplyRooms C D)
    (Q : PacketRequest m n k b) {ι : Type} {reserve : ℝ} (larger : 0 ≤ reserve)
    (covers : D.familyReserve Q ≤ reserve)
    (T : ControlledPacketTests F b ((D.plan Q).working.familyAdmission reserve larger) ι)
    (angular : T.InAngularRooms) (held : D.carrier.Carries T) :
    let input := T.weaken ((D.plan Q).working.refines_familyAdmission larger) rfl
    (∀ i, PacketFlagEvaluation C (input.test i)) → rooms.familyRoom Q ι input := by
  intro input seed
  exact rooms.selected_angular Q ι input
    (FamilyAdmittedAt.of_largerLiteral (D.familyReserve_nonnegative Q) larger covers T angular held) seed

#print axioms SupplyRooms.selected_on_larger_admission

end Hilbert16.InversePackets.DatumEstimates

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint
open private requestAtPositiveBackstep from Hilbert16.CleanRoom.Tools.JointLawRetunedSampleTest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

set_option maxHeartbeats 1300000 in
/-- Use a shorter common backstep on the same initial cuts.
Each retuned trial follows the free rules, keeps the independent
input and keeps its retained determinations. Only the numerical comparisons
are used, with a larger window in the common small-jet modulus.
Source: 02-flags.tex:288–336,581–630,793–834;
03-separation.tex:91–112,142–172; 04-calculus.tex:34–77,695–713. -/
theorem controlledSampleGeometry_onShorterBackstep (A : ControlledPacketTests F b R ι)
    (clockFree : A.threshold.ClockFree) (angular : A.InAngularRooms)
    (step : ℝ) (positive : 0 < step) (shorter : step ≤ R.backstep) :
    ∃ B : ControlledPacketTests F b (requestAtPositiveBackstep R step positive) ι,
      B.InAngularRooms ∧ B.threshold = A.threshold ∧
      (∀ i, (∃ h : (A.test i).path.start < (B.test i).path.anchor,
          (B.test i).path = (A.test i).path.retune (B.test i).path.anchor h ∧
          (B.test i).path.anchor ≤ (A.test i).path.anchor ∧
          (A.test i).path.anchor - (B.test i).path.anchor ≤ R.backstep - step ∧
          (B.test i).geometry.epsilon = (A.test i).geometry.epsilon ∧
          (B.test i).geometry.sideWeight = (A.test i).geometry.sideWeight ∧
          (B.test i).geometry.sidePower = (A.test i).geometry.sidePower ∧
          (B.test i).geometry.sideDefining = (A.test i).geometry.sideDefining) ∧
        (B.test i).path.freeLog = (A.test i).path.freeLog ∧
        (B.test i).path.referenceLog = (A.test i).path.referenceLog ∧ (B.test i).ordinary = (A.test i).ordinary ∧
        (B.test i).input = (A.test i).input ∧
        (B.test i).workingAnchor = (A.test i).workingAnchor - (R.backstep - step) ∧
        (B.test i).geometry.commonStart = (A.test i).geometry.commonStart ∧
        ∀ sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain ∧
          ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good ∧
          ((B.test i).geometry.room sign j).side = ((A.test i).geometry.room sign j).side ∧
          ((B.test i).geometry.determination sign j).logarithm = ((A.test i).geometry.determination sign j).logarithm ∧
          ((B.test i).geometry.determination sign j).background = ((A.test i).geometry.determination sign j).background) ∧
      ∀ N, OrdinaryTaylorControl A N → Nonempty (OrdinaryTaylorControl B N) := by
  choose test rules retuned free reference background ordinary input before tuning exceptional anchor starts
    constant order angles error logPower buffer sideWeight sidePower defining rooms charts using fun i =>
      PacketTest.retuneForShorterBackstep (A.test i) (A.free_rules i) step positive shorter
  let delay := R.backstep - step
  have wait : 0 ≤ delay := sub_nonneg.mpr shorter
  let ratio := 1 + delay / min 1 (Real.log 2)
  let factor := Real.exp delay * ratio
  have ratio_ge : 1 ≤ ratio := by
    have denominator : 0 < min 1 (Real.log 2) := lt_min one_pos (Real.log_pos (by norm_num))
    dsimp [ratio]
    linarith [div_nonneg wait denominator.le]
  have factor_ge : 1 ≤ factor := by
    dsimp [factor]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp wait) ratio_ge
  have bound : A.commonBound ≤ factor * A.commonBound := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right factor_ge A.commonBound_positive.le
  have cuts (i : ι) : (test i).workingAnchor - step = (A.test i).workingAnchor - R.backstep := by
    rw [anchor i]
    ring
  have close (i : ι) (u L : ℝ) (window : |u - (test i).path.anchor| ≤ L) :
      |u - (A.test i).path.anchor| ≤ L + delay := by
    calc
      _ = |(u - (test i).path.anchor) + ((test i).path.anchor - (A.test i).path.anchor)| := by
        congr 1
        ring
      _ ≤ |u - (test i).path.anchor| + |(test i).path.anchor - (A.test i).path.anchor| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonpos (sub_nonpos.mpr (before i))]
        linarith [tuning i]
  have growth : OrdinaryRoomGrowth test A.threshold := by
    obtain ⟨K, oldGrowth⟩ := A.ordinary_room_growth
    refine ⟨max 0 K * ratio, fun i sign j z inside after ready => ?_⟩
    have inOld := (charts i sign j).1 inside
    have oldReady := (A.threshold.ready_iff_of_clockFree clockFree (reference i) z.re).mp ready
    have oldPast : (A.test i).workingAnchor - R.backstep ≤ z.re := (cuts i) ▸ after
    have scaleEq : ((test i).geometry.determination sign j).scale j z =
        ((A.test i).geometry.determination sign j).scale j z := by
      unfold BandDetermination.scale
      rw [(charts i sign j).2.2.2.1]
    let scale := (((test i).geometry.determination sign j).scale j z).re
    have scaleNonneg : 0 ≤ scale := by
      have positiveRate := (test i).geometry.reference_positive sign j j z.re inside.1
      have control := (test i).geometry.retained_buffer sign j j z le_rfl inside
      exact (div_nonneg (Real.exp_pos _).le (by positivity)).trans control
    have oldNonneg : 0 ≤ scale + (A.test i).path.enteringExceptional j :=
      add_nonneg scaleNonneg ((A.test i).path.enteringExceptional_nonnegative j)
    have roomCost : scale + (A.test i).path.enteringExceptional j ≤
        ratio * (scale + (test i).path.enteringExceptional j) := by
      rw [mul_add]
      exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ratio_ge scaleNonneg)
        (exceptional i j)
    have original := oldGrowth i sign j z inOld oldPast oldReady
    rw [← scaleEq, ← ordinary i] at original
    exact (original.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) oldNonneg)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left roomCost (le_max_left 0 K))
  let B : ControlledPacketTests F b (requestAtPositiveBackstep R step positive) ι := {
    test := test
    ordinary_forward_strip := fun i z past forward width => by
      rw [starts i] at past
      rw [ordinary i] at width ⊢
      exact A.ordinary_forward_strip i z past ((cuts i) ▸ forward) width
    ordinary_room_width := fun i sign j z inside => by
      rw [ordinary i]
      exact A.ordinary_room_width i sign j z ((charts i sign j).1 inside)
    startFloor := A.startFloor
    start_floor := fun i sign j hj => by
      rw [(test i).geometry.common_start sign j, starts i, ← (A.test i).geometry.common_start sign j]
      exact (sub_le_sub_right (before i) _).trans (A.start_floor i sign j hj)
    anchorFloor := A.anchorFloor + delay
    anchor_floor := fun i => by linarith [A.anchor_floor i, tuning i]
    polylogBound := A.polylogBound
    polylog_bound := fun i => (logPower i).trans_le (A.polylog_bound i)
    bufferBound := A.bufferBound
    buffer_bound := fun i => (buffer i).trans_le (A.buffer_bound i)
    free_rules := rules
    cap_control := by
      intro d e c next before leading allFree ε positiveε
      obtain ⟨floor, holds⟩ := A.cap_control d e c next before leading allFree ε positiveε
      refine ⟨floor, fun i u start after => ?_⟩
      simpa only [FreePath.rate, reference i] using holds i u start ((cuts i) ▸ after)
    commonBound := factor * A.commonBound
    commonBound_positive := A.commonBound_positive.trans_le bound
    smallJets := fun L => A.smallJets (L + delay)
    threshold := A.threshold
    logarithm_comparisons := A.logarithm_comparisons
    speed_comparisons := A.speed_comparisons
    gap_comparisons := A.gap_comparisons
    speed_gap_comparisons := A.speed_gap_comparisons
    comparisons_diverge := fun i e used => (A.comparisons_diverge i e used).congr'
      (Eventually.of_forall fun u => e.1.eval_eq_of_clockFree (clockFree e used) (reference i).symm u)
    ordinary_jet_bound := fun i j a order u domain after => by
      rw [ordinary i] at domain ⊢
      exact (A.ordinary_jet_bound i j a order u domain ((cuts i) ▸ after)).trans bound
    positive_jet_small := fun L i j a positiveA order u domain after window => by
      rw [ordinary i] at domain ⊢
      exact A.positive_jet_small (L + delay) i j a positiveA order u domain ((cuts i) ▸ after) (close i u L window)
    backgroundControl := A.backgroundControl
    background_domain := fun i sign j l z hz =>
      A.background_domain i sign j l ⟨(charts i sign j).1 hz.1, (cuts i) ▸ hz.2⟩
    background_value := fun i sign j l z hz => by
      rw [(charts i sign j).2.2.2.2]
      exact A.background_value i sign j l ((charts i sign j).1 hz)
    background_reference := fun i sign j l u => by rw [background i]; exact A.background_reference i sign j l u
    background_bound := fun i sign j l => (A.background_bound i sign j l).trans bound
    geometry_bound := fun i => by
      rw [constant i]
      exact mul_le_mul_of_nonneg_left (A.geometry_bound i) (zero_le_one.trans factor_ge)
    geometry_error := A.geometry_error
    geometry_error_bound := fun i u after => by rw [error i]; exact A.geometry_error_bound i u ((cuts i) ▸ after)
    individual_return := fun U openU germ i => by rw [ordinary i]; exact A.individual_return U openU germ i
    ordinary_room_growth := growth
    ordinary_room_drift := by
      obtain ⟨K, oldDrift⟩ := A.ordinary_room_drift
      refine ⟨K, fun i sign j z inside after height => ?_⟩
      rw [ordinary i]
      exact oldDrift i sign j z ((charts i sign j).1 inside) ((cuts i) ▸ after) height
    ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrict id
      (fun i => congrArg OrdinaryTest.value (ordinary i)) (fun i => congrArg OrdinaryTest.real_reference (ordinary i))
      (fun i sign j _ hz => (charts i sign j).1 hz) le_rfl }
  obtain ⟨p, weight, h⟩ := angular
  have tuningReceipt (i : ι) : ∃ after : (A.test i).path.start < (test i).path.anchor,
      (test i).path = (A.test i).path.retune (test i).path.anchor after ∧
      (test i).path.anchor ≤ (A.test i).path.anchor ∧
      (A.test i).path.anchor - (test i).path.anchor ≤ R.backstep - step ∧
      (test i).geometry.epsilon = (A.test i).geometry.epsilon ∧
      (test i).geometry.sideWeight = (A.test i).geometry.sideWeight ∧
      (test i).geometry.sidePower = (A.test i).geometry.sidePower ∧
      (test i).geometry.sideDefining = (A.test i).geometry.sideDefining := by
    obtain ⟨after, kept⟩ := retuned i
    exact ⟨after, kept, before i, tuning i, angles i, sideWeight i, sidePower i, defining i⟩
  refine ⟨B, ⟨p, weight, fun i => rooms i p (h i)⟩, rfl,
    fun i => ⟨tuningReceipt i, free i, reference i, ordinary i, input i, anchor i, starts i,
      fun sign j => ⟨(charts i sign j).1, (charts i sign j).2.1, (charts i sign j).2.2.1,
        (charts i sign j).2.2.2.1, (charts i sign j).2.2.2.2⟩⟩, ?_⟩
  intro N T
  refine ⟨{
    constant := T.constant
    constant_positive := T.constant_positive
    smallJets := fun L => T.smallJets (L + delay)
    real_jet_bound := ?_
    positive_jet_small := ?_
    comparison := ?_ }⟩
  · intro i j a paid u domain past
    change (u : ℂ) ∈ (test i).ordinary.domain at domain
    change ‖realJet a (fun v => ((test i).ordinary.real_reference v j : ℂ)) u‖ ≤ T.constant
    rw [ordinary i] at domain ⊢
    exact T.real_jet_bound i j a paid u domain ((cuts i) ▸ past)
  · intro L i j a positiveA paid u domain past window
    change (u : ℂ) ∈ (test i).ordinary.domain at domain
    change ‖realJet a (fun v => ((test i).ordinary.real_reference v j : ℂ)) u‖ ≤ (T.smallJets (L + delay)).value u
    rw [ordinary i] at domain ⊢
    exact T.positive_jet_small (L + delay) i j a positiveA paid u domain ((cuts i) ▸ past) (close i u L window)
  · intro i sign band j u v point past
    change ‖(test i).ordinary.value ((u : ℂ) + Complex.I * v) j -
      realTaylor N (fun w => ((test i).ordinary.real_reference w j : ℂ)) u v‖ ≤ _
    rw [ordinary i]
    exact T.comparison i sign band j u v ((charts i sign band).1 point) ((cuts i) ▸ past)

#print axioms controlledSampleGeometry_onShorterBackstep

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open private requestAtPositiveBackstep from Hilbert16.CleanRoom.Tools.JointLawRetunedSampleTest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {N q W : PacketRequest m n k b} {ι : Type}

set_option maxHeartbeats 4000000 in
/-- Use the native control response on the retuned tests at the
original geometric cut. Its native domains and numerical ray
read back to the original visible test without imposing a delay at
the start of that ray.
Source: 03-separation.tex:91–112,142–172,187–205,1211–1218;
04-calculus.tex:34–77,95–127,223–241,695–713. -/
theorem admittedNativeReply_on_reserved_sample_cut (V : RoomComplexPathSupply C D)
    (ready : V.ready N q) (shorter : (D.plan q).working.backstep ≤ W.backstep)
    (pay : (D.plan q).working.Refines (W.withItems (D.plan q).working))
    (reserve : ℝ) (nonnegative : 0 ≤ reserve)
    (earlier : ControlledPacketTests F b (replyReferenceRequest W reserve nonnegative) ι)
    (angular : earlier.InAngularRooms) (held : D.carrier.Carries earlier) (forward : FullForwardData D)
    (coversReserve : D.familyReserve q ≤ reserve)
    (rates : CommonFar earlier earlier.threshold) :
    let A := earlier.weaken (refines_replyReference W nonnegative) rfl
    ∀ seed : ∀ i, PacketFlagEvaluation C (A.test i),
      Nonempty (ReservedNativeSampleCutReply V q A seed) := by
  intro A seed
  let native := (D.plan q).working
  let reference := replyReferenceRequest native reserve nonnegative
  let extra := replyReferenceRequest W reserve nonnegative
  have shorterEarlier : reference.backstep ≤ extra.backstep := by
    change native.backstep + reserve ≤ W.backstep + reserve
    linarith
  have payEarlier : reference.Refines
      ((requestAtPositiveBackstep extra reference.backstep reference.backstep_positive).withItems reference) := by
    obtain ⟨labels, joins, words, uses, side, epsilon, transitions, normalizations, jet, taylor, _, small, large, domain⟩ := pay
    exact ⟨labels, joins, words, uses, side, epsilon, transitions, normalizations, jet, taylor, le_rfl, small, large, domain⟩
  obtain ⟨B, Bangular, thresholds, read, Btaylor⟩ :=
    controlledSampleGeometry_onShorterBackstep earlier rates.clockFree angular
      reference.backstep reference.backstep_positive shorterEarlier
  let wide := B.withItems reference
  have heldB : D.carrier.Carries B := {
    tuned := fun i => by
      obtain ⟨⟨after, retuned, -⟩, -, -, -, -, working, -⟩ := read i
      rw [retuned]
      refine ((held.tuned i).retune _ after).mono (le_of_eq ?_)
      rw [working]
      change _ = _ - (extra.backstep - reference.backstep) - reference.backstep
      ring
    side_power := fun i => (read i).1.choose_spec.2.2.2.2.2.1.trans_le (held.side_power i)
    references := fun i t past => by
      obtain ⟨after, retuned, _⟩ := (read i).1
      have before : (earlier.test i).workingAnchor - extra.backstep < t := by
        have moved := (read i).2.2.2.2.2.1
        change (B.test i).workingAnchor - reference.backstep < t at past
        rw [moved] at past
        linarith
      have background : (B.test i).path.referenceBackground = (earlier.test i).path.referenceBackground := by
        rw [retuned]
        rfl
      rw [(read i).2.1, (read i).2.2.2.1, background]
      exact held.references i t before
    taylor := Btaylor W.taylorOrder held.taylor.some }
  have heldWide : D.carrier.Carries wide := ⟨heldB.tuned, heldB.side_power, heldB.references, heldB.taylor⟩
  let inputEarlier := fullRoomWeakenFamily wide payEarlier wide.commonBound le_rfl
  let visibleFit := refines_replyReference W nonnegative
  let fit := refines_replyReference native nonnegative
  let input := inputEarlier.weaken fit rfl
  have numericalNames : CommonFar input input.threshold := by
    intro e used
    exact rates e (thresholds ▸ used)
  have inputCut (i : ι) : (input.test i).workingAnchor - native.backstep =
      (A.test i).workingAnchor - W.backstep := by
    change (B.test i).workingAnchor - native.backstep = (earlier.test i).workingAnchor - W.backstep
    rw [(read i).2.2.2.2.2.1]
    change (earlier.test i).workingAnchor - ((W.backstep + reserve) - (native.backstep + reserve)) -
      native.backstep = (earlier.test i).workingAnchor - W.backstep
    ring
  have inputInside (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (here : z ∈ ((input.test i).geometry.room sign j).domain) :
      z ∈ ((A.test i).geometry.room sign j).domain := by
    have onWide := (wide.test i).weaken_domain_subset payEarlier ((inputEarlier.test i).weaken_domain_subset fit here)
    have past := (inputEarlier.test i).cut_lt_of_mem_weaken_domain fit here
    exact (earlier.test i).mem_weaken_domain visibleFit ((read i).2.2.2.2.2.2.2 sign j |>.1 onWide)
      (by
        change (A.test i).workingAnchor - W.backstep < z.re
        rw [← inputCut i]
        exact past)
  let flags (i : ι) : PacketFlagEvaluation C (input.test i) :=
    Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms (seed i)
      (show (A.test i).input = (input.test i).input from (read i).2.2.2.2.1.symm)
      (fun sign j z here => inputInside i sign j z here)
      (fun sign j l z => (congrFun (congrFun ((read i).2.2.2.2.2.2.2 sign j).2.2.2.2 z) l).symm)
      (fun sign j l z => (congrFun (congrFun ((read i).2.2.2.2.2.2.2 sign j).2.2.2.1 l) z).symm)
  have compared := forward.covers q input
  have heldEarlier : D.carrier.Carries inputEarlier :=
    CarriedFamily.weaken heldWide payEarlier (fun _ => rfl)
  have offered := V.rooms.selected_on_larger_admission q nonnegative coversReserve inputEarlier
    (ControlledPacketTests.InAngularRooms.of_refines payEarlier (fun _ => rfl) Bangular)
    heldEarlier flags
  obtain ⟨O, admitted, room, nativeTaylor, ordinaryTest, anchors, _, _, keeps⟩ :=
    V.controlled_response N q ready ι input flags compared offered
      (ordinaryTaylorControl_of_weaken fit (fun _ => rfl) heldEarlier.taylor).some
  have liftedStart (i : ι) :
      (A.test i).geometry.commonStart ≤ (O.family.test i).geometry.commonStart := by
    rw [(A.test i).geometry_backstep, (O.family.test i).geometry_backstep, ← inputCut i]
    exact sub_le_sub_right (anchors i) _
  have inputStart (i : ι) : (input.test i).geometry.commonStart = (A.test i).geometry.commonStart := by
    rw [(input.test i).geometry_backstep, (A.test i).geometry_backstep]
    exact inputCut i
  have referenceLog (i : ι) : (O.family.test i).path.referenceLog = (A.test i).path.referenceLog :=
    ((O.same_inputs i).2.1).symm.trans (read i).2.2.1
  have numerical : CommonFar A O.threshold := by
    intro e used
    obtain ⟨t, paid, equal⟩ := O.threshold_expressions e used
    rw [equal]
    exact numericalNames t paid
  refine ⟨{
    family := O.family
    evaluation := O.evaluation
    bounds := O.bounds
    accepted := admitted
    room := room
    taylor := nativeTaylor
    covers := ?_
    guard := O.threshold
    numerical := numerical
    rates := ?_
    comparisons := ?_
    free := fun i => ((O.same_inputs i).1).symm.trans (read i).2.1
    referenceLog := referenceLog
    referenceBackground := ?_
    temporary := ?_
    ordinary := fun i => ((O.same_inputs i).2.2.2.2.2).symm.trans (congrArg OrdinaryTest.value (read i).2.2.2.1)
    reference := ?_
    start := liftedStart
    inside := ?_
    angles := fun i => (funext fun j => keeps.1 i j).trans (read i).1.choose_spec.2.2.2.1
    sideWeight := fun i => (O.side_weight i).trans (read i).1.choose_spec.2.2.2.2.1
    sidePower := fun i => (O.side_power i).trans (read i).1.choose_spec.2.2.2.2.2.1
    defining := fun i sign j z present => (O.side_defining i sign j z present).trans
      (congrFun (congrFun (congrFun (read i).1.choose_spec.2.2.2.2.2.2 sign) j) z)
    marks := ?_
    contours := ?_
    ray := ?_ }⟩
  · intro e used
    obtain ⟨d, paid, equal⟩ := compared e used
    obtain ⟨t, ht, same⟩ := O.retained_threshold_expressions d paid
    exact ⟨t, ht, equal.trans same⟩
  · intro e used
    obtain ⟨t, paid, equal⟩ := O.family_threshold_expressions e used
    rw [equal]
    exact numericalNames t paid
  · intro e used
    obtain ⟨t, paid, equal⟩ := O.family_threshold_expressions e used
    exact ⟨t, thresholds ▸ paid, equal⟩
  · intro i
    obtain ⟨after, retuned, _⟩ := (read i).1
    have readBackground : (B.test i).path.referenceBackground = (A.test i).path.referenceBackground := by
      rw [retuned]
      rfl
    exact ((O.same_inputs i).2.2.1).symm.trans readBackground
  · intro i
    obtain ⟨after, retuned, anchorEarlier, bounded, _⟩ := (read i).1
    have anchor : (O.family.test i).path.anchor = (B.test i).path.anchor := (O.same_inputs i).2.2.2.2.1.symm
    have kept : (O.family.test i).path.uncappedAnchor = (B.test i).path.uncappedAnchor := (O.same_inputs i).2.2.2.1.symm
    refine ⟨anchor.symm ▸ after, anchor.trans_le anchorEarlier, ?_, kept.trans ?_⟩
    · rw [anchor]
      change (earlier.test i).path.anchor - (B.test i).path.anchor ≤ W.backstep - native.backstep
      change (earlier.test i).path.anchor - (B.test i).path.anchor ≤
        (W.backstep + reserve) - (native.backstep + reserve) at bounded
      linarith only [bounded]
    · change (B.test i).path.uncappedAnchor = fun j =>
        ((A.test i).path.uncappedAnchor j).map (fun c =>
          c * Real.exp ((O.family.test i).path.anchor - (A.test i).path.anchor))
      rw [anchor]
      exact congrArg FreePath.uncappedAnchor retuned
  · intro i
    exact (congrArg OrdinaryTest.real_reference (ordinaryTest i)).trans
      (congrArg OrdinaryTest.real_reference (read i).2.2.2.1)
  · intro i sign j z hz
    exact inputInside i sign j z (O.domain_subset i sign j hz)
  · intro i sign j
    exact O.lifts i sign j
  · intro i sign j u after
    have responsePast : ((O.family.test i).geometry.room sign j).start < u :=
      ((O.family.test i).geometry.common_start sign j).trans_lt after
    have sourcePast : ((input.test i).geometry.room sign j).start < u :=
      (((input.test i).geometry.common_start sign j).trans (inputStart i)).trans_lt
        ((liftedStart i).trans_lt after)
    have good := keeps.2 i sign j u responsePast sourcePast
    have side := O.side_eq i sign j u responsePast sourcePast
    have original := (read i).2.2.2.2.2.2.2 sign j
    exact ⟨good.trans (congrFun original.2.1 u), side.trans (congrFun original.2.2.1 u)⟩
  · intro i u after readyH sign
    have same := O.threshold.ready_iff_of_clockFree numerical.clockFree
      ((read i).2.2.1).symm u
    exact O.full_forward_ray i u ((inputCut i).symm ▸ after) (same.mp readyH) sign

#print axioms admittedNativeReply_on_reserved_sample_cut

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
