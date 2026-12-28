import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Tools.JointLawClockFreeComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreeRules
import Hilbert16.CleanRoom.Tools.JointLawRetunedSampleTest
import Hilbert16.RequestRooms.AngularRooms
/-! # A controlled native sample family at a shorter backstep -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint
open private requestAtPositiveBackstep from Hilbert16.CleanRoom.Tools.JointLawRetunedSampleTest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

set_option maxHeartbeats 1300000 in
/-- Use a shorter common backstep on the same initial cuts.
Each retuned trial follows the free rules, keeps the independent
input and retains its band lifts. Only the numerical comparisons
are used, with a larger window in the common small-jet modulus.
Source: 02-flags.tex:288–336,581–630,793–834;
03-separation.tex:91–112,142–172; 04-calculus.tex:34–77,695–713. -/
theorem controlledFamily_retuneForShorterBackstep (A : ControlledPacketTests F b R ι)
    (clockFree : A.threshold.ClockFree) (angular : A.InAngularRooms)
    (flags : ∀ i, PacketFlagEvaluation C (A.test i))
    (step : ℝ) (positive : 0 < step) (shorter : step ≤ R.backstep) :
    ∃ B : ControlledPacketTests F b (requestAtPositiveBackstep R step positive) ι,
      ∃ E : ∀ i, PacketFlagEvaluation C (B.test i),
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
        (B.test i).input = (A.test i).input ∧ (E i).lift = (flags i).lift ∧
        (B.test i).workingAnchor = (A.test i).workingAnchor - (R.backstep - step) ∧
        (B.test i).geometry.commonStart = (A.test i).geometry.commonStart ∧
        ∀ sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain ∧
          ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good ∧
          ((B.test i).geometry.room sign j).side = ((A.test i).geometry.room sign j).side) ∧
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
  let E (i : ι) : PacketFlagEvaluation C (B.test i) :=
    Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms (flags i) (input i).symm
      (fun sign j => (charts i sign j).1)
      (fun sign j l z => by rw [(charts i sign j).2.2.2.2])
      (fun sign j l z => by rw [(charts i sign j).2.2.2.1])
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
  refine ⟨B, E, ⟨p, weight, fun i => rooms i p (h i)⟩, rfl,
    fun i => ⟨tuningReceipt i, free i, reference i, ordinary i, input i, rfl, anchor i, starts i,
      fun sign j => ⟨(charts i sign j).1, (charts i sign j).2.1, (charts i sign j).2.2.1⟩⟩, ?_⟩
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

#print axioms controlledFamily_retuneForShorterBackstep

end Hilbert16.CleanRoom.JointGrowth
