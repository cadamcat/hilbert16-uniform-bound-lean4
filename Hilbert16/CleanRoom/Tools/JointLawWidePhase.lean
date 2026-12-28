import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphLogPhase
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawNativeTaylorOrder
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The horizontal phase of a carried family below its sides

One answered request with the empty derivative word bounds the horizontal derivative of the own phase of every band
below its side, on each carried family which pays the controls of this request. The constant is common to the family.
Source: `02-flags.tex:352–364,389–407,581–597`; `04-calculus.tex:46–77,101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {W : PacketRequest m n k b} {ι : Type}

/-- The logarithms of a path are ordered where its gaps are nonnegative. -/
def orderedLogs (m : ℕ) : RateThreshold m :=
  ⟨((Finset.univ : Finset (Fin m × Fin m)).toList.filter fun p => decide (p.1 < p.2)).map fun p =>
    (.add (.logarithm p.1) (.mul (.constant (-1)) (.logarithm p.2)), 0)⟩

theorem orderedLogs_common (A : ControlledPacketTests F b W ι) : CommonFar A (orderedLogs m) := by
  intro e held
  obtain ⟨p, member, rfl⟩ := List.mem_map.mp held
  exact Or.inr (Or.inr (Or.inl ⟨p.1, p.2, of_decide_eq_true (List.mem_filter.mp member).2, rfl⟩))

theorem orderedLogs_le {P : FreePath F} {u : ℝ} (ready : (orderedLogs m).Ready P u) {i j : Fin m} (order : i ≤ j) :
    P.referenceLog j u ≤ P.referenceLog i u := by
  rcases order.eq_or_lt with rfl | strict
  · exact le_rfl
  have h := ready (.add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)), 0)
    (List.mem_map.mpr ⟨(i, j), List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), decide_eq_true strict⟩, rfl⟩)
  simp only [RateExpression.eval] at h
  linarith

set_option maxHeartbeats 1000000 in
/-- The horizontal phase below the sides of a carried family, from one answered request.
Source: `02-flags.tex:352–364,389–407,581–597`; `04-calculus.tex:46–77,101–127`. -/
theorem horizontalPhase_belowSide {chart : FamilyCarrier C} {growth : PacketRequest m n k b → ℝ}
    (P : ScalarAnswers chart C growth) (a : P.Answer) (word : [] ∈ (P.working a).derivatives)
    (B : ControlledPacketTests F b W ι) (angular : B.InAngularRooms) (carried : chart.Carries B)
    (E : ∀ i, PacketFlagEvaluation C (B.test i)) (fit : ControlFit (P.working a) W)
    (order : (P.working a).taylorOrder ≤ W.jetOrder) (range : PacketFamilyOrdinaryRange B (P.working a).ordinary) :
    ∃ (c U : ℝ) (far : RateThreshold m), CommonFar B far ∧ ∀ i sign (j : Fin m) z,
      z ∈ ((B.test i).geometry.room sign j).belowSide → (B.test i).workingAnchor - (P.working a).backstep < z.re →
      U ≤ z.re → far.Ready (B.test i).path z.re →
      |fderiv ℝ (fun w => (((B.test i).geometry.determination sign j).logarithm j w).im) z 1| ≤
        Real.exp (c * (B.test i).path.referenceLog j z.re) := by
  classical
  let read := testsAtControls (P.working a) B range
  let A : ControlledPacketTests F b (P.working a) ι := fullRoomWeakenFamily read fit.refines read.commonBound le_rfl
  have rooms : A.InAngularRooms := by
    obtain ⟨p, large, inside⟩ := testsAtControls_angular range angular
    exact ⟨p, fit.side.trans large, fun i => (inside i).weaken fit.refines⟩
  have held : chart.Carries A := {
    tuned := fun i => (carried.tuned i).mono (sub_le_sub_left fit.backstep _)
    side_power := carried.side_power
    references := fun i t past => carried.references i t ((sub_le_sub_left fit.backstep _).trans_lt past)
    taylor := ordinaryTaylorOnFittedCut read fit.refines order }
  let seed (i : ι) : PacketFlagEvaluation C (A.test i) :=
    weakenFlag (flagAtControls (P.working a) (range i) (E i)) fit.refines
  obtain ⟨O, family, _, _, far, common, targets, _⟩ := P.reply a ι A rooms held seed
  obtain ⟨c, _, phase⟩ := graph_horizontal_phase_on_served_bands O.bounds word
  obtain ⟨U, small⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)))
  let own : RateThreshold m := ⟨A.threshold.comparisons.filter fun e => decide (RateGapExpression e.1)⟩
  have ownCommon : CommonFar B own := fun e he => of_decide_eq_true (List.mem_filter.mp he).2
  refine ⟨c, U, ⟨(far.comparisons ++ own.comparisons) ++ (orderedLogs m).comparisons⟩,
    (CommonFar.append (fun e he => common e he) ownCommon).append (orderedLogs_common B), ?_⟩
  intro i sign j z below past late ready
  obtain ⟨first, ordered⟩ := (RateThreshold.ready_append ⟨far.comparisons ++ own.comparisons⟩ (orderedLogs m)).mp ready
  obtain ⟨readyFar, readyOwn⟩ := (RateThreshold.ready_append far own).mp first
  have start : (A.test i).geometry.commonStart < z.re := past
  have inside : z ∈ ((A.test i).geometry.room sign j).belowSide := ⟨⟨start, below.1.2⟩, below.2⟩
  have target : ForwardTarget A far i z :=
    ⟨past.le, fun e he shape => readyOwn e (List.mem_filter.mpr ⟨he, decide_eq_true shape⟩), readyFar⟩
  have window := (targets i z target).2
  have result := phase i sign j z
  generalize O.bounds.threshold = H at result window
  rw [family] at result window
  exact result inside ⟨past.le, window⟩ ((A.geometry_error_bound i z.re past.le).trans (small z.re late))
    fun l le => orderedLogs_le ordered le

#print axioms horizontalPhase_belowSide

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}

/-- The phase reader receives the admitted family and uses a strict guard
at the literal reading cut. -/
def HorizontalPhaseReader (chart : FamilyCarrier C) (admission reading : PacketRequest m n k b) : Prop :=
  ∀ {W : PacketRequest m n k b} (B : ControlledPacketTests F b W ι),
    B.InAngularRooms → chart.Carries B →
    (∀ i, PacketFlagEvaluation C (B.test i)) → ControlFit admission W →
    admission.taylorOrder ≤ W.jetOrder → PacketFamilyOrdinaryRange B admission.ordinary →
    ∃ (c U : ℝ) (far : RateThreshold m), CommonFar B far ∧ ∀ i sign (j : Fin m) z,
      z ∈ ((B.test i).geometry.room sign j).belowSide → (B.test i).workingAnchor - reading.backstep < z.re →
      U ≤ z.re → far.Ready (B.test i).path z.re →
      |fderiv ℝ (fun w => (((B.test i).geometry.determination sign j).logarithm j w).im) z 1| ≤
        Real.exp (c * (B.test i).path.referenceLog j z.re)

set_option maxHeartbeats 1000000 in
/-- The selected answer reads the own phase at its literal cut. -/
theorem horizontalPhase_belowSide_of_reserved {chart : FamilyCarrier C} {growth : PacketRequest m n k b → ℝ}
    (P : PreparedScalarAnswers chart C growth) (a : P.Answer) (word : [] ∈ (P.working a).derivatives) :
    HorizontalPhaseReader (ι := ι) chart (P.admission a) (P.working a) := by
  classical
  intro W B angular carried E fit order range
  let read := testsAtControls (P.admission a) B range
  let earlier : ControlledPacketTests F b (P.admission a) ι := fullRoomWeakenFamily read fit.refines read.commonBound le_rfl
  have rooms : earlier.InAngularRooms := by
    obtain ⟨p, large, inside⟩ := testsAtControls_angular range angular
    exact ⟨p, fit.side.trans large, fun i => (inside i).weaken fit.refines⟩
  have held : chart.Carries earlier := {
    tuned := fun i => (carried.tuned i).mono (sub_le_sub_left fit.backstep _)
    side_power := carried.side_power
    references := fun i t past => carried.references i t ((sub_le_sub_left fit.backstep _).trans_lt past)
    taylor := ordinaryTaylorOnFittedCut read fit.refines order }
  let A := P.reading a earlier
  let seed (i : ι) : PacketFlagEvaluation C (A.test i) :=
    weakenFlag (weakenFlag (flagAtControls (P.admission a) (range i) (E i)) fit.refines)
      (refines_replyReference (P.working a) (P.reserve_nonnegative a))
  obtain ⟨O, family, _, _, far, common, targets, _⟩ := P.reply a ι earlier rooms held seed
  obtain ⟨c, _, phase⟩ := graph_horizontal_phase_on_served_bands O.bounds word
  obtain ⟨U, small⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)))
  let own : RateThreshold m := ⟨A.threshold.comparisons.filter fun e => decide (RateGapExpression e.1)⟩
  have ownCommon : CommonFar B own := fun e he => of_decide_eq_true (List.mem_filter.mp he).2
  refine ⟨c, U, ⟨(far.comparisons ++ own.comparisons) ++ (orderedLogs m).comparisons⟩,
    (CommonFar.append (fun e he => common e he) ownCommon).append (orderedLogs_common B), ?_⟩
  intro i sign j z below past late ready
  obtain ⟨first, ordered⟩ := (RateThreshold.ready_append ⟨far.comparisons ++ own.comparisons⟩ (orderedLogs m)).mp ready
  obtain ⟨readyFar, readyOwn⟩ := (RateThreshold.ready_append far own).mp first
  have start : (A.test i).geometry.commonStart < z.re := past
  have inside : z ∈ ((A.test i).geometry.room sign j).belowSide := ⟨⟨start, below.1.2⟩, below.2⟩
  have target : ForwardTarget A far i z :=
    ⟨past.le, fun e he shape => readyOwn e (List.mem_filter.mpr ⟨he, decide_eq_true shape⟩), readyFar⟩
  have window := (targets i z target).2
  have result := phase i sign j z
  generalize O.bounds.threshold = H at result window
  rw [family] at result window
  exact result inside ⟨past.le, window⟩ ((A.geometry_error_bound i z.re past.le).trans (small z.re late))
    fun l le => orderedLogs_le ordered le

/-- The later tracked family delays the phase reading by at least the
backstep of its test. Every point read then lies past the shorter cut.
Source: `04-calculus.tex:42–77,223–241`. -/
theorem trackedPhase_past_readingCut (B₃ : ControlledPacketTests F b W ι)
    (B₅ : ControlledPacketTests F b R ι) (reading : PacketRequest m n k b)
    (ready U : ℝ)
    (start₅ : ∀ i, (B₃.test i).geometry.commonStart +
      max ready (max W.backstep (U + B₃.anchorFloor + W.backstep)) ≤ (B₅.test i).geometry.commonStart)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (here : z ∈ ((B₅.test i).geometry.room sign j).domain) :
    (B₃.test i).workingAnchor - reading.backstep < z.re := by
  let d := max ready (max W.backstep (U + B₃.anchorFloor + W.backstep))
  have gap : W.backstep ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have past := ((B₅.test i).geometry.common_start sign j).symm.trans_lt here.1
  have after : (B₃.test i).geometry.commonStart + d < z.re := (start₅ i).trans_lt past
  linarith [(B₃.test i).geometry_backstep, reading.backstep_positive]

#print axioms horizontalPhase_belowSide_of_reserved
#print axioms trackedPhase_past_readingCut

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
