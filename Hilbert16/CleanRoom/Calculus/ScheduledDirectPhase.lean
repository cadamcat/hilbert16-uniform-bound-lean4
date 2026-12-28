import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.GraphLogPhase
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawNativeTaylorOrder
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawWidePhase
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The horizontal phase at a scheduled working cut

Apply the own phase estimate to the earlier admission and read it
on the selected working cut. Only the empty word is required.
Source: `02-flags.tex:352–364,389–407,581–597`; `04-calculus.tex:34–77,101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}

set_option maxHeartbeats 1000000 in
/-- The selected answer reads the own phase at its literal cut. -/
theorem ScheduledScalarData.horizontalPhase {chart : FamilyCarrier C} {growth : PacketRequest m n k b → ℝ}
    (P : ScheduledScalarData chart C growth) (a : P.Answer) (word : [] ∈ (P.working a).derivatives) :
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
  obtain ⟨O, _, _, family, _, _, far, common, targets, _⟩ := P.reply a ι earlier rooms held seed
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

#print axioms ScheduledScalarData.horizontalPhase

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
