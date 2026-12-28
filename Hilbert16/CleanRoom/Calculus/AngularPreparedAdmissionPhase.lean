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
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWidePhase
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
/-! # Phase at the literal prepared admission

At an exact admission the carried Taylor estimates are already
available. The phase reader uses the actual marked evaluation on
that same family. Source: 02-flags.tex:581–630;
04-calculus.tex:42–77,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {carrier : FamilyCarrier C} {growth : PacketRequest m n k b → ℝ} {ι : Type}

/-- Read the horizontal phase using the Taylor control already carried
by the exact admission. -/
theorem horizontalPhase_belowSide_at_reservedAdmission
    (P : PreparedScalarAnswers carrier C growth) (a : P.Answer) (word : [] ∈ (P.working a).derivatives)
    (B : ControlledPacketTests F b (P.admission a) ι) (angular : B.InAngularRooms) (carried : carrier.Carries B)
    (E : ∀ i, PacketFlagEvaluation C (B.test i)) :
    ∃ (c U : ℝ) (far : RateThreshold m), CommonFar B far ∧ ∀ i sign (j : Fin m) z,
      z ∈ ((B.test i).geometry.room sign j).belowSide →
      (B.test i).workingAnchor - (P.working a).backstep < z.re →
      U ≤ z.re → far.Ready (B.test i).path z.re →
      |fderiv ℝ (fun w => (((B.test i).geometry.determination sign j).logarithm j w).im) z 1| ≤
        Real.exp (c * (B.test i).path.referenceLog j z.re) := by
  classical
  let A := P.reading a B
  let seed (i : ι) : PacketFlagEvaluation C (A.test i) :=
    weakenFlag (E i) (refines_replyReference (P.working a) (P.reserve_nonnegative a))
  obtain ⟨O, family, _, _, far, common, targets, _⟩ := P.reply a ι B angular carried seed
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

#print axioms horizontalPhase_belowSide_at_reservedAdmission

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
