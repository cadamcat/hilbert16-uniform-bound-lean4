import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularCappedScalarCutoffs
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.PacketCalculus.CertifiedBackground
import Hilbert16.RequestRooms.AngularRooms
/-! # Continuation below an angular cap

A selected scalar continuation keeps the capped angles of its held
joins. The original later answer keeps the original join angles, so it
can be read under the cap without choosing a new finite truncation.
Source: 03-separation.tex:91–112,142–147,191–205;
04-calculus.tex:34–77,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ}

/-- Select a later answer below the cap, preserving the existing room
and the already selected angles whenever they are retained. -/
theorem PreparedScalarAnswers.later_after_capping (P : PreparedScalarAnswers carrier Out growth)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (a : P.Answer) (Q : PacketRequest m n k b)
    (later : LaterRequestExtension ((P.working a).lowerAngles cap positive) Q) :
    ∃ a' : P.Answer,
      PaysFiniteRequest Q ((P.working a').lowerAngles cap positive) ∧
      LaterRequestExtension ((P.working a).lowerAngles cap positive) ((P.working a').lowerAngles cap positive) ∧
      (P.working a').retainedJoins = Q.retainedJoins ∧
      (OrdinaryRoomFits Out (((P.working a).lowerAngles cap positive).withRoom Q.ordinary) Q →
        Q.ordinary.larger ⊆ (P.working a').ordinary.larger ∧
        OrdinaryRoomFits Out (((P.working a).lowerAngles cap positive).withRoom Q.ordinary)
          ((P.working a').lowerAngles cap positive)) := by
  classical
  let R := P.working a
  let lower (W : PacketRequest m n k b) := W.lowerAngles cap positive
  let native : PacketRequest m n k b := { Q with
    maximumJoinEpsilon := fun j => if j ∈ R.retainedJoins then R.maximumJoinEpsilon j else Q.maximumJoinEpsilon j
    maximumJoinEpsilon_positive := fun j => by
      split_ifs
      · exact R.maximumJoinEpsilon_positive j
      · exact Q.maximumJoinEpsilon_positive j }
  have nativeLater : LaterRequestExtension R native := by
    obtain ⟨⟨labels, joins, words, uses, side, angles, transitions, normalizations, jet, taylor, backstep,
      smaller, larger, domains⟩, _, buffers, safe, collar, norms, kept⟩ := later
    refine ⟨⟨labels, joins, words, uses, side, ?_, transitions, normalizations, jet, taylor, backstep,
      smaller, larger, domains⟩, ?_, buffers, safe, collar, norms, kept⟩
    · intro j
      by_cases held : j ∈ R.retainedJoins
      · simp [native, held]
      · simpa only [native, ite_eq_right held] using (angles j).trans (min_le_left _ _)
    · intro j held
      simp [native, held]
  obtain ⟨a', paid, laterNative, joins, fit⟩ := P.later a native nativeLater
  let W := P.working a'
  have keeps (j : Fin m) (held : j ∈ R.retainedJoins) : (lower R).maximumJoinEpsilon j = Q.maximumJoinEpsilon j :=
    le_antisymm (later.2.1 j held) (later.1.2.2.2.2.2.1 j)
  have payAngles (j : Fin m) : (lower W).maximumJoinEpsilon j ≤ Q.maximumJoinEpsilon j := by
    have angles := paid.refines.2.2.2.2.2.1 j
    by_cases held : j ∈ R.retainedJoins
    · rw [← keeps j held]
      change min (W.maximumJoinEpsilon j) (cap j) ≤ min (R.maximumJoinEpsilon j) (cap j)
      exact min_le_min_right _ (by simpa only [native, ite_eq_left held] using angles)
    · exact (min_le_left _ _).trans (by simpa only [native, ite_eq_right held] using angles)
  have payment : PaysFiniteRequest Q (lower W) := by
    obtain ⟨labels, joins, words, uses, side, _, transitions, normalizations, jet, taylor, backstep,
      smaller, larger, domains⟩ := paid.refines
    exact ⟨⟨labels, joins, words, uses, side, payAngles, transitions, normalizations, jet, taylor, backstep,
      smaller, larger, domains⟩, paid.buffers, paid.safe, paid.collar⟩
  have extension : LaterRequestExtension (lower R) (lower W) := by
    obtain ⟨⟨labels, joins, words, uses, side, angles, transitions, normalizations, jet, taylor, backstep,
      smaller, larger, domains⟩, keep, buffers, safe, collar, norms, kept⟩ := laterNative
    exact ⟨⟨labels, joins, words, uses, side, fun j => min_le_min_right _ (angles j), transitions, normalizations,
      jet, taylor, backstep, smaller, larger, domains⟩, fun j held => min_le_min_right _ (keep j held),
      buffers, safe, collar, norms, kept⟩
  refine ⟨a', payment, extension, joins, fun compatible => ?_⟩
  exact fit compatible

/-- The selected scalar reply can keep its own reserve and cuts when
its whole continuation is viewed below a smaller ceiling. -/
private theorem scalar_cutoffs_after_capping (P : PreparedScalarAnswers carrier Out growth)
    (shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (a : P.Answer) (ε : Fin m → ℝ) (paid : P.PreciseAtWithCutoffs a ε 0 0)
    {ι : Type}
    (B : ControlledPacketTests F b
      (replyReferenceRequest ((P.working a).lowerAngles cap positive) (P.reserve a) (P.reserve_nonnegative a)) ι)
    (angular : B.InAngularRooms) (carried : carrier.Carries B)
    (angles : ∀ i, (B.test i).geometry.epsilon = ε)
    (seed : ∀ i, PacketFlagEvaluation Out ((B.weaken
      (refines_replyReference ((P.working a).lowerAngles cap positive) (P.reserve_nonnegative a)) rfl).test i)) :
    ScalarReplyWithCutoffs (B.weaken
      (refines_replyReference ((P.working a).lowerAngles cap positive) (P.reserve_nonnegative a)) rfl)
      (WorkingCuts.onAngleCeiling (P.cuts a) ((P.working a).lowerAngles cap positive)) seed growth 0 0 := by
  let R := P.working a
  let Q := R.lowerAngles cap positive
  let original := P.admission a
  let U : ControlledPacketTests F b original ι :=
    packetFamilyOnOrdinaryRoomWithGeometry B R.ordinary R.retainedJoins original
      (PacketFamilyOrdinaryRange.of_box_subset B R.ordinary Subset.rfl)
      (fun i j => ((B.test i).join_epsilon_guard j).trans (min_le_left _ _))
  have inAngles : U.InAngularRooms := by
    obtain ⟨params, guard, rooms⟩ := angular
    exact ⟨params, guard, rooms⟩
  have within : carrier.Carries U := ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  let flags (i : ι) : PacketFlagEvaluation Out ((P.reading a U).test i) := { seed i with }
  have cutoff := paid ι U inAngles within angles flags
  have capOK : PacketFamilyJoinCeilings (P.reading a U) Q := by
    intro i j
    exact (B.test i).join_epsilon_guard j
  exact cutoff.onAngleCeiling shape Q capOK

/-- Cap the scalar answers at a common known ceiling, preserving the
actual list choice and all its reserved working cuts. -/
def PreparedScalarAnswers.withAngularCap (P : PreparedScalarAnswers carrier Out growth)
    (shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q)
    (cutoffs : ∀ a ε, P.PreciseAtWithCutoffs a ε 0 0)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    PreparedScalarAnswers carrier Out growth where
  Answer := P.Answer
  working a := (P.working a).lowerAngles cap positive
  cuts a := WorkingCuts.onAngleCeiling (P.cuts a) ((P.working a).lowerAngles cap positive)
  ordinary a := P.ordinary a
  background a := backgroundRoomFits_empty_of_reads (P.background a) Set.Subset.rfl (fun _ h => h) (fun _ h => h)
  later a Q extension := P.later_after_capping cap positive a Q extension
  reserve := P.reserve
  reserve_nonnegative := P.reserve_nonnegative
  reply a ι B angular carried seed := by
    obtain ⟨parameters, guard, controls⟩ := angular
    obtain ⟨O, _, _, same, planned, grows, far⟩ := scalar_cutoffs_after_capping P shape cap positive
      a parameters.epsilon (cutoffs a parameters.epsilon) B ⟨parameters, guard, controls⟩ carried (fun i => funext (controls i).1) seed
    exact ⟨O, same, planned, grows, far⟩

/-- At the capped working cut the obsolete larger angular bound is
unused by sources and remainders. -/
theorem PreparedScalarAnswers.withAngularCap_cutoffs (P : PreparedScalarAnswers carrier Out growth)
    (shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q)
    (cutoffs : ∀ a ε, P.PreciseAtWithCutoffs a ε 0 0)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    ∀ a ε, (P.withAngularCap shape cutoffs cap positive).PreciseAtWithCutoffs a ε 0 0 := by
  intro a ε ι B angular carried angles seed
  exact scalar_cutoffs_after_capping P shape cap positive a ε (cutoffs a ε) B angular carried angles seed

#print axioms PreparedScalarAnswers.later_after_capping
#print axioms PreparedScalarAnswers.withAngularCap
#print axioms PreparedScalarAnswers.withAngularCap_cutoffs

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
