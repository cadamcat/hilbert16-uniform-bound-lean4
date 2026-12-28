import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledReadyClasses
import Hilbert16.CleanRoom.Calculus.ScheduledReadyMember
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.ScheduledWorkingPlans
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawZeroCoefficients
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The reserve and working shape after fitting the ordinary room

One evaluation of the native plan fits the earlier reference. This
changes only the ordinary room of the chosen working request. Its
shape, order and retained angles are then fixed for the scalar read.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–241,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {ctx : PacketData C} {D : PacketData Out}
  {S : RoomComplexPathSupply Out D} {paths : RoomComplexPathSupply C ctx}
  {working : PacketRequest m n k b → PacketRequest m n k b}

/-- The prepared admission raises its Taylor jet demand and backstep,
leaving the other class data unchanged. -/
theorem nativeAnchorDemand_same {R R' : PacketRequest m n k b} (same : R.SameBeforeCeiling R')
    {r r' : ℝ} (pos : 0 ≤ r) (pos' : 0 ≤ r') :
    (nativeAnchorDemand (replyReferenceRequest R r pos)).SameBeforeCeiling
      (nativeAnchorDemand (replyReferenceRequest R' r' pos')) :=
  ⟨same.labels, same.retainedJoins, same.domainUses, same.derivatives, same.transitions,
    same.normalizations, congrArg₂ max same.taylorOrder same.jetOrder, same.taylorOrder,
    same.angularBufferPowers, same.safeIntervalLength, same.collarWindowConstant,
    same.ordinary, same.ordinaryDomainRequirements⟩

abbrev fittedDemand (D : PacketData Out) (working : PacketRequest m n k b → PacketRequest m n k b)
    (R : PacketRequest m n k b) :=
  nativeAnchorDemand (replyReferenceRequest (working R) (D.familyReserve R) (D.familyReserve_nonnegative R))

theorem SelectedPlanBounds.nativeShape (bounds : SelectedPlanBounds working D.familyReserve)
    (R Q : PacketRequest m n k b) (same : R.SameBeforeCeiling Q) :
    (fittedDemand D working R).SameBeforeCeiling (fittedDemand D working Q) := by
  obtain ⟨_, _, _, atClass⟩ := bounds R
  exact nativeAnchorDemand_same (atClass Q same).1 _ _

theorem SelectedPlanBounds.fitted (bounds : SelectedPlanBounds working D.familyReserve)
    (old : ScheduledPlanClasses ctx)
    (atRoom : ∀ R, (D.plan R).working =
      (working R).withRoom (ctx.plan (fittedDemand D working R)).working.ordinary) :
    ScheduledPlanClasses D := by
  intro R
  obtain ⟨limit, cap, pos, serve⟩ := bounds R
  obtain ⟨_, _, _, fixed⟩ := old (fittedDemand D working R)
  refine ⟨limit, cap, pos, fun Q same => ?_⟩
  obtain ⟨shape, reserve, angles⟩ := serve Q same
  have room := (fixed _ (bounds.nativeShape R Q same)).1.ordinary
  rw [atRoom R, atRoom Q, room]
  exact ⟨shape.withRoom _, reserve, angles⟩

theorem SelectedPlanBounds.reservedInputs (bounds : SelectedPlanBounds working D.familyReserve)
    (old : ScheduledPlanClasses ctx)
    (atRoom : ∀ R, (D.plan R).working =
      (working R).withRoom (ctx.plan (fittedDemand D working R)).working.ordinary)
    (parent : ScheduledHalfInputs paths)
    (ready : ∀ R Q, PreparedComplexReady D paths (fittedDemand D working) R Q → S.ready R Q)
    (germs : ZeroGermsAgree Out) :
    ScheduledPlanClasses D ∧ ScheduledHalfInputs S ∧ PreparedRetainedReplyInputsInReservedClasses D S := by
  have plans := bounds.fitted old atRoom
  have half : ScheduledHalfInputs S := by
    refine scheduledHalfInputs_of_context plans parent (fittedDemand D working) ?_ ?_ bounds.nativeShape ready
    · intro R
      have joins := D.availability.initial_joins R
      rw [atRoom] at joins
      exact joins
    · intro R
      rw [atRoom]
      rfl
  exact ⟨plans, half, (half.readyClasses plans).retained germs⟩

#print axioms SelectedPlanBounds.fitted
#print axioms SelectedPlanBounds.reservedInputs

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
