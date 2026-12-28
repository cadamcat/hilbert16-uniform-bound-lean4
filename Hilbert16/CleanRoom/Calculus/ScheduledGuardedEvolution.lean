import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledContextSelection
import Hilbert16.CleanRoom.Calculus.ScheduledGuardedAdvance
import Hilbert16.CleanRoom.Calculus.ScheduledGuardedRebase
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledSampleSupply
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarLater
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedChart
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnalyticPreparedRebase
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Continuation
/-! # Continuation of the paid native and sample states

At a held join the native projection keeps its items. The selected
scalar pays the announced demands. Every sample, including one on
an auxiliary supply, advances by the same construction. A certified
family instead uses the common displacement of its native projection.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,356–432,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier Out}
  {growth : PacketRequest m n k b → ℝ} {near : Set (ComplexSpace n)} {ctx : PacketData C}
  {P : ScheduledScalarData carrier Out growth}

/-- The closing conditions on histories at requests which retain the
previously chosen demands. -/
structure ScheduledNativePlan.PaidContinuations (B : ScheduledNativePlan ctx P near) : Prop where
  selected : P.ItemContinuation
  anchors : ∀ (h : ScheduledNativeState ctx P) R, LaterRequestExtension h.state.request R →
    HeldDemandsKept h.state.request R →
    ∃ t : ScheduledNativeState ctx P, PathContinuationBase h.state R t.state ∧
      (∀ sign j, j ∈ h.state.request.retainedJoins → j.val + 1 < m →
        ∀ z ∈ ((t.state.family.test ()).geometry.room sign j).collar,
          ((h.state.family.test ()).geometry.room sign j).start < z.re →
          z ∈ ((h.state.family.test ()).geometry.room sign j).collar) ∧
      R.collarWindowConstant ≤ t.state.request.collarWindowConstant
  samples : ∀ s, ScheduledSampleState.Recorded ctx P s →
    ∀ R, LaterRequestExtension s.request R → HeldDemandsKept s.request R →
    ∃ t, ScheduledSampleState.Recorded ctx P t ∧ PathContinuationBase s R t ∧
      (∀ sign j, j ∈ s.request.retainedJoins → j.val + 1 < m →
        ∀ z ∈ ((t.family.test ()).geometry.room sign j).collar,
          ((s.family.test ()).geometry.room sign j).start < z.re →
          z ∈ ((s.family.test ()).geometry.room sign j).collar) ∧
      R.collarWindowConstant ≤ t.request.collarWindowConstant
  families : ∀ step : ScheduledNativeState.Continues ctx P,
    PreparedCofinalAnalyticRebaseReplies (Out := Out) (Ctx := ctx) (V := B.supply step) growth (B.base step)

theorem ScheduledNativePlan.paidContinuations (B : ScheduledNativePlan ctx P near)
    (service : P.ItemContinuation) (domains : CertifiedFamilyRebaseDomains ctx.uniform_forward_anchors) :
    B.PaidContinuations := by
  have later := service.guarded
  refine ⟨service, B.guardedAdvance later, ?_, ?_⟩
  · rintro _ ⟨V, carried, h, rfl⟩ R extension held
    obtain ⟨t, next⟩ := B.guardedSampleAdvance V carried later h R extension held
    exact ⟨t.state, ⟨V, carried, t, rfl⟩, next⟩
  · intro step
    exact B.guardedRebase (availability := B.supply step) id (fun _ => rfl)
      (fun h => ⟨h, rfl, rfl⟩) later domains

theorem ScheduledPreparedListAnswers.paidMembers
    {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
    (S : ScheduledPreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q)
    (inside : ∀ e, (L e).core.realDomain ⊆ C.realDomain)
    (frame : ctx.carrier = V.carrier) (retained : RetainedContinuation ctx V.mark)
    (receipts : DatumReceipts ctx) (select : ∀ R, ScheduledContextAnswer S.toPreparedListAnswerData ctx R)
    (serve : S.toPreparedListAnswerData.EntryContinuations) (e : Fin v) :
    (S.toPreparedListAnswerData.selectedMemberPlan shape inside frame retained.histories select e).PaidContinuations :=
  ScheduledNativePlan.paidContinuations _ (by
    intro a Q extension held entries
    obtain ⟨next, pays, advance, joins, keep⟩ := serve.scalar shape e a.1 Q extension held entries
    exact ⟨(next, a.2), pays, advance, joins, keep⟩) receipts.2.2.1

#print axioms ScheduledNativePlan.paidContinuations
#print axioms ScheduledPreparedListAnswers.paidMembers

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
