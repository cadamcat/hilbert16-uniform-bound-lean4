import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorProduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeStarts
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialCertifiedStart
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRebaseOnPreparedReply
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Forward estimates and certified starts of scheduled members

A later start stays on the same recorded occurrence with the same
native projection. The original cutoff estimates give the forward
bounds of every admitted family of this datum.
Source: `03-separation.tex:91–112,142–147,1211–1299,1335–1354`;
`04-calculus.tex:34–77,223–241,704–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier Out}
  {growth : PacketRequest m n k b → ℝ} {near : Set (ComplexSpace n)} {ctx : PacketData C}
  {P : ScheduledScalarData carrier Out growth}
  (B : ScheduledNativePlan ctx P near) (advance : ScheduledNativeState.Continues ctx P)
  (regime : PacketRegimeWitness Out) (prepare : B.Rebases advance)

theorem certifiedStarts :
    CertifiedFamilyStartRestrictions (B.production advance regime prepare) := by
  apply certifiedStartRestrictions_of_cofinalTransport ctx.uniform_forward_anchors _ (B.base advance)
    (fun _ _ => Iff.rfl)
  intro h start anchor Q laterStart laterAnchor
  change ScheduledNativeState ctx P at h
  let moved := AnalyticNativeHistory.withStartRestriction h.toAnalyticNativeHistory Q laterStart laterAnchor
  let t : ScheduledNativeState ctx P :=
    ⟨moved, h.answer, h.working, h.fit, h.joins, (Q.controlled.tests ()).sidePower.trans_le h.power, h.ordinary⟩
  exact ⟨t, rfl, rfl⟩

theorem receipts (order : ℕ) (coherence : PacketCoherence Out order B.fitted)
    (lifts : Nonempty (RoomComplexPathSupply Out (B.datum advance regime prepare order coherence))) :
    DatumReceipts (B.datum advance regime prepare order coherence) := by
  refine ⟨lifts, B.certifiedStarts advance regime prepare,
    CertifiedFamilyRebaseDomains.of_rebaseWithRoomInclusions (B.rebaseDomains advance prepare), ?_⟩
  exact packetDatumOnReservedCarriedHistories_forward carrier regime B.fitted (fun R t h => (B.ordinary ctx R t h).2)
    order coherence (B.supply advance) (B.production advance regime prepare) growth rfl B.reserve B.reserve_nonnegative
    B.outputReplies (B.states advance).availability_growth (fun _ _ here => (List.not_mem_nil here).elim)

#print axioms certifiedStarts
#print axioms receipts

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan
