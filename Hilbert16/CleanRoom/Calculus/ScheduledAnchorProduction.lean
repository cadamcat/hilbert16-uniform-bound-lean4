import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedBoundedNativeProduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledCertifiedBackground
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnalyticPreparedRebase
import Hilbert16.CleanRoom.Tools.JointLawAnsweredStates
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.RequestRooms.AngularRooms
/-! # The common datum of a scheduled plan

Cofinal projection gives the certificates of aimed families, probes
and the actual members of a strip. Later choices are made on the
same availability as the original anchors.
Source: `03-separation.tex:91–112,142–147,1211–1299,1335–1354`;
`04-calculus.tex:34–77,223–241,704–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier Out}
  {growth : PacketRequest m n k b → ℝ} {near : Set (ComplexSpace n)} {ctx : PacketData C}
  {P : ScheduledScalarData carrier Out growth}
  (B : ScheduledNativePlan ctx P near) (advance : ScheduledNativeState.Continues ctx P)

abbrev Rebases : Prop :=
  P.ItemContinuation ∧
    PreparedCofinalAnalyticRebaseReplies (Out := Out) (Ctx := ctx) (V := B.supply advance) growth (B.base advance)

/-- An advance in the common start changes neither the scalar
occurrence nor its certified native projection. -/
theorem rebaseDomains (prepare : B.Rebases advance) :
    RebaseWithRoomInclusions (B.supply advance) ctx.uniform_forward_anchors.rateConstant growth
      (B.certified advance) True := by
  refine PreparedCofinalAnalyticRebaseReplies.rebaseWithDomains_withSidePower growth
    (base := B.base advance) (fun h => h.toAnalyticNativeHistory) (fun _ => rfl) (fun _ => rfl) ?_ prepare.2
  intro old h native request side
  change ScheduledNativeState ctx P at old
  change h.state.request = old.state.request at request
  change h.native = old.native at native
  let stored : ScheduledNativeState ctx P :=
    ⟨h, old.answer, request.trans old.working, by rw [request, native]; exact old.fit,
      by rw [request, native]; exact old.joins, by rw [native]; exact side.trans_le old.power,
      by rw [request]; exact old.ordinary⟩
  exact ⟨stored, rfl, rfl⟩

theorem rebase (prepare : B.Rebases advance) :
    CertifiedRebaseClause (B.supply advance) ctx.uniform_forward_anchors.rateConstant growth
      (B.certified advance) := by
  exact RebaseWithRoomInclusions.clause (B.rebaseDomains advance prepare)

/-- Each affine subspace's initial anchored tests register on the bounded native histories. -/
theorem subspace (d : ℕ) (M : Fin d → Fin n → ℝ) (R : PacketRequest m n k b) (T : PacketTargets Out (B.fitted R).working)
    (affine : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (B.fitted R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧ (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧ Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q j u, (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog j u ≤
          ctx.uniform_forward_anchors.rateConstant * (I.family.test q).path.rate j u) ∧
      (∀ L, L.GrowthExtension R → PacketLabelGrowth I.family I.evaluation L (growth L)) ∧
      ∃ history : ℕ → (B.supply advance).History, ∀ q,
        ((B.supply advance).state (history q)).request = (B.fitted R).working ∧
        HEq (((B.supply advance).state (history q)).family.test ()) (I.family.test q) ∧
        (((B.supply advance).state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ L, L.GrowthExtension R →
          PacketLabelGrowth ((B.supply advance).state (history q)).family ((B.supply advance).state (history q)).evaluation L (growth L) := by
  obtain ⟨I, history, exact, _⟩ := B.anchors R T d M affine
  refine ⟨I.anchors, ⟨I.profile⟩, I.ordinary, ⟨I.bounds⟩, ⟨I.geometry⟩, I.forward, I.rate,
    fun L ext => I.labelGrowth L (ext.refines.trans (B.fitted R).refines), history, fun q => ?_⟩
  have state : (B.supply advance).state (history q) = polynomialAnchorState I.anchors I.bounds q := exact q
  rw [state]
  exact ⟨rfl, HEq.rfl, rfl, fun L ext => polynomialAnchorState_growth I.anchors I.bounds q L _
    (I.labelGrowth L (ext.refines.trans (B.fitted R).refines))⟩

def production (regime : PacketRegimeWitness Out) (prepare : B.Rebases advance) :
    UniformForwardAnchorProduction Out B.fitted (B.supply advance) where
  targets _ := regime.targets_nonempty _
  growthBound := growth
  growthBound_sameShape := B.shape
  rateConstant := ctx.uniform_forward_anchors.rateConstant
  rateConstant_positive := ctx.uniform_forward_anchors.rateConstant_positive
  produce R T := by
    obtain ⟨I, _, _, bounds, geometry, forward, rate, grows, history, read⟩ :=
      B.subspace advance 0 Fin.elim0 R T fun _ j => Fin.elim0 j
    exact ⟨I, bounds, geometry, forward, rate, grows, history, read⟩
  next_growth := (B.states advance).availability_growth.next
  subspace_produce := B.subspace advance
  certified := B.certified advance
  certified_background _ A _ := B.selectedBackground advance A
  certified_background_later _ A _ := B.selectedBackgroundLater advance prepare.1 A
  certified_growth _ _ h := h.2
  forward_families := {
    successors := CertifiedRebaseClause.toCertifiedSuccessorGrowthClause _ _ _ _ (B.rebase advance prepare)
    probes := B.probes advance
    aimed := B.aimed advance
    rebase := B.rebase advance prepare }

theorem outputReplies :
    CarriedReservedWorkingReplies carrier B.fitted B.reserve B.reserve_nonnegative growth := by
  intro R ι A angular carried
  apply B.replies R ι A angular
  change CarriedFamily ctx.carrier.room ctx.carrier.background ctx.carrier.sidePower A
  rw [B.room, B.background, B.power]
  exact carried

def datum (regime : PacketRegimeWitness Out) (prepare : B.Rebases advance)
    (order : ℕ) (coherence : PacketCoherence Out order B.fitted) : PacketData Out :=
  packetDatumOnReservedCarriedHistories carrier regime B.fitted (fun R t h => (B.ordinary ctx R t h).2)
    order coherence (B.supply advance) (B.production advance regime prepare) growth rfl
    B.reserve B.reserve_nonnegative B.outputReplies

#print axioms rebaseDomains
#print axioms production
#print axioms datum

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan
