import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedBoundedNativeRebases
import Hilbert16.CleanRoom.Calculus.PreparedCarriedNativeHistories
import Hilbert16.CleanRoom.Calculus.PreparedCarriedNativeTargets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnsweredHistories
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRebaseOnPreparedReply
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
/-! # Forward production and packet data on the bounded native availability -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)

/-- Each affine subspace's initial anchored tests register on the bounded native histories. -/
theorem nativeBoundedSubspace (d : ℕ) (M : Fin d → Fin n → ℝ) (R : PacketRequest m n k b) (T : PacketTargets Out (S.plan R).working)
    (affine : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (S.plan R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧ (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧ Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q j u, (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog j u ≤
          Ctx.uniform_forward_anchors.rateConstant * (I.family.test q).path.rate j u) ∧
      (∀ L, L.GrowthExtension R → PacketLabelGrowth I.family I.evaluation L (growth L)) ∧
      ∃ history : ℕ → S.nativeBoundedStates.availability.History, ∀ q,
        (S.nativeBoundedStates.availability.state (history q)).request = (S.plan R).working ∧
        HEq ((S.nativeBoundedStates.availability.state (history q)).family.test ()) (I.family.test q) ∧
        ((S.nativeBoundedStates.availability.state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ L, L.GrowthExtension R →
          PacketLabelGrowth (S.nativeBoundedStates.availability.state (history q)).family (S.nativeBoundedStates.availability.state (history q)).evaluation L (growth L) := by
  obtain ⟨I, stored, exact, native⟩ := S.anchors_with_nativeBounds R T d M affine
  let history (q : ℕ) : S.nativeBoundedStates.availability.History := ⟨stored q, (native q).2⟩
  refine ⟨I.anchors, ⟨I.profile⟩, I.ordinary, ⟨I.bounds⟩, ⟨I.geometry⟩, I.forward, I.rate,
    fun L ext => I.labelGrowth L (ext.refines.trans (S.plan R).refines), history, fun q => ?_⟩
  have state : S.nativeBoundedStates.availability.state (history q) = polynomialAnchorState I.anchors I.bounds q := exact q
  rw [state]
  exact ⟨rfl, HEq.rfl, rfl, fun L ext => polynomialAnchorState_growth I.anchors I.bounds q L _
    (I.labelGrowth L (ext.refines.trans (S.plan R).refines))⟩

/-- The bounded native availability supplies the certified forward production of the scalar. -/
def nativeBoundedProduction (regime : PacketRegimeWitness Out) (prepare : S.NativeBoundedPreparedRebases) :
    UniformForwardAnchorProduction Out S.plan S.nativeBoundedStates.availability where
  targets _ := regime.targets_nonempty _
  growthBound := growth
  growthBound_sameShape := S.shape
  rateConstant := Ctx.uniform_forward_anchors.rateConstant
  rateConstant_positive := Ctx.uniform_forward_anchors.rateConstant_positive
  produce R T := by
    obtain ⟨I, _, _, bounds, geometry, forward, rate, grows, history, read⟩ :=
      S.nativeBoundedSubspace 0 Fin.elim0 R T fun _ j => Fin.elim0 j
    exact ⟨I, bounds, geometry, forward, rate, grows, history, read⟩
  next_growth := S.nativeBoundedStates.availability_growth.next
  subspace_produce := S.nativeBoundedSubspace
  certified := S.nativeBoundedCertified
  certified_background R T _ := by
    have answered : P.working (T.history 0).1.answer = R := T.request 0
    exact answered ▸ P.background _
  certified_background_later R T _ Q later _ fit := by
    have paid (a : P.Answer) (answered : P.working a = R) : BackgroundRoomFits Out (R.withRoom Q.ordinary) Q := by
      subst R
      exact P.later_background a later fit
    exact paid (T.history 0).1.answer (T.request 0)
  certified_growth _ _ h := h.2
  forward_families := {
    successors := CertifiedRebaseClause.toCertifiedSuccessorGrowthClause _ _ _ _ (prepare.clause S)
    probes := S.nativeBoundedProbes
    aimed := S.nativeBoundedAimed
    rebase := prepare.clause S }

/-- All the selected replies, anchor families, and successors use the bounded native availability. -/
def nativeBoundedDatum (regime : PacketRegimeWitness Out) (prepare : S.NativeBoundedPreparedRebases)
    (order : ℕ) (coherence : PacketCoherence Out order S.plan) : PacketData Out :=
  packetDatumOnReservedCarriedHistories S.chart regime S.plan S.plan_ordinary order coherence S.nativeBoundedStates.availability
    (S.nativeBoundedProduction regime prepare) growth rfl S.reserve S.reserve_nonnegative S.outputReplies

theorem nativeBoundedDatum_histories (regime : PacketRegimeWitness Out) (prepare : S.NativeBoundedPreparedRebases)
    (order : ℕ) (coherence : PacketCoherence Out order S.plan) :
    let data := S.nativeBoundedDatum regime prepare order coherence
    CarriedHistories data data.pathSupply := by
  refine carriedHistories_of_answeredNativeBounds (data := S.nativeBoundedDatum regime prepare order coherence)
    (P := P) S.same rfl S.nativeBoundedStates.availability ?_
  intro h
  change {h : PreparedAnsweredHistory Ctx.availability P // h.NativeBounds} at h
  exact ⟨Ctx.availability, S.carried, h.1, rfl, h.2⟩

theorem nativeBoundedDatum_receipts (regime : PacketRegimeWitness Out) (prepare : S.NativeBoundedPreparedRebases)
    (order : ℕ) (coherence : PacketCoherence Out order S.plan)
    (lifts : Nonempty (RoomComplexPathSupply Out (S.nativeBoundedDatum regime prepare order coherence))) :
    DatumReceipts (S.nativeBoundedDatum regime prepare order coherence) := by
  refine ⟨lifts, S.nativeBoundedStartRestrictions (S.nativeBoundedProduction regime prepare) (fun _ _ => Iff.rfl),
    CertifiedFamilyRebaseDomains.of_rebaseWithRoomInclusions (prepare.withDomains S), ?_⟩
  exact packetDatumOnReservedCarriedHistories_forward S.chart regime S.plan S.plan_ordinary order coherence
    S.nativeBoundedStates.availability (S.nativeBoundedProduction regime prepare) growth rfl
    S.reserve S.reserve_nonnegative S.outputReplies S.nativeBoundedStates.availability_growth S.plan_rates

#print axioms nativeBoundedSubspace
#print axioms nativeBoundedProduction
#print axioms nativeBoundedDatum_histories
#print axioms nativeBoundedDatum_receipts

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup
