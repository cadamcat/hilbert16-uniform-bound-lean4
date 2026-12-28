import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeAimed
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeProbes
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeStarts
import Hilbert16.CleanRoom.Tools.JointLawAnalyticPreparedRebase
import Hilbert16.CleanRoom.Tools.JointLawAnsweredHistories
import Hilbert16.CleanRoom.Tools.JointLawAnsweredStates
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialCertifiedStart
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRebaseOnPreparedReply
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
/-! # The datum of a scalar with answered requests

The anchors, probes, aimed families and later families of the context give those of the new scalar, with the
estimates of its answered requests. The later families are prepared on the context's later families.
Source: `03-separation.tex:91–112,142–172,191–205,1131–1166,1211–1299,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241,288–304,704–794`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : ScalarAnswers Ctx.carrier Out growth}

/-- A later start of a state on an answered request. Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77`. -/
theorem AnsweredHistory.onStartRestriction (h : AnsweredHistory Ctx.availability P) {start anchor : ℝ}
    (Q : PacketFamilyStartRestriction h.state.family h.state.evaluation h.state.bounds (fun _ => start) (fun _ => anchor))
    (laterStart : (h.state.family.test ()).geometry.commonStart ≤ start)
    (laterAnchor : (h.state.family.test ()).workingAnchor ≤ anchor) :
    ∃ h' : AnsweredHistory Ctx.availability P,
      h'.state = ⟨h.state.request, Q.controlled.family, Q.evaluation, Q.differentiated.bounds⟩ ∧ h'.native = h.native := by
  let moved := AnalyticNativeHistory.withStartRestriction h.toNative Q laterStart laterAnchor
  exact answeredHistory_of_native moved h.answer rfl h.fit h.joins

namespace AnsweredSetup

variable (S : AnsweredSetup Ctx P)

/-- The histories of the new scalar. -/
abbrev supply : PacketAvailability Out S.plan := S.states.availability

/-- The context's history below a history of the new scalar. -/
def base (h : S.supply.History) : Ctx.availability.History := AnsweredHistory.native h

/-- The selected families of the new scalar lie on cofinal parts of certified families of the context and have its
fixed growth. Source: `03-separation.tex:91–112,1211–1287`; `04-calculus.tex:288–304`. -/
def certified (R : PacketRequest m n k b)
    (T : SelectedHistoryFamily S.supply Ctx.uniform_forward_anchors.rateConstant R) : Prop :=
  Ctx.uniform_forward_anchors.CofinalTransportCertificate S.base T growth

/-- The later families of the new scalar, prepared on those of the context. -/
abbrev PreparedRebases : Prop :=
  PreparedCofinalAnalyticRebaseReplies (Out := Out) (Ctx := Ctx) growth (V := S.supply) S.base

variable {S}

theorem PreparedRebases.withDomains (prepare : S.PreparedRebases) :
    RebaseWithRoomInclusions S.supply Ctx.uniform_forward_anchors.rateConstant growth S.certified True :=
  PreparedCofinalAnalyticRebaseReplies.rebaseWithDomains growth AnsweredHistory.toNative (fun _ => rfl) (fun _ => rfl)
    (fun old h native request => answeredHistory_of_native h old.answer request
      (by rw [native]; exact old.fit) (by rw [native]; exact old.joins)) prepare

theorem PreparedRebases.clause (prepare : S.PreparedRebases) :
    CertifiedRebaseClause S.supply Ctx.uniform_forward_anchors.rateConstant growth S.certified :=
  prepare.withDomains.clause

variable (S)

/-- The probes of the context at the answers of the new scalar.
Source: `02-flags.tex:288–320`; `03-separation.tex:1146–1166,1288–1299`; `04-calculus.tex:46–77,717–785`. -/
theorem probes (K : Set (ComplexSpace n)) (compact : IsCompact K) (near : K ∈ nhds (fun j => (b j : ℂ))) :
    CertifiedRequestProbeGrowthClause S.supply Ctx.uniform_forward_anchors.rateConstant growth S.certified K := by
  refine analyticProbesOnNativeRoom Ctx S.carried S.answerPlan growth S.same S.joins S.answerReplies S.shape
    (fun E => S.same.flag E) (fun _ => rfl) S.base ?_ K compact near
  intro R O small large h request fit joins
  obtain ⟨a, atRoom⟩ := S.rooms (S.first R) O small large
  have eq : h.state.request = P.working a := request.trans atRoom.symm
  exact answeredHistory_of_native h a eq (eq ▸ ControlFit.of_refines fit) (eq ▸ joins)

/-- The aimed families of the context at the plans of the new scalar.
Source: `02-flags.tex:288–336,429–487`; `03-separation.tex:1131–1166,1288–1299`; `04-calculus.tex:704–794`. -/
theorem aimed : CertifiedAimedGrowthClause S.supply Ctx.uniform_forward_anchors.rateConstant growth S.certified :=
  analyticAimedOnNativeRoom Ctx S.carried S.answerPlan growth S.replies S.nativeTargets (fun _ _ => rfl) (fun _ _ => rfl)
    S.same.firstBand (fun _ {_} E => S.same.flag E) (fun _ {_} _ => rfl) S.base
    (fun R h request native => S.store_plan R h request native)

/-- All family clauses. -/
theorem families (prepare : S.PreparedRebases) :
    ForwardFamilyClauses S.supply Ctx.uniform_forward_anchors.rateConstant growth S.certified :=
  ⟨CertifiedRebaseClause.toCertifiedSuccessorGrowthClause S.supply _ growth S.certified prepare.clause,
    S.probes, S.aimed, prepare.clause⟩

/-- The anchors of the context for targets in an affine ordinary subspace.
Source: `03-separation.tex:78–112,1211–1287,1335–1381`; `04-calculus.tex:34–77,288–304,704–794`. -/
theorem subspace (d : ℕ) (M : Fin d → Fin n → ℝ) (R : PacketRequest m n k b) (T : PacketTargets Out (S.plan R).working)
    (affine : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (S.plan R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧ (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧ Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q j u, (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog j u ≤
          Ctx.uniform_forward_anchors.rateConstant * (I.family.test q).path.rate j u) ∧
      (∀ L, L.GrowthExtension R → PacketLabelGrowth I.family I.evaluation L (growth L)) ∧
      ∃ history : ℕ → S.supply.History, ∀ q,
        (S.supply.state (history q)).request = (S.plan R).working ∧
        HEq ((S.supply.state (history q)).family.test ()) (I.family.test q) ∧
        ((S.supply.state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ L, L.GrowthExtension R →
          PacketLabelGrowth (S.supply.state (history q)).family (S.supply.state (history q)).evaluation L (growth L) := by
  obtain ⟨I, history, exact⟩ := S.anchors R T d M affine
  refine ⟨I.anchors, ⟨I.profile⟩, I.ordinary, ⟨I.bounds⟩, ⟨I.geometry⟩, I.forward, I.rate,
    fun L ext => I.labelGrowth L (ext.refines.trans (S.plan R).refines), history, fun q => ?_⟩
  have state : S.supply.state (history q) = polynomialAnchorState I.anchors I.bounds q := exact q
  rw [state]
  exact ⟨rfl, HEq.rfl, rfl, fun L ext => polynomialAnchorState_growth I.anchors I.bounds q L _
    (I.labelGrowth L (ext.refines.trans (S.plan R).refines))⟩

/-- The uniform anchor production of the new scalar.
Source: `03-separation.tex:78–112,1131–1166,1211–1287,1335–1392`; `04-calculus.tex:34–77,288–304,704–794`. -/
def production (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases) :
    UniformForwardAnchorProduction Out S.plan S.supply where
  targets _ := regime.targets_nonempty _
  growthBound := growth
  growthBound_sameShape := S.shape
  rateConstant := Ctx.uniform_forward_anchors.rateConstant
  rateConstant_positive := Ctx.uniform_forward_anchors.rateConstant_positive
  produce R T := by
    obtain ⟨I, _, _, bounds, geometry, forward, rate, grows, history, read⟩ :=
      S.subspace 0 Fin.elim0 R T fun _ j => Fin.elim0 j
    exact ⟨I, bounds, geometry, forward, rate, grows, history, read⟩
  next_growth := S.states.availability_growth.next
  subspace_produce := S.subspace
  certified := S.certified
  certified_background R T _ := by
    have answered : P.working (AnsweredHistory.answer (T.history 0)) = R := T.request 0
    exact answered ▸ P.background _
  certified_background_later R T _ Q later _ fit := by
    have paid (a : P.Answer) (answered : P.working a = R) : BackgroundRoomFits Out (R.withRoom Q.ordinary) Q := by
      subst answered
      exact P.later_background a later fit
    exact paid _ (T.request 0)
  certified_growth _ _ h := h.2
  forward_families := S.families prepare

variable (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases) (order : ℕ)
  (coherence : PacketCoherence Out order S.plan)

/-- The datum of the new scalar on its answered requests.
Source: `03-separation.tex:91–112,132–172,1131–1166,1211–1299,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241`. -/
def datum : PacketData Out :=
  packetDatumOnCarriedHistories S.chart regime S.plan S.plan_ordinary order coherence S.supply
    (S.production regime prepare) growth rfl (S.replies.planned S.same S.plan_box)

/-- The receipts of the datum, up to its complex path lifts.
Source: `03-separation.tex:91–112,142–147,191–205`; `04-calculus.tex:46–77,95–158,288–304`. -/
theorem receipts (lifts : Nonempty (RoomComplexPathSupply Out (S.datum regime prepare order coherence))) :
    DatumReceipts (S.datum regime prepare order coherence) := by
  refine ⟨lifts, ?_, CertifiedFamilyRebaseDomains.of_rebaseWithRoomInclusions prepare.withDomains,
    packetDatumOnCarriedHistories_forward S.chart regime S.plan S.plan_ordinary order coherence
      S.supply (S.production regime prepare) growth rfl (S.replies.planned S.same S.plan_box) S.states.availability_growth S.plan_rates⟩
  apply certifiedStartRestrictions_of_cofinalTransport Ctx.uniform_forward_anchors _ S.base (fun _ _ => Iff.rfl)
  intro h start anchor Q laterStart laterAnchor
  exact AnsweredHistory.onStartRestriction h Q laterStart laterAnchor

#print axioms families
#print axioms production
#print axioms datum
#print axioms receipts

end AnsweredSetup

end Hilbert16.CleanRoom.JointGrowth
