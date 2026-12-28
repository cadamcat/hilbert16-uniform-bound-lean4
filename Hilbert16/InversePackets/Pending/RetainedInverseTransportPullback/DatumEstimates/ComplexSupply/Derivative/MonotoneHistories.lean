import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinLoose
import Hilbert16.Blueprint.Pending.LaterWordJoinRefinesRight
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHeldPreparation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponseInput
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-! # Bounded histories on monotone derivative plans

Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

theorem derivativeMonotoneSrc_growthExtension (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    R.GrowthExtension (derivativeMonotoneSrc K R) :=
  ⟨(derivativeMonotoneControlPlan K R).refines, rfl, Finset.Subset.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Raising the side weight keeps refinement. -/
private theorem PacketRequest_Refines_raiseSideWeight {L R : PacketRequest m n k b} (h : L.Refines R)
    (W : ℝ) : (L.raiseSideWeight W).Refines (R.raiseSideWeight W) := by
  rcases h with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hT, hb, hs, hg⟩
  exact ⟨hl, hj, hd, hu, max_le_max hw le_rfl, he, ht, hn, hjet, hT, hb, hs, hg⟩

theorem derivativeMonotoneRaised_refines (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    R.Refines (derivativeMonotoneRaised D K R) :=
  (derivativeMonotoneControlPlan K R).refines.trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines

theorem derivativeMonotoneRaised_growthExtension (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    R.GrowthExtension (derivativeMonotoneRaised D K R) :=
  (derivativeMonotoneSrc_growthExtension K R).trans (PacketRequest.growthExtension_raiseSideWeight _ _)

structure DerivativeMonotoneHistory (D : PacketData C) (K : DerivativeConstruction C S slot) where
  request : PacketRequest m n k b
  baseHistory : D.availability.History
  prep_refines : (K.evaluationMap.prepare (derivativeMonotoneRaised D K request)).Refines
    (D.availability.state baseHistory).request
  joins_eq : (D.availability.state baseHistory).request.retainedJoins = request.retainedJoins
  growth : PacketLabelGrowth (D.availability.state baseHistory).family
    (D.availability.state baseHistory).evaluation
    (K.evaluationMap.prepare (derivativeMonotoneRaised D K request))
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K request)))

namespace DerivativeMonotoneHistory

variable {D : PacketData C} {K : DerivativeConstruction C S slot}

def workingRequest (h : DerivativeMonotoneHistory D K) : PacketRequest m n k b :=
  (derivativeMonotoneRaised D K h.request).overlay (D.availability.state h.baseHistory).request

def family (h : DerivativeMonotoneHistory D K) : ControlledPacketTests F b h.workingRequest Unit :=
  (D.availability.state h.baseHistory).family.weaken
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans h.prep_refines)) rfl

def evaluation (h : DerivativeMonotoneHistory D K) :
    ∀ u, PacketEvaluation K.core (h.family.test u) :=
  fun u => K.evaluationMap.evaluateOverlay h.prep_refines
    ((D.availability.state h.baseHistory).evaluation u)

theorem side (h : DerivativeMonotoneHistory D K) :
    K.evaluationMap.sideNeed (derivativeMonotoneRaised D K h.request)
        (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K h.request))) ≤
      (derivativeMonotoneRaised D K h.request).minimumSideWeight := by
  change K.evaluationMap.sideNeed ((derivativeMonotoneSrc K h.request).raiseSideWeight _) _ ≤
    max (derivativeMonotoneSrc K h.request).minimumSideWeight (derivativeMonotoneRaise D K h.request)
  rw [K.evaluationMap.sideNeed_raiseSideWeight]
  exact le_max_right _ _

def state (h : DerivativeMonotoneHistory D K) : PacketPathState K.core where
  request := h.workingRequest
  family := h.family
  evaluation := h.evaluation
  bounds := (K.evaluationMap.boundsOfBase Unit _ _ h.prep_refines
    (D.availability.state h.baseHistory).family
    (D.availability.state h.baseHistory).evaluation _
    (D.availability.state h.baseHistory).bounds
    h.growth h.side).choose

end DerivativeMonotoneHistory

theorem derivativeMonotoneRaisedPrep_growthExtension_next (D : PacketData C) (K : DerivativeConstruction C S slot)
    (Q R' : PacketRequest m n k b) :
    (K.evaluationMap.prepare (derivativeMonotoneRaised D K R')).GrowthExtension
      (derivativeMonotoneNextRequest D K Q R') := by
  rw [derivativeMonotoneRaisedPrep_eq]
  exact ⟨PacketRequest_Refines_raiseSideWeight (laterWordRequestJoin_refines_right Q _) _,
    rfl, Finset.subset_union_right, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem derivativeMonotoneNextRequest_laterExtension {D : PacketData C} {K : DerivativeConstruction C S slot}
    (h : DerivativeMonotoneHistory D K) (R' : PacketRequest m n k b) (hr : LaterRequestExtension h.workingRequest R') :
    LaterRequestExtension (D.availability.state h.baseHistory).request
      (derivativeMonotoneNextRequest D K (D.availability.state h.baseHistory).request R') := by
  have h0 := LaterRequestExtension.of_controlsLoose
    (PacketRequest.overlay_controls (derivativeMonotoneRaised D K h.request)
      (D.availability.state h.baseHistory).request)
    (derivativeMonotonePrepared_controlsLoose K R') hr
    ((K.evaluationMap.prepare_transitions (derivativeMonotoneSrc K R') (derivativeMonotoneRaised D K h.request)).keeps (P := h.workingRequest) (P' := R')
      hr.2.2.2.2.2.2 Finset.Subset.rfl h.prep_refines.2.2.2.2.2.2.1)
  exact ⟨h0.1.trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines, h0.2⟩

/-- The native state of a derivative history pays the next prepared request at
its held joins. -/
theorem derivativeMonotoneNextPreparedDemands {D : PacketData C} {K : DerivativeConstruction C S slot}
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (h : DerivativeMonotoneHistory D K) (R' : PacketRequest m n k b)
    (kept : HeldDemandsKept h.workingRequest R') :
    let Q := (D.availability.state h.baseHistory).request
    HeldDemandsKept Q (derivativeMonotoneNextRequest D K Q R') :=
  derivativeMonotoneNextRequest_held reads h.prep_refines kept

def derivativeMonotoneHistoryNext {D : PacketData C} {K : DerivativeConstruction C S slot}
    (reads : PreparationReadsWords K.evaluationMap.prepare) (h : DerivativeMonotoneHistory D K)
    (R' : PacketRequest m n k b) (hr : LaterRequestExtension h.workingRequest R')
    (kept : HeldDemandsKept h.workingRequest R') : DerivativeMonotoneHistory D K :=
  let V := D.availability
  let Q := (V.state h.baseHistory).request
  let hr_base := derivativeMonotoneNextRequest_laterExtension h R' hr
  let nativeDemands := derivativeMonotoneNextPreparedDemands reads h R' kept
  let b' := V.next h.baseHistory _ hr_base nativeDemands
  { request := R'
    baseHistory := b'
    prep_refines := (derivativeMonotoneRaisedPrep_growthExtension_next D K Q R').refines.trans
      (V.requested h.baseHistory _ hr_base nativeDemands)
    joins_eq := (V.extension_joins h.baseHistory _ hr_base nativeDemands).trans
      ((laterWordRequestJoin_retainedJoins Q _).trans
        (derivativeMonotonePrepared_controlsLoose K R').retainedJoins)
    growth := by
      have hg := D.uniform_forward_anchors.next_growth h.baseHistory _ hr_base nativeDemands _
        (derivativeMonotonePrep_growthExtension_next D K Q R')
      rw [derivativeMonotoneRaisedPrep_eq]
      exact PacketLabelGrowth.raiseSideWeight hg }

theorem derivativeMonotoneProducedHistories (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b)
    (T : PacketTargets K.core (derivativeMonotonePlan D K R).working)
    (pd : ℕ) (Mc : Fin pd → Fin n → ℝ)
    (hT : ∀ q, OrdinaryConstraint b Mc (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (I_C : IndependentAnchorTests
        (T.ofRestrictionSmaller K.restriction
          (show ((derivativeMonotoneSrc K R).overlay (D.plan (derivativeMonotoneBaseRequest D K R)).working).ordinary.smaller ⊆
            (D.plan (derivativeMonotoneBaseRequest D K R)).working.ordinary.smaller from Set.Subset.rfl))
        (D.plan (derivativeMonotoneBaseRequest D K R)).comparisons)
      (history : ℕ → DerivativeMonotoneHistory D K),
      Nonempty (OrdinaryAnchorProfileData I_C) ∧
      (∀ q z, OrdinaryConstraint b Mc ((I_C.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I_C.family I_C.evaluation) ∧
      Nonempty (UniformAnchorGeometry I_C) ∧ I_C.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I_C.family.test q).geometry.commonStart < u →
        (I_C.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I_C.family.test q).path.rate i u) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension (derivativeMonotoneBaseRequest D K R) →
        PacketLabelGrowth I_C.family I_C.evaluation L (D.uniform_forward_anchors.growthBound L)) ∧
      ∀ q, (history q).request = R ∧
        (D.availability.state (history q).baseHistory).request =
          (D.plan (derivativeMonotoneBaseRequest D K R)).working ∧
        HEq ((D.availability.state (history q).baseHistory).family.test ()) (I_C.family.test q) ∧
        ((D.availability.state (history q).baseHistory).evaluation ()).lift =
          (I_C.evaluation q).lift ∧
        ∀ L : PacketRequest m n k b, L.GrowthExtension (derivativeMonotoneBaseRequest D K R) →
          PacketLabelGrowth (D.availability.state (history q).baseHistory).family
            (D.availability.state (history q).baseHistory).evaluation L
            (D.uniform_forward_anchors.growthBound L) := by
  let base := derivativeMonotoneBaseRequest D K R
  obtain ⟨I_C, hProfile, hsub, hB, hG, hU, hrate, hgrowth, history_C, hh⟩ :=
    D.uniform_forward_anchors.subspace_produce pd Mc base
      (T.ofRestrictionSmaller K.restriction
        (show ((derivativeMonotoneSrc K R).overlay (D.plan base).working).ordinary.smaller ⊆
          (D.plan base).working.ordinary.smaller from Set.Subset.rfl)) hT
  have hext : (K.evaluationMap.prepare (derivativeMonotoneSrc K R)).GrowthExtension (derivativeMonotoneBaseRequest D K R) :=
    PacketRequest.growthExtension_raiseSideWeight _ _
  let history : ℕ → DerivativeMonotoneHistory D K := fun q =>
    { request := R
      baseHistory := history_C q
      prep_refines := by
        rw [(hh q).1, derivativeMonotoneRaisedPrep_eq]
        exact (D.plan base).refines
      joins_eq := by
        rw [(hh q).1]
        exact (D.availability.initial_joins base).trans
          (derivativeMonotonePrepared_controlsLoose K R).retainedJoins
      growth := by
        rw [derivativeMonotoneRaisedPrep_eq]
        exact PacketLabelGrowth.raiseSideWeight ((hh q).2.2.2 _ hext) }
  exact ⟨I_C, history, hProfile, hsub, hB, hG, hU, hrate, hgrowth, fun q => ⟨rfl, (hh q).1, (hh q).2.1,
    (hh q).2.2.1, (hh q).2.2.2⟩⟩


end Hilbert16.InversePackets.DatumEstimates
