import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Pending.PreparedBoundsOutputTrans
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedHistoryHeldCuts
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRoomFit
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.Pending.DisplayedMapShape
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.GrowthTransfer
import Hilbert16.PacketCalculus.Pending.BoundsTransfer
import Hilbert16.PreparationRooms.Pending.Displayed
/-! # Prepared evaluation of the displayed monomial -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The overlay evaluation of the displayed preparation agrees with the
displayed evaluation of the base on the merged request. -/
theorem displayedOverlay_agreement (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R O : PacketRequest m n k b}
    (hPO : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    EvaluationAgreement
      (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hPO E)
      (preparedOverlayEvaluation (displayedSourceRequest F C γ scaleCoeff scaleRep)
        (displayedSourceRequest_refines F C γ scaleCoeff scaleRep)
        (displayedOverlayEvaluate F C γ scaleCoeff scaleRep) hPO E) where
  domain := rfl
  raw_lift := fun _ _ => rfl
  raw_jet := fun _ _ => rfl
  lift := rfl
  background_lift := fun _ _ _ => rfl
  background_jet := fun _ _ _ => rfl
  logarithm_lift := fun _ _ _ => rfl
  logarithm_jet := fun _ _ _ => rfl
  backgroundRawDomain := rfl
  backgroundRaw_lift := fun _ _ _ => rfl
  backgroundRaw_jet := fun _ _ _ => rfl
  cutoffDomain := rfl
  cutoff_lift := fun _ => rfl
  cutoff_jet := fun _ => rfl

/-- The displayed evaluation keeps coverage when the merged demand is
restricted to the original request.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109,315–354. -/
theorem displayedPreparedEvaluate_coverage (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PreparedCoverageTransport (displayedSourceRequest F C γ scaleCoeff scaleRep)
      (displayedSourceRequest_refines F C γ scaleCoeff scaleRep)
      (displayedOverlayEvaluate F C γ scaleCoeff scaleRep) := by
  intro R O hPO T E z covered
  have ref := displayedSourceRequest_refines F C γ scaleCoeff scaleRep R
  have out := displayedEvaluationOfBase_coverAt F C γ scaleCoeff scaleRep hPO E covered
  exact out.ofFewerDemands (T.ownerRegion_weaken_mono
    (PacketRequest.overlay_refines_right (ref.trans hPO))
    (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R O hPO) le_rfl)
    (Finset.subset_union_left.trans Finset.subset_union_left) ref.2.2.2.1

/-- The prepared evaluation map of the displayed monomial: prepare the source
request, evaluate the displayed core from the base evaluation, and transport
growth and differentiated bounds from the base family.
Source: 04-calculus.tex:288–354. -/
def displayedPreparedEvaluationMap (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PreparedPacketEvaluationMap C (displayedCore F C γ scaleCoeff scaleRep) where
  prepare := displayedSourceRequest F C γ scaleCoeff scaleRep
  refines := displayedSourceRequest_refines F C γ scaleCoeff scaleRep
  controlsSame := displayedSourceRequest_controlsSame F C γ scaleCoeff scaleRep
  evaluate := displayedPreparedEvaluate F C γ scaleCoeff scaleRep
  coverage := displayedPreparedEvaluate_coverage F C γ scaleCoeff scaleRep
  lifts := fun _ _ _ => rfl
  terminal_lifts := fun _ _ _ => rfl
  evaluateOn := displayedOverlayEvaluate F C γ scaleCoeff scaleRep
  evaluateOn_lift := fun _ _ _ _ _ => rfl
  evaluateOn_terminalLift := fun _ _ _ _ _ => rfl
  growthTransport := displayedGrowthTransport F C γ scaleCoeff
  growthTransport_raiseSideWeight := fun _ _ _ => rfl
  growthControlInvariant := displayedMap_growthControlInvariant F C γ scaleCoeff scaleRep
  sideNeed := displayedSideNeed F C γ scaleCoeff
  sideNeed_raiseSideWeight := fun _ _ _ => rfl
  prepare_transitions := fun L R => by
    refine TransitionOrigins.append ((TransitionOrigins.identity L.transitions R.transitions).append
      (TransitionOrigins.map (fun t =>
        { t with budget := max 0 t.budget + displayedTransitionDepth C γ t }) (fun _ => rfl)))
      (TransitionOrigins.flatMap (displayedFactorTransitions C γ) ?_)
    intro t u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      rfl
  prepare_growthExtension := fun _ _ h =>
    displayedSourceRequest_growthExtension F C γ scaleCoeff scaleRep h
  prepare_raiseSideWeight := fun _ _ => rfl
  growthOfBase := by
    intro ι R O hPO A_base E_base L K hL hG
    have hM := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R O hPO
    exact PacketLabelGrowth.transferAgreement A_base hM
      (PacketRequest.overlay_refines_right
        ((displayedSourceRequest_refines F C γ scaleCoeff scaleRep R).trans hPO)) rfl rfl rfl _ _
      (fun i => displayedOverlay_agreement F C γ scaleCoeff scaleRep hPO (E_base i))
      (displayedLabelGrowth_ofBase F C γ scaleCoeff scaleRep hPO ι A_base E_base K L hL hG)
  boundsOfBase := by
    intro ι R O hPO A_base E_base K B hG hside
    have hM := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R O hPO
    obtain ⟨B', hB'⟩ := displayedDifferentiatedBounds_exists C γ scaleCoeff scaleRep hPO ι
      A_base E_base B K hG
      (hside.trans ((displayedSourceRequest_refines F C γ scaleCoeff scaleRep R).trans hPO).2.2.2.2.1)
    have hR := (displayedSourceRequest_refines F C γ scaleCoeff scaleRep R)
    obtain ⟨B₂, hB₂⟩ := DifferentiatedPacketBounds.transferAgreement A_base hM
      (PacketRequest.overlay_refines_right (hR.trans hPO)) rfl rfl
      (Finset.subset_union_left.trans Finset.subset_union_left) (hR.2.2.2.1) (fun _ ht => ht) Set.Subset.rfl Set.Subset.rfl le_rfl le_rfl rfl _ _
      (fun i => displayedOverlay_agreement F C γ scaleCoeff scaleRep hPO (E_base i)) B'
    exact ⟨B₂, hB'.trans hB₂ fun i _ _ _ hz => (A_base.test i).mem_weaken_domain_of_backstep hM rfl hz⟩
  prepare_held := displayedSourceRequest_keepsHeld C γ scaleCoeff scaleRep
  prepare_roomFit := displayedPrepare_roomFit F C γ scaleCoeff scaleRep
  prepare_keepsIn := displayedPrepare_keepsIn F C γ scaleCoeff scaleRep

#print axioms displayedPreparedEvaluationMap

end Hilbert16.ExponentialMonomial
