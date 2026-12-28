import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Pending.PreparedBoundsOutputTrans
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputConstants
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.ExponentialMonomial.SourceControls.NumericalLosses
import Hilbert16.FrameMaps.Pending.DisplayedFactorTransport
import Hilbert16.FrameMaps.Pending.NumericalFactorRetarget
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.Pending.BoundsTransfer
/-! # Fixed numerical factor transport of the displayed monomial map

Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–429.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest Hilbert16.ExponentialMonomial
open Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected displayed map bounds retain their numerical source tail.
Numerical transitions before the common family is read then give numerical
readiness of the exact output threshold.
Source: 03-separation.tex:174–204; 04-calculus.tex:59–77,288–354,407–429. -/
theorem displayedMap_scaleTransport_retains_numerical (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    let M := displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep
    ∀ (ι : Type) (R O : PacketRequest m n k b) (hPO : (M.prepare R).Refines O)
      (A_base : ControlledPacketTests F b O ι)
      (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (K : ℝ)
      (B : DifferentiatedPacketBounds A_base E_base),
      PacketLabelGrowth A_base E_base (M.prepare R) K →
      M.sideNeed R K ≤ R.minimumSideWeight →
      ∃ B' : DifferentiatedPacketBounds
        (A_base.weaken (PacketRequest.overlay_refines_right ((M.refines R).trans hPO)) rfl)
        (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hPO (E_base i)),
        PreparedBoundsOutput B B' ∧ CrossFactorTransport B B' ∧
        (NumericalSourceLossesOn E_base B →
          DisplayedNumericalTransitions F C γ scaleCoeff scaleRep hPO ι A_base E_base B →
          PaidByNumericalTail A_base B.threshold B'.threshold) ∧
        (NumericalSourceLossesOn E_base B → NumericalSourceLossesOn _ B') := by
  dsimp only
  intro ι R O hPO A_base E_base Kg B hG hside
  have hRO := (displayedSourceRequest_refines F C γ scaleCoeff scaleRep R).trans hPO
  have hR := displayedMergeRequest_refines_left F C γ scaleCoeff scaleRep R O hPO
  -- the agreement of the displayed evaluation with the overlay evaluation, written with the
  -- projections of the map (so that it matches the goal syntactically)
  have hagOf : ∀ i : ι, EvaluationAgreement
      (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hPO (E_base i))
      (preparedOverlayEvaluation (displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep).prepare
        (displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep).refines
        (displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep).evaluateOn hPO (E_base i)) :=
    fun i => displayedOverlay_agreement F C γ scaleCoeff scaleRep hPO (E_base i)
  have hM := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R O hPO
  obtain ⟨H⟩ := displayedBaseRawInput_with_constants C γ scaleCoeff scaleRep hPO ι A_base E_base
    B Kg hG (hside.trans hRO.2.2.2.2.1)
  let B' := displayedDifferentiatedBoundsOfBase F C γ scaleCoeff scaleRep hPO ι A_base E_base B 0
    H.toDisplayedBaseRawInput
  have hB' := displayedDifferentiatedBoundsOfBase_output F C γ scaleCoeff scaleRep hPO ι A_base E_base
    B 0 H.toDisplayedBaseRawInput
  obtain ⟨B₂, hB₂, _, _, _, _, _, _, _, _, threshold, sourceLosses⟩ :=
    DifferentiatedPacketBounds.transferAgreement_retains_threshold A_base hM
      (PacketRequest.overlay_refines_right hRO) rfl rfl hR.1 hR.2.2.2.1 (fun _ ht => ht)
      Set.Subset.rfl Set.Subset.rfl le_rfl le_rfl rfl _ _
      hagOf B'
  refine ⟨B₂, hB'.trans hB₂ (fun i _ _ _ hz =>
    (A_base.test i).mem_weaken_domain_of_backstep hM rfl hz), ?_, ?_, ?_⟩
  · have hfactor := displayedFactorTransport C γ scaleCoeff scaleRep hPO A_base E_base
      B.toUniformPacketBounds B.fixedSourceLossData B'.toUniformPacketBounds B'.fixedSourceLossData
    exact numericalCrossFactorTransport_retarget A_base hM
      (PacketRequest.overlay_refines_right hRO) rfl rfl E_base
      B.toUniformPacketBounds B.fixedSourceLossData _ B'.toUniformPacketBounds B'.fixedSourceLossData
      _ B₂.toUniformPacketBounds B₂.fixedSourceLossData
      hR.1 hR.2.2.1 hR.2.2.2.1 (fun _ h => h) rfl rfl
      (fun i => (hagOf i).domain)
      (fun i sign α => (hagOf i).raw_jet sign α)
      (fun i => (hagOf i).backgroundRawDomain)
      (fun i l sign α => (hagOf i).backgroundRaw_jet l sign α)
      (fun i sign j l => (hagOf i).background_jet sign j l)
      (fun i => (hagOf i).lift) hfactor
  · intro numerical transitions
    rw [threshold]
    exact displayedMergedThreshold_paidBy B 0 (H.rawThreshold_ready numerical transitions)
  · intro numerical ε positive
    obtain ⟨G, cut, hn, names, loss⟩ := displayedSourceLosses_of_base γ scaleCoeff scaleRep hPO
      B 0 H.toDisplayedBaseRawInput numerical ε positive
    refine ⟨G, cut, hn, names, ?_⟩
    rw [threshold]
    exact sourceLosses ε G _ loss

/-- The displayed map has output bounds and fixed numerical factor transport
for the same selected bounds and source data, with the current join weight
unchanged. Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–429. -/
theorem displayedMap_scaleTransport (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PreparedScaleLossTransport (displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep) := by
  intro ι R O hPO A_base E_base K B hG hside
  obtain ⟨out, bounds, pairs, _, _⟩ := displayedMap_scaleTransport_retains_numerical C γ
    scaleCoeff scaleRep ι R O hPO A_base E_base K B hG hside
  exact ⟨out, bounds, pairs⟩

#print axioms displayedMap_scaleTransport_retains_numerical

end Hilbert16.FrameMaps
