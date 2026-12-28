import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Pending.PreparedBoundsOutputTrans
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeCore
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeLabelBounds
import Hilbert16.IndependentDerivatives.SourceControls.Pending.AgreementTruncations
import Hilbert16.OwningSymbols.MonomialTail
import Hilbert16.OwningSymbols.Pending.DisplayedBoundsLoss
import Hilbert16.OwningSymbols.Pending.DisplayedPrepareItemFits
import Hilbert16.OwningSymbols.Pending.DisplayedPrepareMono
import Hilbert16.OwningSymbols.Pending.DisplayedPrepareTail
import Hilbert16.OwningSymbols.Pending.DisplayedRawFormula
import Hilbert16.OwningSymbols.Pending.OpenDisplayedPrepareFloor
import Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Full displayed monomial tail bounds on the same original sources

Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,245–354,407–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Use one displayed raw input for the actual full subtree bounds. Its
analytic labels retain the entire original source list; its transitions are
those of the full prepared-output transformer on that same input.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,245–354,407–489. -/
def displayedMonomialTailBoundsOfBase
    (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (gamma : Space m)
    (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l))
    {R W : PacketRequest m n k b} (hR : PrefixTailRequest p 0 R)
    (hsrc : (displayedSourceRequest F C gamma scaleCoeff scaleRep
      (tailRequested p 0 R)).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (H : DisplayedBaseRawInputWithOrigins C gamma scaleCoeff scaleRep hsrc ι A E B) :
    Hilbert16.OwningSymbols.TailBoundsOn (tailRequested p 0 R)
      (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).atlas A E B
      (fun i => (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).evaluate
        R hR W hsrc (A.test i) (E i)) := by
  classical
  let hM := displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep
    (tailRequested p 0 R) W hsrc
  let hT := displayedSourceRequest_refines F C gamma scaleCoeff scaleRep (tailRequested p 0 R)
  let hO := PacketRequest.overlay_refines_right (hT.trans hsrc)
  let Braw := displayedDifferentiatedBoundsOfBase F C gamma scaleCoeff scaleRep hsrc ι
    A E B 0 H.toDisplayedBaseRawInput
  let merge := displayedMergeRequest_refines_left F C gamma scaleCoeff scaleRep
    (tailRequested p 0 R) W hsrc
  let retained := agreementBoundsWithTruncations_exists A hM hO rfl rfl
    merge.1 merge.2.2.2.1 (fun _ ht => ht) Set.Subset.rfl Set.Subset.rfl le_rfl le_rfl rfl
    (fun i => displayedEvaluationOfBase F C gamma scaleCoeff scaleRep hsrc (E i))
    (fun i => preparedOverlayEvaluation (displayedSourceRequest F C gamma scaleCoeff scaleRep)
      (displayedSourceRequest_refines F C gamma scaleCoeff scaleRep)
      (displayedOverlayEvaluate F C gamma scaleCoeff scaleRep) hsrc (E i))
    (fun i => displayedOverlay_agreement F C gamma scaleCoeff scaleRep hsrc (E i)) Braw
  let Boverlay := Classical.choose retained
  have hoverlay := (Classical.choose_spec retained).1
  have hraw := displayedDifferentiatedBoundsOfBase_output F C gamma scaleCoeff scaleRep
    hsrc ι A E B 0 H.toDisplayedBaseRawInput
  have hout := hraw.trans hoverlay
    (fun i _ _ _ hz => (A.test i).mem_weaken_domain_of_backstep hM rfl hz)
  let loss := hout.loss_transport
  let kappa := Classical.choose loss
  let offset := Classical.choose (Classical.choose_spec loss)
  have hloss := Classical.choose_spec (Classical.choose_spec loss)
  let full := preparedSubtreeBoundsFromInput C D
    (displayedPreparedEvaluationMap F C gamma scaleCoeff scaleRep)
      (displayedDomainsStable C gamma scaleCoeff scaleRep) p hp 0
    (displayedPrepare_guarded C gamma scaleCoeff scaleRep)
    (fun sign alpha hpre hm =>
      displayedRaw_formula_under C gamma scaleCoeff scaleRep p hp sign alpha hpre hm)
    rfl (displayedBounds_linearLoss C gamma scaleCoeff scaleRep)
    (displayedPrepare_mono C gamma scaleCoeff scaleRep)
    (displayedPrepare_itemFits C gamma scaleCoeff scaleRep p)
    (displayedPrepare_open_floor C C.labelDomains_open C.useDomains_open
      C.transitionDomains_open gamma scaleCoeff scaleRep p)
    (fun sign => displayedRaw_onPath C gamma scaleCoeff scaleRep p hp hgamma sign)
    hR hsrc A E B Boverlay hout kappa offset hloss.1 hloss.2.1 hloss.2.2.1 hloss.2.2.2
  exact {
    toTailLabelBoundsOn := displayedMonomialTailLabelBoundsOfBase C D p hp gamma hgamma
      scaleCoeff scaleRep hR hsrc A E B H
    transitionThreshold := full.transitionThreshold
    transitionThreshold_expressions := full.transitionThreshold_expressions
    transitionConstant := full.transitionConstant
    transition := full.transition }

end Hilbert16.IndependentDerivatives

#print axioms Hilbert16.IndependentDerivatives.displayedMonomialTailBoundsOfBase
