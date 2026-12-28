import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputConstants
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeBounds
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeCore
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MonomialSubtreeCanonicalTruncation
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MonomialSubtreeFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Monomial source production with canonical transitions

Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,288–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Choose one displayed raw input from the supplied growth and side budget.
Its same full monomial bounds retain the original source factors and the
canonical truncations together, for the actual fixed scale germs.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,288–354,407–452. -/
theorem displayedMonomialTail_truncatedFactorTransport
    (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (gamma : Space m)
    (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l)) :
    SourceTruncatedTailFactorTransport
      (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep)
      (fun _ => 1 / 2) := by
  intro R hR hG W hW ι A E B K hK hside
  change (displayedSourceRequest F C gamma scaleCoeff scaleRep
    (tailRequested p 0 R)).Refines W at hW
  change PacketLabelGrowth A E (displayedSourceRequest F C gamma scaleCoeff scaleRep
    (tailRequested p 0 R)) K at hK
  change displayedSideNeed F C gamma scaleCoeff (tailRequested p 0 R) K ≤
    R.minimumSideWeight at hside
  have hsideW : displayedSideNeed F C gamma scaleCoeff (tailRequested p 0 R) K ≤
      W.minimumSideWeight := hside.trans hW.2.2.2.2.1
  obtain ⟨H⟩ := displayedBaseRawInput_with_constants C gamma scaleCoeff scaleRep hW
    ι A E B K hK hsideW
  exact ⟨displayedMonomialTailBoundsOfBase C D p hp gamma hgamma scaleCoeff scaleRep
      hR hW A E B H.toDisplayedBaseRawInputWithOrigins,
    displayedMonomialTailBoundsOfBase_factor_output C D p hp gamma hgamma
      scaleCoeff scaleRep hR hW A E B H,
    displayedMonomialTailBoundsOfBase_canonical_truncation C D p hp gamma hgamma
      scaleCoeff scaleRep hR hW A E B H.toDisplayedBaseRawInputWithOrigins⟩

end Hilbert16.IndependentDerivatives
