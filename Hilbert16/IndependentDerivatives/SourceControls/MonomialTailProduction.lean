import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeCore
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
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
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Later monomial tails with retained original sources

Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,315–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Choose the ordinary scale germs before any finite request or controlled
family. Their literal monomial subtree retains both derivative orders, the
exact restricted coefficient array, and its source and truncation supplier.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,315–354,407–452. -/
theorem laterMonomialTail_with_source_controls
    (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (gamma : Space m)
    (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0) :
    ∃ (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
      (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l)),
      let T := displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep
      T.KeepsOrders ∧
      SourceTruncatedTailFactorTransport T (fun _ => 1 / 2) ∧
      ∀ (sign : Bool) (nu : Retest.FlagExponent m),
        (T.atlas.tree.array sign).coeff nu =
          if ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m nu j = 0 then
            ((displayedCore F C gamma scaleCoeff scaleRep).tree.array sign).coeff nu
          else 0 := by
  obtain ⟨scaleCoeff, scaleRep, _⟩ := monomialScaleData C gamma
  refine ⟨scaleCoeff, scaleRep, ?_, ?_, ?_⟩
  · exact preparedSubtreeTailCoreOf_keepsOrders C D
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
  · exact displayedMonomialTail_truncatedFactorTransport C D p hp gamma hgamma
      scaleCoeff scaleRep
  · intro sign nu
    exact preparedSubtreeTailCoreOf_coeff C D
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
      sign nu

end Hilbert16.IndependentDerivatives
