import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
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
/-! # Literal tails of the displayed later monomials

Source: 04-calculus.tex:101–127,315–354.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Restrict the actual displayed packet to its monomial root, retaining the
chosen scale germs and their ordinary representatives throughout.
Source: 04-calculus.tex:101–127,315–354. -/
def displayedMonomialTailCoreOf (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (gamma : Space m)
    (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l)) :
    PacketTailCore C D p 0 (fun sign => bandMonomial C sign p gamma) :=
  preparedSubtreeTailCoreOf C D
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

end Hilbert16.IndependentDerivatives
