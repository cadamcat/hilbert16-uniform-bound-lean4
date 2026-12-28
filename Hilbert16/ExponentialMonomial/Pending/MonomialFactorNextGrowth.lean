import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorDemandSourceGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorLabelGrowth
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Successor growth at the fixed factor demand -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The factor demand of an extension of the later caller is below
`displayedNextRequest`: its uses are already in the fixed source, and its
words are a subset of the joined old and source words. Apply the base
`next_growth` at that demand and its own constant, then use `displayedLabelGrowth_ofFactorDemand` with label inclusion from
the later caller and its source refinement. The existing history successor and its side
payment are unchanged.
Source: 03-separation.tex:91–112; 04-calculus.tex:288–354. -/
theorem monomialHistoryNextGrowth_factorDemand (C : PacketCore Tag F n b)
    (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (h : DisplayedHistory C D γ scaleCoeff scaleRep)
    (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension (displayedHistoryState C D γ scaleCoeff scaleRep h).request R')
    (words : HeldDemandsKept h.workingRequest R')
    (L : PacketRequest m n k b) (hL : L.GrowthExtension R') :
    PacketLabelGrowth
      (displayedHistoryState C D γ scaleCoeff scaleRep
        (displayedHistoryNext C D γ scaleCoeff scaleRep h R' hr words)).family
      (displayedHistoryState C D γ scaleCoeff scaleRep
        (displayedHistoryNext C D γ scaleCoeff scaleRep h R' hr words)).evaluation L
      (displayedGrowthTransport F C γ scaleCoeff L
        (D.uniform_forward_anchors.growthBound (displayedFactorDemand C γ L))) := by
  let V := D.availability
  let Q := (V.state h.baseHistory).request
  let R'_next := displayedNextRequest C D γ scaleCoeff scaleRep Q R'
  have hr_base := displayedNextRequest_laterExtension C D γ scaleCoeff scaleRep h R' hr
  have nativeHeld := displayedNextRequest_held h words
  have hExt : (displayedFactorDemand C γ L).GrowthExtension R'_next :=
    (displayedFactorDemand_growthExtension_source F C γ scaleCoeff scaleRep L).trans
      ((displayedSourceRequest_growthExtension F C γ scaleCoeff scaleRep hL).trans
        (displayedSource_growthExtension_next C D γ scaleCoeff scaleRep Q R'))
  exact displayedLabelGrowth_ofFactorDemand F C γ scaleCoeff scaleRep
    (displayedHistoryNext C D γ scaleCoeff scaleRep h R' hr words).source_refines Unit
    (V.state (V.next h.baseHistory R'_next hr_base nativeHeld)).family
    (V.state (V.next h.baseHistory R'_next hr_base nativeHeld)).evaluation _
    L
    (hL.refines.1.trans (Finset.subset_union_left.trans Finset.subset_union_left))
    (D.uniform_forward_anchors.next_growth h.baseHistory R'_next hr_base nativeHeld _ hExt)

end Hilbert16.ExponentialMonomial
