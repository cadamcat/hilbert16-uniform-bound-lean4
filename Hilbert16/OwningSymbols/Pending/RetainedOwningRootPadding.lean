import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.SymbolBandRoot
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.BandTailRootPadding
import Hilbert16.OwningSymbols.Pending.PreparedRootPaddingTransfer
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.TailSideAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedDependent
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesFunctions
/-! # Announced roots of the retained owning symbols

Source: 04-calculus.tex:101–127,245–268,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives
open private tailRequested_isPrefix from Hilbert16.OwningSymbols.Pending.BandTailCore
open private tailRequested_again from Hilbert16.OwningSymbols.Pending.BandTailRootPadding

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected owning symbol pays both signed roots. Its prepared label,
use and transition membership can therefore be read at the rooted request. -/
theorem retainedOwningTail_rootPaddingItems (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    (retainedOwningTail C D p slot).toPacketTailCore.RootPaddingItems := by
  by_cases free : p ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D p slot free]
    intro R hR
    have same : (selectedFreeTail C D p slot free).demand (tailRequested p 0 R) (tailRequested_isPrefix hR) =
        (selectedFreeTail C D p slot free).demand R hR := tailRequested_again p 0 R
    exact ⟨congrArg PacketRequest.labels same, fun u => by rw [same], fun t => by rw [same]⟩
  · have step := dependent_has_next p free
    let σ := fun q (_ : nextBand p step ≤ q) s => retainedOwningTail C D q s
    let sources := retainedLaterSources C D p step slot
    rw [retainedOwningTail_dependent C D p slot step free]
    have tail := (retainedDependent_with_sources_items C D p slot step free σ sources).choose_spec.2.2.2
    change (retainedDependent C D p slot step free σ sources).toPacketTailCore = _ at tail
    rw [tail]
    intro R hR
    apply bandDemand_rootPadding_items _ _ R hR
    exact symbolDemand_tailRequested C p step R

#print axioms retainedOwningTail_rootPaddingItems

end Hilbert16.RetestCompatibility.DerivativePassive
