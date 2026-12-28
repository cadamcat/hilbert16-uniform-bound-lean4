import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesGeometric
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesProduct
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesScale
import Hilbert16.IndependentDerivatives.SourceControls.Pending.StageABSources
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
/-! # Source controls for the original symbol-band series

Source: 03-separation.tex:174–204; 04-calculus.tex:315–354,356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Each coefficient retains the comparison used during descent.
Source: 04-calculus.tex:315–354,356–402,407–429. -/
theorem symbolSeries_source_controls
    (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k),
      SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ)
    : TailSeriesSourceControls (symbolSeries C D i hi slot σ hsource) :=
  (symbolDescent C D i hi slot σ hsource (laterScaleInput C D i hi)).property

end Hilbert16.IndependentDerivatives
