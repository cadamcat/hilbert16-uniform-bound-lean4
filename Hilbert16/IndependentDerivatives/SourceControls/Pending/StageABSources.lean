import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeSeriesInputSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesAdd
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesConstant
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesEuler
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesFiniteSum
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesScale
import Hilbert16.IndependentDerivatives.SourceControls.Pending.StageZSources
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
theorem stageAB_source_controls
    (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k),
      SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ)
    (d : ℕ) (l : Fin m) :
    TailSeriesSourceControls (stageAB C D i hi slot σ hsource d l).1 ∧
      TailSeriesSourceControls (stageAB C D i hi slot σ hsource d l).2 :=
  let ab := affineDescent C D i hi slot σ hsource (laterScaleInput C D i hi) d l
  ⟨ab.property.1, ab.property.2.1⟩

end Hilbert16.IndependentDerivatives
