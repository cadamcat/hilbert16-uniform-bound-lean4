import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesLater
import Hilbert16.IndependentDerivatives.SourceControls.ScaleTailProduction
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Source controls for the original symbol-band series

Source: 03-separation.tex:174–204; 04-calculus.tex:315–354,356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Unfold only scaleSeries. Its coefficient has the literal fn of scaleCoefOf
and exactly that selected coefficient's tail and KeepsOrders. Apply
scaleCoefOf_source_controls and tailSeriesLater_source_controls to this same
coefficient; no old scaleTail_exists choice or equality with it is used. -/
/-- The installed later scale series keeps its selected source supplier. -/
theorem scaleSeries_source_controls
    (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode) :
    TailSeriesSourceControls (scaleSeries C D i hi l hl hdep) := by
  dsimp only [scaleSeries]
  exact tailSeriesLater_source_controls _
    (scaleCoefOf_source_controls C D (nextBand i hi) l (Nat.succ_pos _)
      (by
        have := Fin.le_iff_val_le_val.mp hl
        have : (nextBand i hi).val = i.val + 1 := rfl
        omega) hdep)

end Hilbert16.IndependentDerivatives
