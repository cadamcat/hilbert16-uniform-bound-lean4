import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.TailSeries
/-! # Source controls for the original symbol-band series

Source: 03-separation.tex:174–204; 04-calculus.tex:315–354,356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Each coefficient retains the comparison used during descent.
Source: 04-calculus.tex:315–354,356–402,407–429. -/
theorem stageZ_source_controls
    (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (d : ℕ) (l : Fin m) :
    TailSeriesSourceControls (stageZ C D i hi d l) :=
  (scaleDescent C D i hi (laterScaleInput C D i hi) d l).property

end Hilbert16.IndependentDerivatives
