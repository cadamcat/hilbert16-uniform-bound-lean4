import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficientSeries
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesExponential
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesLater
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPositivePart
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesProduct
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
/-! # Original source controls on background exponential series

Source: 03-separation.tex:174–204; 04-calculus.tex:315–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Unfold only expBackgroundSeries. Apply tailSeriesMul_source_controls to
its literal later coefficient and exponential positive-part series. The former
uses tailSeriesLater_source_controls with hnext. The latter uses exponential
and positive-part controls; each original background coefficient has factor
one by backgroundSeriesOf_factorTransport. Keep all supports and choices. -/
/-- The actual background exponential series retains the sources of its
supplied later coefficient and of every original background coefficient. -/
theorem expBackgroundSeries_source_controls
    (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (hp : p.val + 1 < m) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
    (hnext : CoefTailSourceControls next) :
    TailSeriesSourceControls (expBackgroundSeries C D p hp l next
      (expBackgroundProductControl_of_source C D p hp l next hnext)) := by
  exact tailSeriesMul_source_controls _ _
    (tailSeriesLater_source_controls (i := p) (hi := hp) next hnext)
    (tailSeriesExp_source_controls _ _ (expBackgroundIncrementSources C D p hp l))

end Hilbert16.IndependentDerivatives
