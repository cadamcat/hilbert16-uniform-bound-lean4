import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesLocallyFiniteSum
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesScale
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.TailSeries
/-! # Source controls for coefficient operations in band series

Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/- Unfold TailSeries.exp to its original locally finite sum of the actual
factorial-scaled powers. Keep the existing lower-bound choice and support proof.
Apply tailSeriesLocSum_source_controls, then tailSeriesScale_source_controls
and tailSeriesPow_source_controls to each literal summand. -/
/-- The actual exponential series retains controls for each finite coefficient.
See 04-calculus.tex:245–253,315–350,363–385. -/
theorem tailSeriesExp_source_controls (x : TailSeries C D i hi)
    (hpositive : x.Positive) (hx : TailSeriesSourceControls x) :
    TailSeriesSourceControls (TailSeries.exp x hpositive (seriesPowerControl hx)) := by
  dsimp only [TailSeries.exp]
  apply tailSeriesLocSum_source_controls
  intro n
  apply tailSeriesScale_source_controls
  exact tailSeriesPow_source_controls x hx n

end Hilbert16.IndependentDerivatives
