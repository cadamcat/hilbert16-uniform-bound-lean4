import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficientSeries
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.InstalledSeriesTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesAdd
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesFiniteSum
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPositivePart
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesScale
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
/-! # Source controls for the original symbol-band series

Source: 03-separation.tex:174–204; 04-calculus.tex:315–354,356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Unfold rateIncrement and use the original finite map-fold. Apply add,
finite-sum, scale and positive-part controls to the actual Z q coefficients.
The background positive-part coefficients have factor one by
backgroundSeries_factorTransport. No common factor over all exponents is needed. -/
/-- The actual rate-increment coefficients retain the sources of their supplied
scale series and original background coefficients. -/
theorem rateIncrement_source_controls
    (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (Z : Fin m → TailSeries C D i hi)
    (hZ : ∀ q, TailSeriesSourceControls (Z q)) (l : Fin m) :
    TailSeriesSourceControls (rateIncrement C D i hi Z l) := by
  unfold rateIncrement
  refine tailSeriesAdd_source_controls _ _
      (tailSeriesFiniteSum_source_controls C D i hi _ ?_)
      (tailSeriesPositivePart_source_controls _ ?_)
  · intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact tailSeriesScale_source_controls (F.coefficient l q : ℂ) (Z q).posPart
      (tailSeriesPositivePart_source_controls (Z q) (hZ q))
  · intro a
    exact ⟨fun _ => 1, fun _ => zero_lt_one,
      backgroundSeries_factorTransport C D i hi l a, backgroundSeries_backstep C D i hi l a⟩

end Hilbert16.IndependentDerivatives
