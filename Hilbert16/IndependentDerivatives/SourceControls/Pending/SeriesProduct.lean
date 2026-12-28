import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesCoefficientCast
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesCoefficientProduct
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesCoefficientSum
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
/-! # Source controls for coefficient operations in band series

Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- Every pair used by the convolution has the estimates of the two
selected coefficients. Source: 04-calculus.tex:245–313,407–429. -/
theorem seriesProductControl {x y : TailSeries C D i hi}
    (hx : TailSeriesSourceControls x) (hy : TailSeriesSourceControls y) :
    x.ProductControl y :=
  fun a _ b _ => coefficientProductControl (hx a) (hy b)

/-- Every actual convolution coefficient retains a positive source factor.
See 04-calculus.tex:245–261,291–313,407–429. -/
theorem tailSeriesMul_source_controls (x y : TailSeries C D i hi)
    (hx : TailSeriesSourceControls x) (hy : TailSeriesSourceControls y) :
    TailSeriesSourceControls (TailSeries.mul x y (seriesProductControl hx hy)) := by
  intro a
  dsimp only [TailSeries.mul]
  apply coefTailFiniteSum_source_controls
  intro z hz
  rcases List.mem_map.mp hz with ⟨q, _, rfl⟩
  apply coefTailCast_source_controls
  apply coefTailProduct_source_controls
  · exact hx q.1.1
  · exact hy q.1.2

end Hilbert16.IndependentDerivatives
