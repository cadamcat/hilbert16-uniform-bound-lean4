import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesCoefficientConstant
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesLater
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

/- Unfold TailSeries.constant, which is later of the literal constant.
Apply tailSeriesLater_source_controls to that actual coefficient, using
coefTailConst_source_controls. This keeps the zero-offsupport branch. -/
/-- A constant band series retains source controls on every coefficient. -/
theorem tailSeriesConstant_source_controls (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (c : ℂ) :
    TailSeriesSourceControls (TailSeries.constant C D i hi c) := by
  exact tailSeriesLater_source_controls (CoefTail.const C D ⟨i.val + 1, hi⟩ 0 c)
    (coefTailConst_source_controls C D ⟨i.val + 1, hi⟩ 0 c)

end Hilbert16.IndependentDerivatives
