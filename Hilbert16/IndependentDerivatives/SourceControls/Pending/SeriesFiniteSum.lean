import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesAdd
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.TailSeries
/-! # Source controls through finite band-series operations

Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/- Induct on xs, unfolding TailSeries.listSum/List.foldr. The empty fold is
tailSeriesZero_source_controls; the cons case uses tailSeriesAdd_source_controls
on the head supplier and induction hypothesis for the exact remaining fold. -/
/-- The actual finite series fold retains each coefficient's source supplier. -/
theorem tailSeriesFiniteSum_source_controls (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (xs : List (TailSeries C D i hi))
    (hxs : ∀ x ∈ xs, TailSeriesSourceControls x) :
    TailSeriesSourceControls (TailSeries.listSum C D i hi xs) := by
  induction xs with
  | nil =>
    exact tailSeriesZero_source_controls C D i hi
  | cons x xs ih =>
    exact tailSeriesAdd_source_controls x (TailSeries.listSum C D i hi xs)
      (hxs x (by simp))
      (ih fun y hy => hxs y (by simp [hy]))

end Hilbert16.IndependentDerivatives
