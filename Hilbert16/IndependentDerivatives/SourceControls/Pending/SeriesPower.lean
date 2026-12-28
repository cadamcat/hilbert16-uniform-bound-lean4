import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesConstant
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesProduct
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

/-- Each power is built with its own multiplier controls and source
certificate, starting with the constant one.
Source: 04-calculus.tex:245–313,356–385,407–429. -/
theorem seriesPower_with_sources (x : TailSeries C D i hi)
    (hx : TailSeriesSourceControls x) (n : ℕ) :
    ∃ h : x.PowerControl n, TailSeriesSourceControls (x.pow n h) := by
  induction n with
  | zero => exact ⟨trivial, tailSeriesConstant_source_controls C D i hi 1⟩
  | succ n ih =>
    obtain ⟨h, prev⟩ := ih
    exact ⟨⟨h, fun _ => seriesProductControl prev hx⟩,
      tailSeriesMul_source_controls (x.pow n h) x prev hx⟩

/-- The control for each power is selected from its own construction.
Source: 04-calculus.tex:245–313,356–385,407–429. -/
theorem seriesPowerControl {x : TailSeries C D i hi}
    (hx : TailSeriesSourceControls x) (n : ℕ) : x.PowerControl n :=
  (seriesPower_with_sources x hx n).choose

/-- Each finite power retains the sources of its actual coefficients.
Source: 04-calculus.tex:245–313,356–385,407–429. -/
theorem tailSeriesPow_source_controls (x : TailSeries C D i hi)
    (hx : TailSeriesSourceControls x) (n : ℕ) :
    TailSeriesSourceControls (TailSeries.pow x n (seriesPowerControl hx n)) :=
  (seriesPower_with_sources x hx n).choose_spec

end Hilbert16.IndependentDerivatives
