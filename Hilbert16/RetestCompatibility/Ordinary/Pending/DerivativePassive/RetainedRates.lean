import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RateIncrementSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesExponential
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesProduct
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesFunctions
/-! # Current-scale band series with retained coefficient recipes -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

/-- The rate increment with every numerical coefficient retained. -/
def retainedRateIncrement (Z : Fin m → TailSeries C D i hi) (l : Fin m) :
    TailSeries C D i hi :=
  TailSeries.add
    (TailSeries.listSum C D i hi ((Finset.univ.filter (l < ·)).toList.map fun q =>
      RetainedSeries.scale (F.coefficient l q : ℂ) (Z q).posPart))
    (backgroundSeries C D i hi l).posPart

theorem retainedRateIncrement_same (Z Z' : Fin m → TailSeries C D i hi)
    (h : ∀ q, SameFunctions (Z q) (Z' q)) (l : Fin m) :
    SameFunctions (retainedRateIncrement C D i hi Z l) (rateIncrement C D i hi Z' l) :=
  (SameFunctions.listSum _ _ _ (fun q _ =>
    (RetainedSeries.scale_same _ _).trans ((h q).posPart.scale _))).add (.refl _)

theorem retainedRateIncrement_positive (Z : Fin m → TailSeries C D i hi) (l : Fin m) :
    (retainedRateIncrement C D i hi Z l).Positive :=
  (retainedRateIncrement_same C D i hi Z Z (fun q => .refl (Z q)) l).symm.positive
    (rateIncrement_positive C D i hi Z l)

/-- Use the retained products for the later scales at every depth.
Source: 04-calculus.tex:315–354,356–402,407–429. -/
def retainedScaleInput : LaterScaleSeries C D i hi :=
  fun l hl hdep => ⟨retainedScaleSeries C D i hi l hl hdep,
    retainedScaleSeries_sources C D i hi l hl hdep⟩

/-- Descend through the current scales using the retained coefficients.
Source: 04-calculus.tex:315–354,356–402. -/
def retainedStageZ (d : ℕ) (l : Fin m) : TailSeries C D i hi :=
  (scaleDescent C D i hi (retainedScaleInput C D i hi) d l).val

theorem retainedStageZ_same (d : ℕ) (l : Fin m) :
    SameFunctions (retainedStageZ C D i hi d l) (stageZ C D i hi d l) := by
  classical
  induction d generalizing l with
  | zero => exact .refl _
  | succ d ih =>
    by_cases h : i ≤ l ∧ l ∉ Set.range F.freeNode
    · simp only [retainedStageZ, stageZ, scaleDescent, dif_pos h]
      exact (retainedScaleSeries_same C D i hi l h.1 h.2).mul
        ((retainedRateIncrement_same C D i hi _ _ ih l).exp _ _)
    · simp only [retainedStageZ, stageZ, scaleDescent, dif_neg h]
      exact .refl _

end

end Hilbert16.RetestCompatibility.DerivativePassive
