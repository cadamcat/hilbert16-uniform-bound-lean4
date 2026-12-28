import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficientSeries
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.InstalledSeriesTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeSeriesInputSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesAdd
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesConstant
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesEuler
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesProduct
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesScale
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedRates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesFunctions
/-! # Owning-symbol series with their internal coefficient choices retained -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k),
      SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ)

/-- The affine derivative recursion on the retained scale coefficients.
Source: 04-calculus.tex:315–354,356–402,407–429. -/
def retainedStageAB (d : ℕ) (l : Fin m) : TailSeries C D i hi × TailSeries C D i hi :=
  (affineDescent C D i hi slot σ hsource (retainedScaleInput C D i hi) d l).val

theorem retainedStageAB_same (d : ℕ) (l : Fin m) :
    SameFunctions (retainedStageAB C D i hi slot σ hsource d l).1
      (stageAB C D i hi slot σ hsource d l).1 ∧
    SameFunctions (retainedStageAB C D i hi slot σ hsource d l).2
      (stageAB C D i hi slot σ hsource d l).2 := by
  classical
  induction d generalizing l with
  | zero => exact ⟨.refl _, .refl _⟩
  | succ d ih =>
    by_cases h : l ∈ Set.range F.freeNode
    · simp only [retainedStageAB, stageAB, affineDescent, if_pos h]
      exact ⟨.refl _, .refl _⟩
    · simp only [retainedStageAB, stageAB, affineDescent, if_neg h]
      constructor
      · exact (retainedStageZ_same C D i hi m l).mul
          ((SameFunctions.listSum _ _ _ (fun q _ => (ih q).1.scale _)).add (.refl _))
      · exact (retainedStageZ_same C D i hi m l).mul
          ((SameFunctions.listSum _ _ _ (fun q _ => (ih q).2.scale _)).add (.refl _))

/-- Every contribution to the differentiated background increment contains a positive-order
factor.
See 04-calculus.tex:141–158,351–385. -/
theorem retainedStageB_positive (d : ℕ) (l : Fin m) :
    (retainedStageAB C D i hi slot σ hsource d l).2.Positive :=
  (affineDescent C D i hi slot σ hsource (retainedScaleInput C D i hi) d l).property.2.2

/-- The geometric resolvent of the retained affine derivative recursion.
Source: 04-calculus.tex:315–354,356–402,407–429. -/
def retainedSymbolSeries : TailSeries C D i hi :=
  (symbolDescent C D i hi slot σ hsource (retainedScaleInput C D i hi)).val

/-- The selected coefficients retain the estimates from both affine
products and from each power of the slope.
Source: 04-calculus.tex:315–354,356–402,407–429. -/
theorem retainedSymbolSeries_sources :
    IndependentDerivatives.TailSeriesSourceControls
      (retainedSymbolSeries C D i hi slot σ hsource) :=
  (symbolDescent C D i hi slot σ hsource (retainedScaleInput C D i hi)).property

theorem retainedSymbolSeries_same :
    SameFunctions (retainedSymbolSeries C D i hi slot σ hsource)
      (symbolSeries C D i hi slot σ hsource) := by
  have ab := retainedStageAB_same C D i hi slot σ hsource m i
  exact (ab.1.mul (ab.2.geom (retainedStageB_positive C D i hi slot σ hsource m i)
    (stageB_positive C D i hi slot σ hsource m i))).scale (-1)

end

end Hilbert16.RetestCompatibility.DerivativePassive
