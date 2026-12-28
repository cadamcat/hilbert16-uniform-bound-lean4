import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.BandBackstep
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.BandSourceFactors
import Hilbert16.IndependentDerivatives.SourceControls.ExponentialBandControls
import Hilbert16.IndependentDerivatives.SourceControls.LeafTailItems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.BandFactorMinimum
import Hilbert16.IndependentDerivatives.SourceControls.Pending.ExponentialSeries
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesFactorChoices
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandTailItems
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailAlgebraItems
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedLastExp
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesFunctions
/-! # Background exponential tails with their band recursion retained -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.IndependentDerivatives
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The background exponential recipe with retained numerical coefficients.
See 04-calculus.tex:141–158,314–350. -/
def retainedExpSeries (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next) : TailSeries C D p hp :=
  TailSeries.mul (TailSeries.later next)
    (RetainedSeries.exp (backgroundSeries C D p hp l).posPart (TailSeries.posPart_positive _)
      (expBackgroundPowerControl C D p hp l)) control

theorem retainedExpSeries_same (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next) :
    SameFunctions (retainedExpSeries C D p hp l next control) (expBackgroundSeries C D p hp l next control) :=
  SameFunctions.refl _

/-- The selected exponential uses the graft of the actual later tail
and the positive increment. Its root estimate retains the sources of that
same evaluation. Source: 04-calculus.tex:315–354,356–402,407–429. -/
def retainedExpStep (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (hp0 : 0 < p.val) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l)) :
    PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)) :=
  let BA := graftBand (expBackgroundBandData C D p hp hp0 l next control)
  bandTailCoreOf BA
    (expBackgroundBandEstimates_with_source_controls_items C D p hp hp0 l next control hnext BA).choose

theorem retainedExpStep_keeps (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (hp0 : 0 < p.val) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l)) :
    (retainedExpStep C D p hp hp0 l next control hnext).KeepsOrders :=
  bandTailCoreOf_keepsOrders _ _

/-- One earlier band can retain its exact coefficient tails while reusing the
background exponential estimates. Source: 04-calculus.tex:315–354,362–385. -/
theorem retainedExpStep_exists (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (hp0 : 0 < p.val) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l)) :
    ∃ T : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)),
      T.KeepsOrders ∧ T.atlas =
        (graftBand (seriesBandData (expBackgroundBandData C D p hp hp0 l next control)
          (retainedExpSeries C D p hp l next control))).atlas := by
  exact ⟨retainedExpStep C D p hp hp0 l next control hnext,
    retainedExpStep_keeps C D p hp hp0 l next control hnext, rfl⟩

/-- The selected evaluation keeps a positive multiplier factor for each
finite demand, before the controlled family is chosen.
Source: 04-calculus.tex:315–354,356–402,407–429. The original finite formulas are retained on longer
backward intervals, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,315–354,356–402. -/
theorem retainedExpStep_sources (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (hp0 : 0 < p.val) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (source : CoefTailSourceControls next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l)) :
    ∃ theta : PacketRequest m n k b → ℝ, (∀ R, 0 < theta R) ∧
      TailFactorTransport (retainedExpStep C D p hp hp0 l next
        (expBackgroundProductControl_of_source C D p hp l next source) hnext) theta ∧
      TailBackstepStable (retainedExpStep C D p hp hp0 l next
        (expBackgroundProductControl_of_source C D p hp l next source) hnext) := by
  let control := expBackgroundProductControl_of_source C D p hp l next source
  let BA := graftBand (expBackgroundBandData C D p hp hp0 l next control)
  let root := expBackgroundBandEstimates_with_source_controls_items C D p hp hp0 l next control hnext BA
  obtain ⟨θ, hθ, child⟩ := tailSeriesSourceFactors_exists
    (expBackgroundSeries C D p hp l next control)
    (expBackgroundSeries_source_controls C D p hp l next source)
  refine ⟨bandSourceFactor p 0 (fun _ => (1 / 2 : ℝ)) θ, ?_, ?_, ?_⟩
  · intro R
    exact (bandSourceFactor_spec p 0 (fun _ => (1 / 2 : ℝ)) θ R
      (by norm_num) (fun a _ => hθ a (childReq p 0 a R))).1
  · exact bandTail_factorTransport BA root.choose (fun _ => (1 / 2 : ℝ)) θ
      (fun _ => by norm_num) hθ root.choose_spec.1.1 child
  · exact bandTail_backstep BA root.choose root.choose_spec.1.2 (tailSeries_backstep
      (expBackgroundSeries_source_controls C D p hp l next source))

theorem retainedExpStep_array (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (hp0 : 0 < p.val) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (sign : Bool) (ν : Retest.FlagExponent m) :
    ((retainedExpStep C D p hp hp0 l next control hnext).atlas.tree.array sign).coeff ν =
      if ∀ (q : Fin m) (_ : q.val < p.val), exponentCoordinates m ν q = 0 then
        ((((retainedExpSeries C D p hp l next control).coef (exponentCoordinates m ν p)).tail.atlas.tree.array
          sign).coeff ν) else 0 := by
  exact (graftBand (seriesBandData (expBackgroundBandData C D p hp hp0 l next control)
    (retainedExpSeries C D p hp l next control))).array sign ν

/-- The background exponential series reads only items, and only the data before the ceiling, when the later coefficient does.
Source: 04-calculus.tex:141–158,314–354. -/
theorem expBackgroundSeries_reads (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next)
    (hI : next.tail.ReadsItems) (hC : next.tail.ReadsBeforeCeiling) :
    (expBackgroundSeries C D p hp l next control).ReadsItems ∧
      (expBackgroundSeries C D p hp l next control).ReadsBeforeCeiling := by
  dsimp only [expBackgroundSeries]
  generalize_proofs
  exact ⟨TailSeries.mul_readsItems (control := by assumption) (TailSeries.later_readsItems hI)
      (TailSeries.exp_readsItems (hx := by assumption) (control := by assumption)
        (TailSeries.posPart_readsItems (backgroundSeries_readsItems C D p hp l))),
    TailSeries.mul_readsBeforeCeiling (control := by assumption) (TailSeries.later_readsBeforeCeiling hC)
      (TailSeries.exp_readsBeforeCeiling (hx := by assumption) (control := by assumption)
        (TailSeries.posPart_readsBeforeCeiling (backgroundSeries_readsBeforeCeiling C D p hp l)))⟩

/-- The step tail reads only items, and only the data before the ceiling, when the later coefficient does: its root
estimates ask the symbol demand and its children are the coefficients of the background exponential series.
Source: 04-calculus.tex:141–158,315–354. -/
theorem retainedExpStep_reads (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (hp0 : 0 < p.val) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (hI : next.tail.ReadsItems) (hC : next.tail.ReadsBeforeCeiling) :
    (retainedExpStep C D p hp hp0 l next control hnext).ReadsItems ∧
      (retainedExpStep C D p hp hp0 l next control hnext).ReadsBeforeCeiling := by
  have root := (expBackgroundBandEstimates_with_source_controls_items C D p hp hp0 l next control hnext
    (graftBand (expBackgroundBandData C D p hp hp0 l next control))).choose_spec.2
  have series := expBackgroundSeries_reads C D p hp l next control hI hC
  exact ⟨bandTailCoreOf_readsItems _ _ root.1 (fun a => series.1 a),
    bandTailCoreOf_readsBeforeCeiling _ _ root.2.1 (fun a => series.2 a)⟩

/-- The background exponential series names only the domains of its requests when the later coefficient does.
Source: 04-calculus.tex:141–158,314–354. -/
theorem expBackgroundSeries_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next) (hN : next.tail.KeepsNamed) :
    (expBackgroundSeries C D p hp l next control).KeepsNamed := by
  dsimp only [expBackgroundSeries]
  generalize_proofs
  exact TailSeries.mul_keepsNamed (control := by assumption) (TailSeries.later_keepsNamed hN)
    (TailSeries.exp_keepsNamed (hx := by assumption) (control := by assumption)
      (TailSeries.posPart_keepsNamed (backgroundSeries_keepsNamed C D p hp l)))

/-- The step tail names only the domains of its requests when the later coefficient does: its root estimates ask the symbol
demand and its children are the coefficients of the background exponential series. Source: 04-calculus.tex:141–158,315–354. -/
theorem retainedExpStep_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (hp0 : 0 < p.val) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (hN : next.tail.KeepsNamed) : (retainedExpStep C D p hp hp0 l next control hnext).KeepsNamed := by
  have demand := (expBackgroundBandEstimates_with_source_controls_items C D p hp hp0 l next control hnext
    (graftBand (expBackgroundBandData C D p hp hp0 l next control))).choose_spec.2.2.2.2
  have series := expBackgroundSeries_keepsNamed C D p hp l next control hN
  exact bandTailCoreOf_keepsNamed _ _ (fun R hR => demand R hR ▸ symbolDemand_namedWithin C p hp R)
    (fun a => series a)

end Hilbert16.RetestCompatibility.DerivativePassive
