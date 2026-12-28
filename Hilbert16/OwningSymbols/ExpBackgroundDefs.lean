import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficientSeries
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesExponential
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesLater
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPositivePart
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesProduct
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ExpBackgroundFormula
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The band series of a background exponential

Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : p.val + 1 < m)
  (hp0 : 0 < p.val) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)

open Hilbert16.IndependentDerivatives

/-- Each child of the positive increment has the bound for its original
background coefficient or the empty bound for a zero coefficient.
Source: 04-calculus.tex:141–158,315–354,407–429. -/
theorem expBackgroundIncrementSources :
    TailSeriesSourceControls (backgroundSeries C D p hp l).posPart := by
  apply tailSeriesPositivePart_source_controls
  intro a
  exact ⟨fun _ => 1, fun _ => zero_lt_one, backgroundSeriesOf_factorTransport C D p hp l a,
    backgroundSeries_backstep C D p hp l a⟩

/-- Every finite power of the increment uses just its own coefficients.
Source: 04-calculus.tex:245–313,315–354,407–429. -/
theorem expBackgroundPowerControl (d : ℕ) :
    (backgroundSeries C D p hp l).posPart.PowerControl d :=
  seriesPowerControl (expBackgroundIncrementSources C D p hp l) d

/-- The multiplier estimates used in the one product of a later
exponential with the series of its increment.
Source: 04-calculus.tex:245–313,315–354,407–429. -/
abbrev ExpBackgroundProductControl : Prop :=
  (TailSeries.later (i := p) (hi := hp) next).ProductControl
    (TailSeries.exp (backgroundSeries C D p hp l).posPart (TailSeries.posPart_positive _)
      (expBackgroundPowerControl C D p hp l))

/-- The later factor and the increment pay the product estimates at
every pair of exponents in the finite convolution.
Source: 04-calculus.tex:245–313,315–354,407–429. -/
theorem expBackgroundProductControl_of_source (h : CoefTailSourceControls next) :
    ExpBackgroundProductControl C D p hp l next :=
  seriesProductControl (tailSeriesLater_source_controls (i := p) (hi := hp) next h)
    (tailSeriesExp_source_controls _ _ (expBackgroundIncrementSources C D p hp l))

variable (control : ExpBackgroundProductControl C D p hp l next)

/-- The band-`p` series of `e^{b_{l,p}} = e^{b_{l,p+1}} exp(b_{l,p} - b_{l,p+1})`, given the
tail `next` of `e^{b_{l,p+1}}`: the later tail times the exponential of the strictly
positive part of the background series.
See 04-calculus.tex:141–158,314–350. -/
def expBackgroundSeries : TailSeries C D p hp :=
  TailSeries.mul (TailSeries.later next)
    (TailSeries.exp (backgroundSeries C D p hp l).posPart (TailSeries.posPart_positive _)
      (expBackgroundPowerControl C D p hp l)) control

/-- The band data of the background exponential: the children and coefficient tails of its
band series. Source: 04-calculus.tex:141–158,315–354. -/
def expBackgroundBandData :
    BandData C D p hp 0 (fun sign => liftedExp (C.background sign p l)) where
  children := fun _ => (expBackgroundSeries C D p hp l next control).support
  children_left_finite := fun _ M => (expBackgroundSeries C D p hp l next control).left_finite M
  coefficient := fun a => ((expBackgroundSeries C D p hp l next control).coef a).fn
  tail := fun a => ((expBackgroundSeries C D p hp l next control).coef a).tail
  tail_keeps := fun a => ((expBackgroundSeries C D p hp l next control).coef a).keeps
  absent := fun sign a ha => (expBackgroundSeries C D p hp l next control).absent_value a ha sign
  absent_tail := fun sign a ha ν => by
    rw [(expBackgroundSeries C D p hp l next control).absent_array a ha]
    rfl
  root_formula := fun sign => (expBackground_formula C sign p l).1
  root_independent := fun sign => (expBackground_formula C sign p l).2
  first := fun h => absurd h hp0.ne'

end

/-- The background exponential `e^{b_{l,j}}` at the input point of a fringe point, read at
the lift of band `j`. -/
def expBackgroundGerm (C : PacketCore Tag F n b) (j l : Fin m) {W : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a)) :
    ι → Bool → ℂ → ComplexSpace (n + k) → ℂ :=
  fun a sign z => repValue (liftedExp (C.background sign j l)) ((E a).lift sign j)
    ((A.test a).input z)

end Hilbert16.OwningSymbols
