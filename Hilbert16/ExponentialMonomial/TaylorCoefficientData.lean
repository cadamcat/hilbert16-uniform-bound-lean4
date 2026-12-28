import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueAppend
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueMul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueSmul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueTruncate
import Hilbert16.ExponentialMonomial.Pending.TaylorTermValueMul
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Finite evaluated coefficients of the band expansion -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ}

namespace TaylorSeries

/-- The evaluated coefficient, retaining the original finite multiplicities.
Source: 04-calculus.tex:245–277,315–346. -/
def coefficientValue (v : TermValuation m d) (c : ℝ) (x : TaylorSeries m d) : ℂ :=
  ((coeffAt c x).map fun τ => TaylorTerm.value v τ).sum

/-- Agreement of evaluated coefficients below one real cutoff.
Source: 04-calculus.tex:245–277,292–303. -/
def CoefficientsEqBelow (v : TermValuation m d) (M : ℝ)
    (x y : TaylorSeries m d) : Prop :=
  ∀ c : ℝ, c < M → coefficientValue v c x = coefficientValue v c y

end TaylorSeries

namespace BandExpansion

/-- The exact finite product of the original atlas-factor occurrences.
Source: 04-calculus.tex:292–303,315–346. -/
def factorProduct (K : BandChildren m d) (τ : TaylorTerm m d) :
    TaylorSeries m (d + 1) :=
  τ.factors.foldr (fun f acc => TaylorSeries.mul (factorSeries K f.1 f.2) acc)
    TaylorSeries.one

/-- The positive background and later-rate series at one common cutoff.
Source: 04-calculus.tex:315–346. -/
def positiveExpansion (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (τ : TaylorTerm m d) : TaylorSeries m (d + 1) :=
  TaylorSeries.mulTrunc M
    ((List.finRange m).foldr
      (fun l acc => TaylorSeries.mulTrunc M (backgroundFactor K M τ l) acc)
      TaylorSeries.one)
    (TaylorSeries.expTrunc M ((List.finRange m).flatMap fun l =>
      if d < l.val then TaylorSeries.smul (-(τ.rate l : ℂ)) (rateDifference F K M l)
      else []))

end BandExpansion

end Hilbert16.ExponentialMonomial
