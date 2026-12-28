import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-!
# The flag evaluation of a function of small arguments

A function of the small arguments of a flag presentation and of the ordinary
inputs, analytic near zero small arguments and the base point, has a formal flag
expansion: each Taylor coefficient in the small arguments, as an ordinary germ,
times the product of the arguments' shift monomials with their ordinary factor
germs. Coincident exponent tuples are added. This is the formal counterpart of
the terminal extraction.

Source: `07-regular.tex:478–509`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

namespace FlagPresentation

/-- The flag exponent of a product of small arguments. -/
def productExponent (P : FlagPresentation E) (β : Fin P.count → ℕ) : FlagExponent m :=
  exponentOfCoordinates m (∑ t, (β t : ℝ) • P.exponent t)

/-- The germ at the base point of the Taylor coefficient of order `β` in the small arguments
at zero small arguments. -/
def smallCoeffGerm (P : FlagPresentation E) (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (β : Fin P.count → ℕ) : ComplexOrdinaryGerm b :=
  ordinaryGermAt b fun t => smallTaylorCoeff f (0, complexify t) β

/-- The germ at the base point of the ordinary factor of a small argument. -/
def factorGerm (P : FlagPresentation E) (t : Fin P.count) : ComplexOrdinaryGerm b :=
  ordinaryGermAt b fun s => P.factor t (complexify s)

/-- The flag evaluation of a function of the small arguments. -/
def flagEvaluation (P : FlagPresentation E) (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ) :
    FlagArray m n b := by
  classical
  exact arrayOfCoeff fun ν => ∑ᶠ β : Fin P.count → ℕ,
    if P.productExponent β = ν then P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t else 0

/-- A function of the small arguments analytic on a product of a ball of small arguments about
zero with an open neighbourhood of the complexified base point. -/
def SmallAnalytic (P : FlagPresentation E) (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ) : Prop :=
  ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
    AnalyticOnNhd ℂ f (Metric.ball 0 ρ ×ˢ V)

end FlagPresentation

end Hilbert16.OneRateLayers
