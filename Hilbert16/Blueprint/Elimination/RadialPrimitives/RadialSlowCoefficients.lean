import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowPartial
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `RadialSlowCoefficients`

One declaration of `Hilbert16.Blueprint.Elimination.RadialPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators

/-- Actual radial restrictions of the slow coefficients, on a fixed
finite differentiated request. Their formal coefficients are exactly `A`,
and the common boxes lie strictly inside those of `B`. The bounds precede
both anchors and every admissible slow truncation order.
Source: `06-additive.tex:285–316,666–694,843–886`. -/
structure RadialSlowCoefficients {S : SlowProfileList} {p length : ℕ}
    (A : AdditiveSlowSeries S p length) (B : FormalSlowPrimitives A) (jetOrder : ℕ) where
  threshold : ℝ
  threshold_large : 1 < threshold
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  profileRadius_smaller : profileRadius < B.profileRadius
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
  parameterRadius_smaller : parameterRadius < B.parameterRadius
  coefficient : ℝ → ℝ → Fin length → ℝ → ComplexSpace (S.count + 1 + p) → ℂ
  continuous : ∀ q R e, threshold < q → 4 * q < R →
    ContinuousOn (fun wz : ℝ × ComplexSpace (S.count + 1 + p) =>
      coefficient q R e wz.1 wz.2)
      (Icc q R ×ˢ radialProfileBox S A.parameterCenter profileRadius parameterRadius R)
  analytic : ∀ q R e w, threshold < q → 4 * q < R → w ∈ Icc q R →
    AnalyticOnNhd ℂ (coefficient q R e w)
      (radialProfileBox S A.parameterCenter profileRadius parameterRadius R)
  constant : ℝ
  constant_positive : 0 < constant
  cutoff : ℝ
  cutoff_positive : 0 < cutoff
  bounded : ∀ q R e word w z, threshold < q → 4 * q < R →
    word.length ≤ jetOrder → w ∈ Icc q R →
    z ∈ radialProfileBox S A.parameterCenter profileRadius parameterRadius R →
    ‖complexProfileJet word (coefficient q R e w) z‖ ≤
      constant * Real.rpow w (radialJetWeight S word : ℝ)
  remainder : ∀ q R e word (J : ℕ) w z, threshold < q → 4 * q < R →
    word.length ≤ jetOrder → 1 ≤ J → (J : ℝ) ≤ cutoff * w → w ∈ Icc q R →
    z ∈ radialProfileBox S A.parameterCenter profileRadius parameterRadius R →
    ‖complexProfileJet word
      (fun x => coefficient q R e w x - radialSlowPartial A e J q w x) z‖ ≤
      constant ^ (J + 1) * (J.factorial : ℝ) *
        Real.rpow w ((radialJetWeight S word : ℝ) - (J : ℝ))
