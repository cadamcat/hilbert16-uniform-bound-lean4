import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteSlowJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowPartial
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `InfiniteRadialCoefficientJets`

One declaration of `Hilbert16.Blueprint.Elimination.InfinitePrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter MeasureTheory
open scoped BigOperators Topology

/-- Canonical nonprimitive jets identified with the actual finite
coefficient functions on their common working interval. Individual Gevrey
estimates alone would not identify these jets.
Source: `06-additive.tex:696–726,978–985`. -/
structure InfiniteRadialCoefficientJets {S : SlowProfileList} {p length D : ℕ}
    {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
    (C : RadialSlowCoefficients A B D) where
  value : InfiniteSlowJets S p length
  independent : ∀ q e word w z, C.threshold < q → word.length ≤ D → q ≤ w →
    z ∈ C.zeroProfileBox → value q e word w z = value q e word w (zeroPositiveArguments S z)
  continuous : ∀ q e word, C.threshold < q → word.length ≤ D →
    ContinuousOn (fun wz : ℝ × ComplexSpace (S.count + 1 + p) =>
      value q e word wz.1 wz.2) (Ici q ×ˢ C.zeroProfileBox)
  analytic : ∀ q e word w, C.threshold < q → word.length ≤ D → q ≤ w →
    AnalyticOnNhd ℂ (value q e word w) C.zeroProfileBox
  constant : ℝ
  constant_positive : 0 < constant
  cutoff : ℝ
  cutoff_positive : 0 < cutoff
  decay : ℝ
  decay_positive : 0 < decay
  bounded : ∀ q e word w z, C.threshold < q → word.length ≤ D → q ≤ w →
    z ∈ C.zeroProfileBox → ‖value q e word w z‖ ≤
      constant * Real.rpow w (radialJetWeight S word : ℝ)
  remainder : ∀ q e word (J : ℕ) w z, C.threshold < q → word.length ≤ D →
    1 ≤ J → (J : ℝ) ≤ cutoff * w → q ≤ w → z ∈ C.zeroProfileBox →
    ‖value q e word w z - complexProfileJet word
      (radialSlowPartial A e J q w) (zeroPositiveArguments S z)‖ ≤
      constant ^ (J + 1) * (J.factorial : ℝ) *
        Real.rpow w ((radialJetWeight S word : ℝ) - (J : ℝ))
  finite_comparison : ∀ q R e word w z, C.threshold < q → 4 * q < R →
    word.length ≤ D → w ∈ Icc q R → z ∈ C.zeroProfileBox →
    ‖complexProfileJet word (C.coefficient q R e w) (zeroPositiveArguments S z) -
      value q e word w z‖ ≤ constant * Real.exp (-decay * R)
