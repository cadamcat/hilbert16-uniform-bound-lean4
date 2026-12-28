import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.FormalRadialWordJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteResidualOrder
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordDerivative
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.NormalizedRadialPrimitives
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `CanonicalInfinitePrimitives`

One declaration of `Hilbert16.Blueprint.Elimination.InfinitePrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter MeasureTheory
open scoped BigOperators Topology

/-- Actual infinite-anchor jets, fixed by an improper residual integral
and a zero remainder limit, independently of the admissible slow order.
The comparison concerns normalized inner values and has arbitrary power
accuracy in the outer anchor. Source: `06-additive.tex:978–1002`. -/
structure CanonicalInfinitePrimitives {S : SlowProfileList} {p length D : ℕ}
    {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
    {C : RadialSlowCoefficients A B D} (T : InfiniteRadialCoefficientJets C)
    (Y : NormalizedRadialPrimitives C) where
  value : InfiniteWordJets S p
  independent : ∀ i k word q w z, i ≤ k → k ≤ length → word.length ≤ D →
    C.threshold < q → q ≤ w → z ∈ C.zeroProfileBox →
    value i k word q w z = value i k word q w (zeroPositiveArguments S z)
  continuous : ∀ i k word q, i ≤ k → k ≤ length → word.length ≤ D → C.threshold < q →
    ContinuousOn (fun wz : ℝ × ComplexSpace (S.count + 1 + p) =>
      value i k word q wz.1 wz.2) (Ici q ×ˢ C.zeroProfileBox)
  analytic : ∀ i k word q w, i ≤ k → k ≤ length → word.length ≤ D →
    C.threshold < q → q ≤ w → AnalyticOnNhd ℂ (value i k word q w) C.zeroProfileBox
  empty_word : ∀ i word q w z, i ≤ length → word.length ≤ D → C.threshold < q →
    q ≤ w → z ∈ C.zeroProfileBox → value i i word q w z = if word = [] then 1 else 0
  equation : ∀ (e : Fin length) k word q w z, e.val < k → k ≤ length →
    word.length ≤ D → C.threshold < q → q < w → z ∈ C.zeroProfileBox →
    HasDerivAt (fun t => value e.val k word q t z)
      (infiniteWordDerivative A T.value value e k word q w z) w
  normalization : ∀ (e : Fin length) k word q z (J : ℕ), e.val < k → k ≤ length →
    word.length ≤ D → C.threshold < q → z ∈ C.zeroProfileBox →
    InfiniteResidualOrder A D J →
    (∀ w, q ≤ w →
      IntegrableOn (fun t => infiniteWordDerivative A T.value value e k word q t z -
        deriv (fun s => formalRadialWordJet B e.val k J word q s z) t) (Ioi w) ∧
      value e.val k word q w z - formalRadialWordJet B e.val k J word q w z =
        -∫ t in Ioi w, (infiniteWordDerivative A T.value value e k word q t z -
          deriv (fun s => formalRadialWordJet B e.val k J word q s z) t)) ∧
    Tendsto (fun w => value e.val k word q w z - formalRadialWordJet B e.val k J word q w z)
      atTop (𝓝 0)
  constant : ℝ
  constant_positive : 0 < constant
  cutoff : ℝ
  cutoff_positive : 0 < cutoff
  cutoff_small : cutoff ≤ min T.cutoff Y.cutoff
  inner_bound : ∀ i k word q z, i ≤ k → k ≤ length → word.length ≤ D →
    C.threshold < q → z ∈ C.zeroProfileBox →
    ‖(radialPower (slowWordDegree A.degree i k) q)⁻¹ * value i k word q q z‖ ≤
      constant * Real.rpow q (radialJetWeight S word : ℝ)
  inner_remainder : ∀ i k word q (J : ℕ) z, i ≤ k → k ≤ length → word.length ≤ D →
    C.threshold < q → 1 ≤ J → (J : ℝ) ≤ cutoff * q → z ∈ C.zeroProfileBox →
    ‖(radialPower (slowWordDegree A.degree i k) q)⁻¹ *
      (value i k word q q z - formalRadialWordJet B i k J word q q z)‖ ≤
      constant ^ (J + 1) * (J.factorial : ℝ) *
        Real.rpow q ((radialJetWeight S word : ℝ) - (J : ℝ))
  replacement : ∀ N : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ i k word q R z, i ≤ k → k ≤ length → word.length ≤ D →
    C.threshold < q → 4 * q < R → z ∈ C.zeroProfileBox →
    ‖(radialPower (slowWordDegree A.degree i k) q)⁻¹ *
      (complexProfileJet word (Y.value i k q R q) (zeroPositiveArguments S z) -
        value i k word q q z)‖ ≤ K * (R ^ N)⁻¹
