import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `NormalizedRadialPrimitives`

One declaration of `Hilbert16.Blueprint.Elimination.RadialPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators

/-- The exact outer-normalized finite triangular solution, together with
weighted inward estimates. The integer normalization order is at least one
on the remaining bounded outer-radius range; it depends only on the outer
anchor and stays frozen in every independent derivative.
Source: `06-additive.tex:813–826,836–968`. -/
structure NormalizedRadialPrimitives {S : SlowProfileList} {p length D : ℕ}
    {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
    (C : RadialSlowCoefficients A B D) where
  epsilon : ℝ
  epsilon_positive : 0 < epsilon
  epsilon_small : epsilon < 1
  epsilon_optimal : 4 * B.constant * epsilon < 1
  cutoff : ℝ
  cutoff_positive : 0 < cutoff
  cutoff_small : cutoff ≤ min C.cutoff epsilon
  constant : ℝ
  constant_positive : 0 < constant
  value : ℕ → ℕ → ℝ → ℝ → ℝ → ComplexSpace (S.count + 1 + p) → ℂ
  continuous : ∀ i k q R z, i ≤ k → k ≤ length → C.threshold < q → 4 * q < R →
    z ∈ C.box R → ContinuousOn (fun w => value i k q R w z) (Icc q R)
  analytic : ∀ i k q R w, i ≤ k → k ≤ length → C.threshold < q → 4 * q < R →
    w ∈ Icc q R → AnalyticOnNhd ℂ (value i k q R w) (C.box R)
  empty_word : ∀ i q R w z, i ≤ length → C.threshold < q → 4 * q < R →
    w ∈ Icc q R → z ∈ C.box R → value i i q R w z = 1
  equation : ∀ (e : Fin length) k q R w z, e.val < k → k ≤ length →
    C.threshold < q → 4 * q < R → w ∈ Ioo q R → z ∈ C.box R →
    HasDerivAt (fun t => value e.val k q R t z)
      (radialPower (A.degree e) w / (w : ℂ) *
        C.coefficient q R e w z * value (e.val + 1) k q R w z) w
  normalization : ∀ i k q R z, i ≤ k → k ≤ length → C.threshold < q → 4 * q < R →
    z ∈ C.box R → value i k q R R z =
      radialWordPartial B i k (max 1 ⌊epsilon * R⌋₊) q R z
  inner_bound : ∀ i k q R word z, i ≤ k → k ≤ length →
    C.threshold < q → 4 * q < R → word.length ≤ D → z ∈ C.box R →
    ‖complexProfileJet word (fun x =>
      (radialPower (slowWordDegree A.degree i k) q)⁻¹ * value i k q R q x) z‖ ≤
      constant * Real.rpow q (radialJetWeight S word : ℝ)
  inner_remainder : ∀ i k q R word (J : ℕ) z, i ≤ k → k ≤ length →
    C.threshold < q → 4 * q < R → word.length ≤ D →
    1 ≤ J → (J : ℝ) ≤ cutoff * q → z ∈ C.box R →
    ‖complexProfileJet word (fun x => (radialPower (slowWordDegree A.degree i k) q)⁻¹ *
      (value i k q R q x - radialWordPartial B i k J q q x)) z‖ ≤
      constant ^ (J + 1) * (J.factorial : ℝ) *
        Real.rpow q ((radialJetWeight S word : ℝ) - (J : ℝ))
