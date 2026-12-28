import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveAFormalCoefficients`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Common formal coefficients of the actual graph, fiber and slope
functions. Actual lateral remainders, weighted independent derivatives and
neighboring-anchor comparisons identify the formal data with those fields.
Source: `06-additive.tex:285–316,416–473,475–726`. -/
structure AdditiveAFormalCoefficients {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) where
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  profileRoom : 8 * profileRadius < L.profileRadius
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
  parameterRoom : 8 * parameterRadius < L.parameterRadius
  coefficient : AdditiveASlowEntry → ℕ →
    ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) → ℂ
  leading_graph : ∀ x, coefficient .graph 0 x = 0
  leading_fiber : ∀ m h x, coefficient (.fiber m h) 0 x = 0
  leading_slope : ∀ x, coefficient .slope 0 x = additiveAFormalStateSlope S x
  analytic : ∀ entry j, AnalyticOnNhd ℂ (coefficient entry j)
    {x | ‖fun i : Fin (S.slow.count + 1) => x (Fin.castAdd S.ordinaryDimension i)‖ <
      4 * profileRadius ∧
      ‖(fun i : Fin S.ordinaryDimension => x (Fin.natAdd (S.slow.count + 1) i)) -
        complexify S.parameterCenter‖ < 4 * parameterRadius}
  constant : ∀ length : ℕ, (Fin length → AdditiveASlowEntry) → ℝ
  constant_positive : ∀ length entries, 0 < constant length entries
  gevrey : ∀ length entries (e : Fin length) j x,
    ‖fun i : Fin (S.slow.count + 1) => x (Fin.castAdd S.ordinaryDimension i)‖ <
      4 * profileRadius →
    ‖(fun i : Fin S.ordinaryDimension => x (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < 4 * parameterRadius →
    ‖coefficient (entries e) j x‖ ≤ constant length entries ^ (j + 1) * (j.factorial : ℝ)
  fiberRadius : ℝ
  fiberRadius_positive : 0 < fiberRadius
  fiberRadius_smaller : fiberRadius < L.stateRadius / 2
  fiberMajorant : ℕ → ℕ → ℝ
  fiberMajorant_nonnegative : ∀ j m, 0 ≤ fiberMajorant j m
  fiber_majorizes : ∀ j m x,
    ‖fun i : Fin (S.slow.count + 1) => x (Fin.castAdd S.ordinaryDimension i)‖ <
      4 * profileRadius →
    ‖(fun i : Fin S.ordinaryDimension => x (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < 4 * parameterRadius →
    ‖coefficient (.fiber (m + 2) (by omega)) j x‖ ≤ fiberMajorant j m
  fiber_summable : ∀ j, Summable (fun m => fiberMajorant j m * fiberRadius ^ (m + 2))
  fiberConstant : ℝ
  fiberConstant_positive : 0 < fiberConstant
  fiber_gevrey : ∀ j, (∑' m, fiberMajorant j m * fiberRadius ^ (m + 2)) ≤
    fiberConstant ^ (j + 1) * (j.factorial : ℝ)
  fiberCoefficient : ℕ →
    (ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) × ℂ) → ℂ
  fiber_analytic : ∀ j, AnalyticOnNhd ℂ (fiberCoefficient j)
    {y | ‖fun i : Fin (S.slow.count + 1) => y.1 (Fin.castAdd S.ordinaryDimension i)‖ <
      4 * profileRadius ∧
      ‖(fun i : Fin S.ordinaryDimension => y.1 (Fin.natAdd (S.slow.count + 1) i)) -
        complexify S.parameterCenter‖ < 4 * parameterRadius ∧ ‖y.2‖ < fiberRadius}
  fiber_expansion : ∀ j x u,
    ‖fun i : Fin (S.slow.count + 1) => x (Fin.castAdd S.ordinaryDimension i)‖ <
      4 * profileRadius →
    ‖(fun i : Fin S.ordinaryDimension => x (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < 4 * parameterRadius → ‖u‖ < fiberRadius →
    HasSum (fun m => coefficient (.fiber (m + 2) (by omega)) j x * u ^ (m + 2))
      (fiberCoefficient j (x, u) - coefficient .graph j x - if j = 0 then u else 0)
  lateral_bound : ∀ entry D, ∃ K : ℝ, 0 < K ∧ ∀ upper q R x word,
    L.geometry.threshold < q → 4 * q < R → word.length ≤ D →
    additiveAWorkingPoint L profileRadius parameterRadius upper q R x →
    ‖complexProfileJet word (fun z => L.entry entry upper q R (x.1, x.2.1, z)) x.2.2‖ ≤
      K * Real.rpow ‖x.2.1‖ (radialJetWeight S.slow word : ℝ)
  lateral_remainder : ∀ entry D, ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ upper q R x word (J : ℕ), L.geometry.threshold < q → 4 * q < R →
    word.length ≤ D → 1 ≤ J → (J : ℝ) ≤ c * ‖x.2.1‖ →
    additiveAWorkingPoint L profileRadius parameterRadius upper q R x →
    ‖complexProfileJet word (fun z => L.entry entry upper q R (x.1, x.2.1, z) -
      additiveASlowPartial L coefficient entry J upper q R (x.1, x.2.1, z)) x.2.2‖ ≤
      K ^ (J + 1) * (J.factorial : ℝ) *
        Real.rpow ‖x.2.1‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ))
  fiber_remainder : ∀ D, ∃ (K c : ℝ) (M : ℕ → ℕ → ℝ), 0 < K ∧ 0 < c ∧
    (∀ J m, 0 ≤ M J m) ∧
    (∀ J, Summable (fun m => M J m * fiberRadius ^ (m + 2))) ∧
    (∀ J, (∑' m, M J m * fiberRadius ^ (m + 2)) ≤ K ^ (J + 1) * (J.factorial : ℝ)) ∧
    ∀ upper q R x word (J m : ℕ), L.geometry.threshold < q → 4 * q < R →
    word.length ≤ D → 1 ≤ J → (J : ℝ) ≤ c * ‖x.2.1‖ →
    additiveAWorkingPoint L profileRadius parameterRadius upper q R x →
    ‖complexProfileJet word (fun z =>
      L.entry (.fiber (m + 2) (by omega)) upper q R (x.1, x.2.1, z) -
        additiveASlowPartial L coefficient (.fiber (m + 2) (by omega)) J upper q R
          (x.1, x.2.1, z)) x.2.2‖ ≤
      M J m * Real.rpow ‖x.2.1‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ))
  neighbor_comparison : ∀ entry D, ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ upper q R R' w z word, L.geometry.threshold < q → 4 * q < R →
    R ≤ R' → R' ≤ 2 * R → w ∈ Icc q R → word.length ≤ D →
    z ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R' →
    ‖complexProfileJet word (fun a =>
      L.entry entry upper q R ((q : ℂ), (w : ℂ), a) -
        L.entry entry upper q R' ((q : ℂ), (w : ℂ), a)) z‖ ≤ K * Real.exp (-c * R)
  fiber_neighbor_comparison : ∀ D, ∃ (K c : ℝ) (M : ℕ → ℝ), 0 < K ∧ 0 < c ∧
    (∀ m, 0 ≤ M m) ∧ Summable (fun m => M m * fiberRadius ^ (m + 2)) ∧
    (∑' m, M m * fiberRadius ^ (m + 2)) ≤ K ∧
    ∀ upper q R R' w z word m, L.geometry.threshold < q → 4 * q < R →
    R ≤ R' → R' ≤ 2 * R → w ∈ Icc q R → word.length ≤ D →
    z ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R' →
    ‖complexProfileJet word (fun a =>
      L.entry (.fiber (m + 2) (by omega)) upper q R ((q : ℂ), (w : ℂ), a) -
        L.entry (.fiber (m + 2) (by omega)) upper q R' ((q : ℂ), (w : ℂ), a)) z‖ ≤
      M m * Real.exp (-c * R)
