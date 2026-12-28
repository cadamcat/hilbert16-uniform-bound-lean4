import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Parts of the formal slow coefficients of the damped additive model

The formal coefficients in powers of `1 / w` of the graph, of the fiber
coefficients and of the original state slope are determined by the field and
the damping sign alone; their analyticity, Gevrey bounds and fiber sums do not
involve a lateral linearization. The comparison with an actual lateral
linearization consists of two further parts: weighted Gevrey errors on padded
interiors, and exponentially small differences between neighboring outer
anchors. The three parts are assembled without further choices.
Source: `06-additive.tex:285–316,416–473,475–726`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The formal slow coefficients of the actual graph, fiber and slope
functions of one damped additive model, on fixed profile, parameter and fiber
rooms. Source: `06-additive.tex:285–316,475–560`. -/
structure AdditiveAFormalSeries (S : AdditiveASpec) where
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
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

/-- Weighted Gevrey bounds and errors of the actual lateral entries against
the formal series, on padded lateral interiors.
Source: `06-additive.tex:560–694`. -/
def LateralEstimates {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (F : AdditiveAFormalSeries S) : Prop :=
  (∀ entry D, ∃ K : ℝ, 0 < K ∧ ∀ upper q R x word,
    L.geometry.threshold < q → 4 * q < R → word.length ≤ D →
    additiveAWorkingPoint L F.profileRadius F.parameterRadius upper q R x →
    ‖complexProfileJet word (fun z => L.entry entry upper q R (x.1, x.2.1, z)) x.2.2‖ ≤
      K * Real.rpow ‖x.2.1‖ (radialJetWeight S.slow word : ℝ)) ∧
  (∀ entry D, ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ upper q R x word (J : ℕ), L.geometry.threshold < q → 4 * q < R →
    word.length ≤ D → 1 ≤ J → (J : ℝ) ≤ c * ‖x.2.1‖ →
    additiveAWorkingPoint L F.profileRadius F.parameterRadius upper q R x →
    ‖complexProfileJet word (fun z => L.entry entry upper q R (x.1, x.2.1, z) -
      additiveASlowPartial L F.coefficient entry J upper q R (x.1, x.2.1, z)) x.2.2‖ ≤
      K ^ (J + 1) * (J.factorial : ℝ) *
        Real.rpow ‖x.2.1‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ))) ∧
  (∀ D, ∃ (K c : ℝ) (M : ℕ → ℕ → ℝ), 0 < K ∧ 0 < c ∧
    (∀ J m, 0 ≤ M J m) ∧
    (∀ J, Summable (fun m => M J m * F.fiberRadius ^ (m + 2))) ∧
    (∀ J, (∑' m, M J m * F.fiberRadius ^ (m + 2)) ≤ K ^ (J + 1) * (J.factorial : ℝ)) ∧
    ∀ upper q R x word (J m : ℕ), L.geometry.threshold < q → 4 * q < R →
    word.length ≤ D → 1 ≤ J → (J : ℝ) ≤ c * ‖x.2.1‖ →
    additiveAWorkingPoint L F.profileRadius F.parameterRadius upper q R x →
    ‖complexProfileJet word (fun z =>
      L.entry (.fiber (m + 2) (by omega)) upper q R (x.1, x.2.1, z) -
        additiveASlowPartial L F.coefficient (.fiber (m + 2) (by omega)) J upper q R
          (x.1, x.2.1, z)) x.2.2‖ ≤
      M J m * Real.rpow ‖x.2.1‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ)))

/-- Neighboring outer anchors give exponentially close actual entries on the
common radial working interval, including at the inner radius.
Source: `06-additive.tex:696–726`. -/
def NeighborComparisons {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (F : AdditiveAFormalSeries S) : Prop :=
  (∀ entry D, ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ upper q R R' w z word, L.geometry.threshold < q → 4 * q < R →
    R ≤ R' → R' ≤ 2 * R → w ∈ Icc q R → word.length ≤ D →
    z ∈ radialProfileBox S.slow (complexify S.parameterCenter) F.profileRadius
      F.parameterRadius R' →
    ‖complexProfileJet word (fun a =>
      L.entry entry upper q R ((q : ℂ), (w : ℂ), a) -
        L.entry entry upper q R' ((q : ℂ), (w : ℂ), a)) z‖ ≤ K * Real.exp (-c * R)) ∧
  (∀ D, ∃ (K c : ℝ) (M : ℕ → ℝ), 0 < K ∧ 0 < c ∧
    (∀ m, 0 ≤ M m) ∧ Summable (fun m => M m * F.fiberRadius ^ (m + 2)) ∧
    (∑' m, M m * F.fiberRadius ^ (m + 2)) ≤ K ∧
    ∀ upper q R R' w z word m, L.geometry.threshold < q → 4 * q < R →
    R ≤ R' → R' ≤ 2 * R → w ∈ Icc q R → word.length ≤ D →
    z ∈ radialProfileBox S.slow (complexify S.parameterCenter) F.profileRadius
      F.parameterRadius R' →
    ‖complexProfileJet word (fun a =>
      L.entry (.fiber (m + 2) (by omega)) upper q R ((q : ℂ), (w : ℂ), a) -
        L.entry (.fiber (m + 2) (by omega)) upper q R' ((q : ℂ), (w : ℂ), a)) z‖ ≤
      M m * Real.exp (-c * R))

/-- Assemble the formal series and its two comparisons with an actual
lateral linearization into the formal coefficient record. -/
def formalCoefficientsOfParts {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (F : AdditiveAFormalSeries S) (hprofile : 8 * F.profileRadius < L.profileRadius)
    (hparameter : 8 * F.parameterRadius < L.parameterRadius)
    (hfiber : F.fiberRadius < L.stateRadius / 2)
    (hlateral : LateralEstimates L F) (hneighbor : NeighborComparisons L F) :
    AdditiveAFormalCoefficients L where
  profileRadius := F.profileRadius
  profileRadius_positive := F.profileRadius_positive
  profileRoom := hprofile
  parameterRadius := F.parameterRadius
  parameterRadius_positive := F.parameterRadius_positive
  parameterRoom := hparameter
  coefficient := F.coefficient
  leading_graph := F.leading_graph
  leading_fiber := F.leading_fiber
  leading_slope := F.leading_slope
  analytic := F.analytic
  constant := F.constant
  constant_positive := F.constant_positive
  gevrey := F.gevrey
  fiberRadius := F.fiberRadius
  fiberRadius_positive := F.fiberRadius_positive
  fiberRadius_smaller := hfiber
  fiberMajorant := F.fiberMajorant
  fiberMajorant_nonnegative := F.fiberMajorant_nonnegative
  fiber_majorizes := F.fiber_majorizes
  fiber_summable := F.fiber_summable
  fiberConstant := F.fiberConstant
  fiberConstant_positive := F.fiberConstant_positive
  fiber_gevrey := F.fiber_gevrey
  fiberCoefficient := F.fiberCoefficient
  fiber_analytic := F.fiber_analytic
  fiber_expansion := F.fiber_expansion
  lateral_bound := hlateral.1
  lateral_remainder := hlateral.2.1
  fiber_remainder := hlateral.2.2
  neighbor_comparison := hneighbor.1
  fiber_neighbor_comparison := hneighbor.2

theorem formalCoefficientsOfParts_profileRadius {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) (F : AdditiveAFormalSeries S) (h₁ h₂ h₃ h₄ h₅) :
    (formalCoefficientsOfParts L F h₁ h₂ h₃ h₄ h₅).profileRadius = F.profileRadius := rfl

theorem formalCoefficientsOfParts_parameterRadius {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) (F : AdditiveAFormalSeries S) (h₁ h₂ h₃ h₄ h₅) :
    (formalCoefficientsOfParts L F h₁ h₂ h₃ h₄ h₅).parameterRadius = F.parameterRadius := rfl

theorem formalCoefficientsOfParts_fiberRadius {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) (F : AdditiveAFormalSeries S) (h₁ h₂ h₃ h₄ h₅) :
    (formalCoefficientsOfParts L F h₁ h₂ h₃ h₄ h₅).fiberRadius = F.fiberRadius := rfl

end Hilbert16.AdditiveA
