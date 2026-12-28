import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Actual
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Parts of the formal slow coefficients of the residual transformation

The formal coefficients in powers of `1 / w`, their analyticity, Gevrey bounds
and fixed-side tail sums are determined by the field alone. The comparison
with an actual residual transformation consists of three further parts: the
actual fixed-side tails after state differentiation, weighted Gevrey bounds and
errors on padded interiors, and exponentially small differences between
neighbouring outer anchors. The parts are assembled without further choices.
Source: `06-additive.tex:285–316,416–726`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The formal slow coefficients of one residual model on fixed profile, ordinary and
fast rooms, with the analyticity, Gevrey and fixed-side tail fields of the formal
coefficient record. Source: `06-additive.tex:285–316,416–560`. -/
structure ResidualFormalSeries (S : AdditiveBSpec) where
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  ordinaryRadius : ℝ
  ordinaryRadius_positive : 0 < ordinaryRadius
  fastRadius : ℝ
  fastRadius_positive : 0 < fastRadius
  coefficient : AdditiveBFormalArray S
  transform_support : ∀ μ j x, additiveImbalance S μ = 0 → coefficient true μ j x = 0
  drift_support : ∀ μ j x, additiveLeftCharge S μ = 0 ∨ additiveImbalance S μ ≠ 0 →
    coefficient false μ j x = 0
  analytic : ∀ e j, AnalyticOnNhd ℂ (additiveBFormalEntry coefficient e j)
    (additiveBFormalBox S (4 * profileRadius) (4 * ordinaryRadius))
  constant : ∀ length : ℕ, (Fin length → AdditiveBSlowEntry S) → ℝ
  constant_positive : ∀ length entries, 0 < constant length entries
  gevrey : ∀ length entries (e : Fin length) j x,
    x ∈ additiveBFormalBox S (4 * profileRadius) (4 * ordinaryRadius) →
    ‖additiveBFormalEntry coefficient (entries e) j x‖ ≤
      constant length entries ^ (j + 1) * (j.factorial : ℝ)
  tailConstant : Bool → AdditiveBTailRequest S → ℕ → ℝ
  tailConstant_positive : ∀ kind (r : AdditiveBTailRequest S) d, 0 < tailConstant kind r d
  formalMajorant : Bool → (r : AdditiveBTailRequest S) → ℕ → ℕ →
    (Fin r.dimension → ℕ) → ℝ
  formalMajorant_nonnegative : ∀ kind (r : AdditiveBTailRequest S) d j ν,
    0 ≤ formalMajorant kind r d j ν
  formal_majorizes : ∀ kind (r : AdditiveBTailRequest S) d j ν x,
    x ∈ additiveBFormalBox S (4 * profileRadius) (4 * ordinaryRadius) →
    ‖additiveBFormalEntry coefficient ⟨kind, r.index ν, d⟩ j x‖ ≤ formalMajorant kind r d j ν
  formal_summable : ∀ kind (r : AdditiveBTailRequest S) d j, Summable (fun ν =>
    formalMajorant kind r d j ν * fastRadius ^ additiveFastDegree ν)
  formal_tail_gevrey : ∀ kind (r : AdditiveBTailRequest S) d j,
    (∑' ν, formalMajorant kind r d j ν * fastRadius ^ additiveFastDegree ν) ≤
      tailConstant kind r d ^ (j + 1) * (j.factorial : ℝ)
  formalTail : Bool → (r : AdditiveBTailRequest S) → ℕ → ℕ →
    (AdditiveBSlowArguments S × ComplexSpace r.dimension) → ℂ
  formal_tail_analytic : ∀ kind (r : AdditiveBTailRequest S) d j,
    AnalyticOnNhd ℂ (formalTail kind r d j)
      {y | y.1 ∈ additiveBFormalBox S (4 * profileRadius) (4 * ordinaryRadius) ∧
        ‖y.2‖ < fastRadius}
  formal_tail_sum : ∀ kind (r : AdditiveBTailRequest S) d j x v,
    x ∈ additiveBFormalBox S (4 * profileRadius) (4 * ordinaryRadius) → ‖v‖ < fastRadius →
    HasSum (fun ν => additiveBFormalEntry coefficient ⟨kind, r.index ν, d⟩ j x *
      fastMonomial v ν) (formalTail kind r d j (x, v))

/-- The actual fixed-side tails of a residual transformation, after any state
derivative, at the slow working points of the given rooms.
Source: `06-additive.tex:285–316`. -/
def ResidualActualTails {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (profileRadius ordinaryRadius fastRadius : ℝ) : Prop :=
  ∀ kind (r : AdditiveBTailRequest S) d upper q R qArg w z v,
    T.geometry.threshold < q → 4 * q < R →
    additiveBSlowWorkingPoint T profileRadius ordinaryRadius upper q R qArg w z →
    ‖v‖ < fastRadius → HasSum (fun ν =>
      T.entry ⟨kind, r.index ν, d⟩ upper q R (additiveBSlowPoint S qArg w z) * fastMonomial v ν)
      (r.actual T kind d upper q R (additiveBSlowPoint S qArg w z) v)

/-- Weighted jet bounds of the actual entries of every fixed-side tail, and weighted
Gevrey errors against the optimal truncations of the formal array `c`, on padded
interiors, with summable majorants on the fast radius.
Source: `06-additive.tex:560–694`. -/
def ResidualLateralEstimates {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (c : AdditiveBFormalArray S) (profileRadius ordinaryRadius fastRadius : ℝ) : Prop :=
  (∀ kind (r : AdditiveBTailRequest S) d D, ∃ (K : ℝ) (M : (Fin r.dimension → ℕ) → ℝ),
    0 < K ∧ (∀ ν, 0 ≤ M ν) ∧
    Summable (fun ν => M ν * fastRadius ^ additiveFastDegree ν) ∧
    (∑' ν, M ν * fastRadius ^ additiveFastDegree ν) ≤ K ∧
    ∀ upper q R qArg w z word ν, T.geometry.threshold < q → 4 * q < R → word.length ≤ D →
    additiveBSlowWorkingPoint T profileRadius ordinaryRadius upper q R qArg w z →
    ‖complexProfileJet word (fun a => T.entry ⟨kind, r.index ν, d⟩ upper q R
      (additiveBSlowPoint S qArg w a)) z‖ ≤ M ν * Real.rpow ‖w‖ (radialJetWeight S.slow word : ℝ)) ∧
  (∀ kind (r : AdditiveBTailRequest S) d D, ∃ (K c' : ℝ) (M : ℕ → (Fin r.dimension → ℕ) → ℝ),
    0 < K ∧ 0 < c' ∧ (∀ J ν, 0 ≤ M J ν) ∧
    (∀ J, Summable (fun ν => M J ν * fastRadius ^ additiveFastDegree ν)) ∧
    (∀ J, (∑' ν, M J ν * fastRadius ^ additiveFastDegree ν) ≤
      K ^ (J + 1) * (J.factorial : ℝ)) ∧
    ∀ upper q R qArg w z word (J : ℕ) ν,
    T.geometry.threshold < q → 4 * q < R → word.length ≤ D →
    1 ≤ J → (J : ℝ) ≤ c' * ‖w‖ →
    additiveBSlowWorkingPoint T profileRadius ordinaryRadius upper q R qArg w z →
    ‖complexProfileJet word (fun a => T.entry ⟨kind, r.index ν, d⟩ upper q R
      (additiveBSlowPoint S qArg w a) - additiveBSlowPartial T c
        ⟨kind, r.index ν, d⟩ J upper q R (additiveBSlowPoint S qArg w a)) z‖ ≤
      M J ν * Real.rpow ‖w‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ)))

/-- Neighbouring outer anchors give exponentially close actual entries of every
fixed-side tail on the common radial working interval, including at the inner
radius, with summable majorants on the fast radius.
Source: `06-additive.tex:696–726`. -/
def ResidualNeighborComparisons {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (profileRadius ordinaryRadius fastRadius : ℝ) : Prop :=
  ∀ kind (r : AdditiveBTailRequest S) d D, ∃ (K c : ℝ) (M : (Fin r.dimension → ℕ) → ℝ),
    0 < K ∧ 0 < c ∧ (∀ ν, 0 ≤ M ν) ∧
    Summable (fun ν => M ν * fastRadius ^ additiveFastDegree ν) ∧
    (∑' ν, M ν * fastRadius ^ additiveFastDegree ν) ≤ K ∧
    ∀ upper q R R' w z word ν, T.geometry.threshold < q → 4 * q < R →
    R ≤ R' → R' ≤ 2 * R → w ∈ Icc q R → word.length ≤ D →
    z ∈ radialProfileBox S.slow (additiveBSlowCenter S) profileRadius ordinaryRadius R' →
    ‖complexProfileJet word (fun a =>
      T.entry ⟨kind, r.index ν, d⟩ upper q R (additiveBSlowPoint S q w a) -
      T.entry ⟨kind, r.index ν, d⟩ upper q R' (additiveBSlowPoint S q w a)) z‖ ≤
      M ν * Real.exp (-c * R)

/-- Assemble the formal series and its three comparisons with an actual residual
transformation into the formal coefficient record. -/
def residualFormalCoefficientsOfParts {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (F : ResidualFormalSeries S) (hprofile : 8 * F.profileRadius < T.profileRadius)
    (hordinary : 8 * F.ordinaryRadius < min T.parameterRadius T.stateRadius)
    (hfast : 2 * F.fastRadius < T.fastRadius)
    (htails : ResidualActualTails T F.profileRadius F.ordinaryRadius F.fastRadius)
    (hlateral : ResidualLateralEstimates T F.coefficient F.profileRadius F.ordinaryRadius
      F.fastRadius)
    (hneighbor : ResidualNeighborComparisons T F.profileRadius F.ordinaryRadius F.fastRadius) :
    AdditiveBFormalCoefficients T where
  profileRadius := F.profileRadius
  profileRadius_positive := F.profileRadius_positive
  profileRoom := hprofile
  ordinaryRadius := F.ordinaryRadius
  ordinaryRadius_positive := F.ordinaryRadius_positive
  ordinaryRoom := hordinary
  fastRadius := F.fastRadius
  fastRadius_positive := F.fastRadius_positive
  fastRoom := hfast
  coefficient := F.coefficient
  transform_support := F.transform_support
  drift_support := F.drift_support
  analytic := F.analytic
  constant := F.constant
  constant_positive := F.constant_positive
  gevrey := F.gevrey
  tailConstant := F.tailConstant
  tailConstant_positive := F.tailConstant_positive
  formalMajorant := F.formalMajorant
  formalMajorant_nonnegative := F.formalMajorant_nonnegative
  formal_majorizes := F.formal_majorizes
  formal_summable := F.formal_summable
  formal_tail_gevrey := F.formal_tail_gevrey
  formalTail := F.formalTail
  formal_tail_analytic := F.formal_tail_analytic
  formal_tail_sum := F.formal_tail_sum
  actual_tail_sum := htails
  lateral_bound := hlateral.1
  lateral_remainder := hlateral.2
  neighbor_comparison := hneighbor

end Hilbert16.AdditiveB
