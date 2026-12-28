import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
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
# `AdditiveBFormalCoefficients`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidualSlow`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Common slow series of the actual residual coefficients. All radii
precede every side index, state derivative, slow order and finite jet request.
Majorants bound individual coefficient suprema before their weighted sum.
Source: `06-additive.tex:285–316,416–726`. -/
structure AdditiveBFormalCoefficients {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) where
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  profileRoom : 8 * profileRadius < T.profileRadius
  ordinaryRadius : ℝ
  ordinaryRadius_positive : 0 < ordinaryRadius
  ordinaryRoom : 8 * ordinaryRadius < min T.parameterRadius T.stateRadius
  fastRadius : ℝ
  fastRadius_positive : 0 < fastRadius
  fastRoom : 2 * fastRadius < T.fastRadius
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
  formalMajorant_nonnegative : ∀ kind (r : AdditiveBTailRequest S) d j ν, 0 ≤ formalMajorant kind r d j ν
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
  formal_tail_analytic : ∀ kind (r : AdditiveBTailRequest S) d j, AnalyticOnNhd ℂ (formalTail kind r d j)
    {y | y.1 ∈ additiveBFormalBox S (4 * profileRadius) (4 * ordinaryRadius) ∧
      ‖y.2‖ < fastRadius}
  formal_tail_sum : ∀ kind (r : AdditiveBTailRequest S) d j x v,
    x ∈ additiveBFormalBox S (4 * profileRadius) (4 * ordinaryRadius) → ‖v‖ < fastRadius →
    HasSum (fun ν => additiveBFormalEntry coefficient ⟨kind, r.index ν, d⟩ j x *
      fastMonomial v ν) (formalTail kind r d j (x, v))
  actual_tail_sum : ∀ kind (r : AdditiveBTailRequest S) d upper q R qArg w z v,
    T.geometry.threshold < q → 4 * q < R →
    additiveBSlowWorkingPoint T profileRadius ordinaryRadius upper q R qArg w z →
    ‖v‖ < fastRadius → HasSum (fun ν =>
      T.entry ⟨kind, r.index ν, d⟩ upper q R (additiveBSlowPoint S qArg w z) * fastMonomial v ν)
      (r.actual T kind d upper q R (additiveBSlowPoint S qArg w z) v)
  lateral_bound : ∀ kind (r : AdditiveBTailRequest S) d D, ∃ (K : ℝ) (M : (Fin r.dimension → ℕ) → ℝ),
    0 < K ∧ (∀ ν, 0 ≤ M ν) ∧
    Summable (fun ν => M ν * fastRadius ^ additiveFastDegree ν) ∧
    (∑' ν, M ν * fastRadius ^ additiveFastDegree ν) ≤ K ∧
    ∀ upper q R qArg w z word ν, T.geometry.threshold < q → 4 * q < R → word.length ≤ D →
    additiveBSlowWorkingPoint T profileRadius ordinaryRadius upper q R qArg w z →
    ‖complexProfileJet word (fun a => T.entry ⟨kind, r.index ν, d⟩ upper q R
      (additiveBSlowPoint S qArg w a)) z‖ ≤ M ν * Real.rpow ‖w‖ (radialJetWeight S.slow word : ℝ)
  lateral_remainder : ∀ kind (r : AdditiveBTailRequest S) d D, ∃ (K c : ℝ) (M : ℕ → (Fin r.dimension → ℕ) → ℝ),
    0 < K ∧ 0 < c ∧ (∀ J ν, 0 ≤ M J ν) ∧
    (∀ J, Summable (fun ν => M J ν * fastRadius ^ additiveFastDegree ν)) ∧
    (∀ J, (∑' ν, M J ν * fastRadius ^ additiveFastDegree ν) ≤
      K ^ (J + 1) * (J.factorial : ℝ)) ∧
    ∀ upper q R qArg w z word (J : ℕ) ν,
    T.geometry.threshold < q → 4 * q < R → word.length ≤ D →
    1 ≤ J → (J : ℝ) ≤ c * ‖w‖ →
    additiveBSlowWorkingPoint T profileRadius ordinaryRadius upper q R qArg w z →
    ‖complexProfileJet word (fun a => T.entry ⟨kind, r.index ν, d⟩ upper q R
      (additiveBSlowPoint S qArg w a) - additiveBSlowPartial T coefficient
        ⟨kind, r.index ν, d⟩ J upper q R (additiveBSlowPoint S qArg w a)) z‖ ≤
      M J ν * Real.rpow ‖w‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ))
  neighbor_comparison : ∀ kind (r : AdditiveBTailRequest S) d D, ∃ (K c : ℝ) (M : (Fin r.dimension → ℕ) → ℝ),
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
