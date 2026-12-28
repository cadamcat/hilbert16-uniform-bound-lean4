import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Public descriptions of the retained objects of the dummy-charge flow

The retained transformation and drift of budget `K` (all fast multi-indices with `min (a, b) ≤ K`), their dummy-charge versions at the
inner endpoint, along the passage and at the outer endpoint, restated publicly and identified with the definitions of the dummy flow
(`IsDummyTruncatedFlow`, `dummyEndpointValue`) by unfolding. Source: `06-additive.tex:1093–1103,1147–1157`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

variable {S : AdditiveBSpec}

/-- Left fast multi-indices of left charge at most `K`. -/
def dummyLeftIndices (S : AdditiveBSpec) (K : ℕ) : Finset (Fin S.left.count → ℕ) :=
  ((Finset.univ : Finset (Fin S.left.count → Fin (K + 1))).image
    (fun m i => (m i).val)).filter (fun m => (∑ i, S.left.weight i * m i) ≤ K)

/-- Right fast multi-indices of right charge at most `K`. -/
def dummyRightIndices (S : AdditiveBSpec) (K : ℕ) : Finset (Fin S.right.count → ℕ) :=
  ((Finset.univ : Finset (Fin S.right.count → Fin (K + 1))).image
    (fun n i => (n i).val)).filter (fun n => (∑ i, S.right.weight i * n i) ≤ K)

/-- The retained transformation `t^{[K]}`. -/
def retainedTransform (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (q R : ℝ)
    (x : AdditiveBPoint S) (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) : ℂ :=
  (∑ m ∈ dummyLeftIndices S K, T.leftTail true m upper q R x H * fastMonomial E m) +
    (∑ n ∈ dummyRightIndices S K, T.rightTail true n upper q R x E * fastMonomial H n) -
    ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m * fastMonomial H n

/-- The retained drift `𝒞^{[K]}`. -/
def retainedDrift (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (q R : ℝ)
    (x : AdditiveBPoint S) (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) : ℂ :=
  ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
    T.driftCoefficient upper q R (Fin.append m n) x * fastMonomial E m * fastMonomial H n

/-- The lateral point of the passage at the endpoint `w` and state `u`. -/
def passagePointB (S : AdditiveBSpec) (q Q w : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ) : AdditiveBPoint S :=
  ((q, w, Fin.append (Fin.append
    (fun j : Fin S.slow.count =>
      if 0 < S.slow.exponent j then
        y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)
      else y.2.1 j)
    (fun _ : Fin 1 => y.1))
    y.2.2.2.2.2), u)

/-- Right fast profiles at the inner endpoint with the dummy charge: `d_j (q/Q)^{ν_j} P^{b_j}`. -/
def innerRightProfilesB (S : AdditiveBSpec) (q Q : ℂ) (d : ComplexSpace S.right.count) (P : ℂ) :
    ComplexSpace S.right.count :=
  fun j => d j * Complex.exp (((S.rightPower j : ℚ) : ℂ) * (Complex.log q - Complex.log Q)) * P ^ S.right.weight j

/-- Left fast profiles at the endpoint `w` with the dummy charge: `e_j (w/q)^{β_j} P^{a_j}`. -/
def outerLeftProfilesB (S : AdditiveBSpec) (q w : ℂ) (e : ComplexSpace S.left.count) (P : ℂ) :
    ComplexSpace S.left.count :=
  fun j => e j * Complex.exp (((S.leftPower j : ℚ) : ℂ) * (Complex.log w - Complex.log q)) * P ^ S.left.weight j

/-- Right fast profiles at the endpoint `w` without suppression: `d_j (w/Q)^{ν_j}`. -/
def outerRightProfilesB (S : AdditiveBSpec) (Q w : ℂ) (d : ComplexSpace S.right.count) : ComplexSpace S.right.count :=
  fun j => d j * Complex.exp (((S.rightPower j : ℚ) : ℂ) * (Complex.log w - Complex.log Q))

/-- The retained transformation at the inner endpoint with the dummy charge. -/
def innerTransformB (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (q₀ R : ℝ) (q Q : ℂ)
    (y : AdditiveBBoundedPoint S) (P u : ℂ) : ℂ :=
  retainedTransform T K upper q₀ R (passagePointB S q Q q y u) y.2.2.1 (innerRightProfilesB S q Q y.2.2.2.1 P)

/-- The retained transformation at the endpoint `p` with the dummy charge. -/
def outerTransformB (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (q₀ R : ℝ) (q Q p : ℂ)
    (y : AdditiveBBoundedPoint S) (P u : ℂ) : ℂ :=
  retainedTransform T K upper q₀ R (passagePointB S q Q p y u) (outerLeftProfilesB S q p y.2.2.1 P)
    (outerRightProfilesB S Q p y.2.2.2.1)

/-- The retained drift at the endpoint `w` with the dummy charge. -/
def driftB (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (q₀ R : ℝ) (q Q w : ℂ)
    (y : AdditiveBBoundedPoint S) (P u : ℂ) : ℂ :=
  retainedDrift T K upper q₀ R (passagePointB S q Q w y u) (outerLeftProfilesB S q w y.2.2.1 P)
    (outerRightProfilesB S Q w y.2.2.2.1)

/-- The dummy-charge flow in public terms. -/
theorem isDummyTruncatedFlow_iff (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (R : ℝ)
    (q Q : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ → ℝ → ℂ) :
    IsDummyTruncatedFlow T K upper R q Q y u ↔
      (ContinuousOn (fun wt : ℂ × ℝ => u wt.1 wt.2) (Metric.ball (0 : ℂ) (2 * dummyRadius T K Q) ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun w => u w τ) (Metric.ball 0 (2 * dummyRadius T K Q))) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T K Q),
        u w 0 + innerTransformB T K upper ‖q‖ (16 * R) q Q y w (u w 0) = y.2.2.2.2.1 ∧
        ∀ τ ∈ Icc (0 : ℝ) 1,
          ‖u w τ - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 2 ∧
          HasDerivWithinAt (u w)
            (additiveBPassagePathDeriv (passageMargin (additiveBRoomData S)) q y.1 Q τ *
              driftB T K upper ‖q‖ (16 * R) q Q
                (additiveBPassagePath (passageMargin (additiveBRoomData S)) q y.1 Q τ) y w (u w τ))
            (Icc 0 1) τ) :=
  Iff.rfl

/-- The endpoint value of the dummy-charge flow in public terms. -/
theorem dummyEndpointValue_eq (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (R : ℝ)
    (q Q : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ → ℝ → ℂ) (w : ℂ) :
    dummyEndpointValue T K upper R q Q y u w =
      u w 1 + outerTransformB T K upper ‖q‖ (16 * R) q Q (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y w (u w 1) :=
  rfl

end Hilbert16.AdditiveB
