import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeSeries
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The split of one damped charge coefficient at the finite outer anchor

The charge coefficient `tₙ(x_out) (exp (σ̃ x_out - σ̃ x_in) T⁻¹(x_in, v))ⁿ` (`additiveAChargeCoefficient`,
at the frozen moduli `‖q‖, 2 ‖Q‖`) is split at the outer anchor `w = R`: the slow part of the slope
primitive is normalized there by the formal slope primitive truncated at the proportional order
`max 1 ⌊ε R⌋` (`06-additive.tex:813–826`), the endpoint factors at `W` form the outer part and those at `q`
the inner part. The product of the two parts is the coefficient exactly.
Source: `06-additive.tex:1065–1089`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

variable {S : AdditiveASpec}

/-- The formal arguments at the endpoint value `w` with principal logarithms: positive profiles
`a_i w^{e_i}`, the other profiles and the clock correction `a_i (w/q)^{e_i}`, the ordinary parameters. -/
def principalFormalArguments (S : AdditiveASpec) (q w : ℂ)
    (x : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :
    ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
  Fin.append
    (fun i : Fin (S.slow.count + 1) => x (Fin.castAdd S.ordinaryDimension i) *
      Complex.exp ((additiveSlowWeight S.slow i : ℂ) *
        (if 0 < additiveSlowWeight S.slow i then Complex.log w
          else Complex.log w - Complex.log q)))
    (fun i => x (Fin.natAdd (S.slow.count + 1) i))

/-- The normalization of the slow primitive at the outer anchor `R`: the formal slope primitive
truncated at order `max 1 ⌊ε R⌋` at `w = R`. -/
def slowChargeNormalization {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (ε R : ℝ) (q : ℂ)
    (x : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) : ℂ :=
  (P.formal 1 (fun _ => .slope) (fun _ => 0)).truncation 0 1 (max 1 ⌊ε * R⌋₊)
    (principalFormalArguments S q (R : ℂ) x) (Real.log R : ℂ) (Complex.log q)

/-- The slow part of the canonical slope primitive at the endpoint value `w`, minus its value at
the anchor `w = R`, plus the normalization at the anchor (moduli `‖q‖, 2 ‖Q‖`). -/
def slowChargeIncrement {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (upper : Bool)
    (ε R : ℝ) (q Q : ℂ) (y : AdditiveABoundedPoint S) (w : ℂ) : ℂ :=
  slowPrimitivePart S (canonicalPrimitive L upper ‖q‖ (2 * ‖Q‖)) y.1 q
      (passagePoint S (q, Q, y) w) -
    slowPrimitivePart S (canonicalPrimitive L upper ‖q‖ (2 * ‖Q‖)) y.1 q
      (passagePoint S (q, Q, y) (R : ℂ)) +
    slowChargeNormalization P ε R q (passageParameters S Q y.1 y.2.1 y.2.2.2)

/-- The orientation of the transfer: `1` when the output endpoint is the outer one. -/
def slowChargeSign (S : AdditiveASpec) : ℂ := if S.sign = -1 then 1 else -1

/-- The outer part of the `n`-th charge coefficient at the anchor `R`: the endpoint factor at `W`
(the fiber coefficient for the damping sign `-1`, the `n`-th power of the inverse otherwise) times the
exponential of the normalized slow increment at `W`. -/
def slowChargeOuterActual {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (upper : Bool)
    (ε : ℝ) (n : ℕ) (R : ℝ) (q Q : ℂ) (y : AdditiveABoundedPoint S) : ℂ :=
  (if S.sign = -1 then
      L.coefficient upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) (inverseAction (q, y.1, Q))) n
    else
      L.inverse upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) (inverseAction (q, y.1, Q)))
        y.2.2.1 ^ n) *
    Complex.exp ((n : ℂ) * slowChargeSign S *
      slowChargeIncrement P upper ε R q Q y (inverseAction (q, y.1, Q)))

/-- The inner part of the `n`-th charge coefficient at the anchor `R`: the endpoint factor at `q`
times the exponential of minus the normalized slow increment at `q`. -/
def slowChargeInnerActual {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (upper : Bool)
    (ε : ℝ) (n : ℕ) (R : ℝ) (q Q : ℂ) (y : AdditiveABoundedPoint S) : ℂ :=
  (if S.sign = -1 then
      L.inverse upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) q) y.2.2.1 ^ n
    else
      L.coefficient upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) q) n) *
    Complex.exp (-((n : ℂ) * slowChargeSign S * slowChargeIncrement P upper ε R q Q y q))

/-- The endpoint factor of the outer part: the fiber coefficient at `W` for the damping sign `-1`,
the `n`-th power of the inverse at `W` otherwise. -/
def slowChargeOuterEndpoint (L : AdditiveALateralLinearization S) (upper : Bool) (n : ℕ)
    (q Q : ℂ) (y : AdditiveABoundedPoint S) : ℂ :=
  if S.sign = -1 then
    L.coefficient upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) (inverseAction (q, y.1, Q))) n
  else
    L.inverse upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) (inverseAction (q, y.1, Q))) y.2.2.1 ^ n

/-- The slow factor of the outer part: the exponential of the normalized slow increment at `W`. -/
def slowChargeOuterSlow {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (upper : Bool)
    (ε : ℝ) (n : ℕ) (R : ℝ) (q Q : ℂ) (y : AdditiveABoundedPoint S) : ℂ :=
  Complex.exp ((n : ℂ) * slowChargeSign S *
    slowChargeIncrement P upper ε R q Q y (inverseAction (q, y.1, Q)))

/-- The endpoint factor of the inner part: the `n`-th power of the inverse at `q` for the damping
sign `-1`, the fiber coefficient at `q` otherwise. -/
def slowChargeInnerEndpoint (L : AdditiveALateralLinearization S) (upper : Bool) (n : ℕ)
    (q Q : ℂ) (y : AdditiveABoundedPoint S) : ℂ :=
  if S.sign = -1 then
    L.inverse upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) q) y.2.2.1 ^ n
  else
    L.coefficient upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) q) n

/-- The slow factor of the inner part: the exponential of minus the normalized slow increment at `q`. -/
def slowChargeInnerSlow {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (upper : Bool)
    (ε : ℝ) (n : ℕ) (R : ℝ) (q Q : ℂ) (y : AdditiveABoundedPoint S) : ℂ :=
  Complex.exp (-((n : ℂ) * slowChargeSign S * slowChargeIncrement P upper ε R q Q y q))

/-- The outer part is its endpoint factor times its slow factor. -/
theorem slowChargeOuterActual_eq {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (upper : Bool)
    (ε : ℝ) (n : ℕ) (R : ℝ) (q Q : ℂ) (y : AdditiveABoundedPoint S) :
    slowChargeOuterActual P upper ε n R q Q y =
      slowChargeOuterEndpoint L upper n q Q y * slowChargeOuterSlow P upper ε n R q Q y := rfl

/-- The inner part is its endpoint factor times its slow factor. -/
theorem slowChargeInnerActual_eq {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (upper : Bool)
    (ε : ℝ) (n : ℕ) (R : ℝ) (q Q : ℂ) (y : AdditiveABoundedPoint S) :
    slowChargeInnerActual P upper ε n R q Q y =
      slowChargeInnerEndpoint L upper n q Q y * slowChargeInnerSlow P upper ε n R q Q y := rfl

private theorem split_algebra_neg (c i σW σq σR N : ℂ) (n : ℕ) :
    c * (Complex.exp (σW - σq) * i) ^ n =
      c * Complex.exp ((n : ℂ) * 1 * (σW - σR + N)) *
        (i ^ n * Complex.exp (-((n : ℂ) * 1 * (σq - σR + N)))) := by
  rw [mul_pow, ← Complex.exp_nat_mul]
  have h : Complex.exp ((n : ℂ) * (σW - σq)) =
      Complex.exp ((n : ℂ) * 1 * (σW - σR + N)) *
        Complex.exp (-((n : ℂ) * 1 * (σq - σR + N))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h]; ring

private theorem split_algebra_pos (c i σW σq σR N : ℂ) (n : ℕ) :
    c * (Complex.exp (σq - σW) * i) ^ n =
      i ^ n * Complex.exp ((n : ℂ) * (-1) * (σW - σR + N)) *
        (c * Complex.exp (-((n : ℂ) * (-1) * (σq - σR + N)))) := by
  rw [mul_pow, ← Complex.exp_nat_mul]
  have h : Complex.exp ((n : ℂ) * (σq - σW)) =
      Complex.exp ((n : ℂ) * (-1) * (σW - σR + N)) *
        Complex.exp (-((n : ℂ) * (-1) * (σq - σR + N))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h]; ring

/-- The charge coefficient is the product of its outer and inner parts at every anchor. -/
theorem additiveAChargeCoefficient_eq_outer_mul_inner {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (upper : Bool)
    (ε : ℝ) (n : ℕ) (R : ℝ) (q Q : ℂ) (y : AdditiveABoundedPoint S) :
    additiveAChargeCoefficient L upper n q Q y =
      slowChargeOuterActual P upper ε n R q Q y * slowChargeInnerActual P upper ε n R q Q y := by
  unfold additiveAChargeCoefficient slowChargeOuterActual slowChargeInnerActual passageLinearInput
    slowChargeIncrement slowChargeSign passageIn passageOut
  by_cases hs : S.sign = -1
  · simp only [hs, if_true]
    exact split_algebra_neg _ _ _ _ _ _ n
  · simp only [hs, if_false]
    exact split_algebra_pos _ _ _ _ _ _ n

end Hilbert16.AdditiveA
