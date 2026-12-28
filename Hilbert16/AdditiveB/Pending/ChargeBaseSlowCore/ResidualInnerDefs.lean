import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParam
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The fixed-right tails of the residual transformation at the inner endpoint

At the inner endpoint `w = q` the residual transformation is read at the inner clock `q / 2` (one outer modulus then serves every
inner clock of modulus below twice the anchor), with the positive slow amplitudes written through the profile ratio `z`
(`χ z^{d e} q^{-e}`, which is `χ Q^{-e}` at `z = (q/Q)^{1/d}`), the negative ones rescaled by `2^{-e}` and the clock correction by `2`,
so that the lateral profiles are those of the actual inner endpoint. The state is an independent argument (`06-additive.tex:1165–1169`).
The outer modulus is `max (2 R) (4 θ₀)` (`θ₀` the threshold of the charge rooms, above the lateral threshold `θ`, so that
`R₀ ≤ 4 ‖q‖` when `2 R < 4 θ₀`) and the inner modulus lies between `max (θ, ‖q‖/4)` and `min (‖q‖, R₀/4)`. Source: `06-additive.tex:666–726,773–787,1160–1176`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

variable {S : AdditiveBSpec}

/-- The power `d e_j` of the profile ratio carried by a positive slow amplitude. -/
def residualPositivePower (S : AdditiveBSpec) (j : Fin S.slow.count) : ℕ :=
  ((S.slow.exponent j) * (additiveBDenominator S : ℚ)).num.toNat

/-- The amplitudes at the inner point: positive `χ_j z^{d e_j} q^{-e_j}`, negative `χ_j 2^{-e_j}`, correction `2 δ`, ordinary
parameters `η`. -/
def residualInnerAmplitudes (S : AdditiveBSpec) (q z : ℂ) (y : AdditiveBBoundedPoint S) :
    ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append
    (fun j : Fin S.slow.count => y.2.1 j * (if S.slow.exponent j < 0 then
        Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
      else z ^ residualPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)))
    (fun _ : Fin 1 => 2 * y.1)) y.2.2.2.2.2

/-- The inner point `((q / 2, q, amplitudes), u)` with the state `u`. -/
def residualInnerPoint (S : AdditiveBSpec) (q z : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ) : AdditiveBPoint S :=
  ((q / 2, q, residualInnerAmplitudes S q z y), u)

/-- The outer modulus of the inner factors at the anchor `R`, for the charge-room threshold `θ₀`. -/
def residualOuterModulus (θ₀ R : ℝ) : ℝ :=
  max (2 * R) (4 * θ₀)

/-- An inner modulus fitting the inner endpoint `q` and the outer modulus `R₀`. -/
def ResidualInnerAdmissible (T : AdditiveBResidualTransformation S) (q : ℂ) (q₀ R₀ : ℝ) : Prop :=
  T.geometry.threshold < q₀ ∧ ‖q‖ / 4 < q₀ ∧ q₀ < ‖q‖ ∧ 4 * q₀ < R₀

/-- The inner modulus of the inner factors: the midpoint of the admissible window. -/
def residualInnerModulus (T : AdditiveBResidualTransformation S) (θ₀ : ℝ) (q : ℂ) (R : ℝ) : ℝ :=
  (max T.geometry.threshold (‖q‖ / 4) + min ‖q‖ (residualOuterModulus θ₀ R / 4)) / 2

/-- The fixed-right tail `n` (kind `true`: transformation, `false`: drift) at the inner point, at the moduli of the anchor `R`,
with the left amplitudes `e` of the bounded point as fast variables and the state `u`. -/
def residualInnerEntry (T : AdditiveBResidualTransformation S) (θ₀ : ℝ) (kind : Bool) (n : Fin S.right.count → ℕ)
    (upper : Bool) (R : ℝ) (q z : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ) : ℂ :=
  T.rightTail kind n upper (residualInnerModulus T θ₀ q R) (residualOuterModulus θ₀ R) (residualInnerPoint S q z y u) y.2.2.1

/-- The formal arguments at the inner point: profiles `(χ z^{d e}, χ, δ)`, the state `u`, the ordinary parameters `η`. -/
def residualInnerFormalArguments (S : AdditiveBSpec) (z : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ) :
    AdditiveBSlowArguments S :=
  Fin.append (Fin.append
    (fun j : Fin S.slow.count => y.2.1 j * (if S.slow.exponent j < 0 then 1 else z ^ residualPositivePower S j))
    (fun _ : Fin 1 => y.1))
    (Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2)

/-- The state radius of the parametric inner families: half the ordinary radius of the formal library. -/
def residualStateRadius {T : AdditiveBResidualTransformation S} (A : AdditiveBSlowCoefficientLibrary T) : ℝ :=
  A.formal.ordinaryRadius / 2

/-- The independent slow arguments of the inner point (profile amplitudes, state, ordinary parameters), decoded at the inner clock
`q / 2` and the endpoint `q` by `additiveBSlowPoint`. -/
def residualInnerSlowArguments (S : AdditiveBSpec) (q z : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ) :
    AdditiveBSlowArguments S :=
  Fin.append (fun i : Fin (S.slow.count + 1) => residualInnerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i))
    (Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2)

/-- The formal coefficient of order `k` of the fixed-right tail at the inner point: the formal tail of the formal library at the inner
formal arguments, with the left amplitudes as fast variables. -/
def residualInnerFormal {T : AdditiveBResidualTransformation S} (A : AdditiveBSlowCoefficientLibrary T) (kind : Bool)
    (n : Fin S.right.count → ℕ) (k : ℕ) (z : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ) : ℂ :=
  A.formal.formalTail kind (.right n) 0 k (residualInnerFormalArguments S z y u, y.2.2.1)

end Hilbert16.AdditiveB
