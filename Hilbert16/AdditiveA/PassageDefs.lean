import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Principal form of the complex damped additive equation

With principal logarithms the slow profiles of complex clocks at a complex
endpoint value `w` are `χ (w / q)^e` for negative exponents and `χ (w / Q)^e`
for positive ones; the clock correction is `δ q / w`. On the part of a lateral
polygon reached from the positive ray without crossing the negative ray the
lateral logarithm is the principal one, so the lateral equation is this
principal equation, independently of the frozen moduli. The inverse action
solves `W + δ q log (W / q) = A` near `A`.

Source: `06-additive.tex:28–61,129–170`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/-- The principal slow profiles at the endpoint value `w`. -/
def principalSlowProfiles (S : AdditiveASpec) (q Q w : ℂ) (χ : ComplexSpace S.slow.count) :
    ComplexSpace S.slow.count :=
  fun j => χ j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
    (Complex.log w - Complex.log (if S.slow.exponent j < 0 then q else Q)))

/-- The field arguments at the endpoint value `w` and state `v`. -/
def principalArguments (S : AdditiveASpec) (q Q w : ℂ) (χ : ComplexSpace S.slow.count)
    (η : ComplexSpace S.ordinaryDimension) (v : ℂ) :
    ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (principalSlowProfiles S q Q w χ) (fun _ : Fin 1 => v)) η

/-- The principal complex additive equation `dv/dw`. -/
def principalEquation (S : AdditiveASpec) (q Q δ : ℂ) (χ : ComplexSpace S.slow.count)
    (η : ComplexSpace S.ordinaryDimension) (w v : ℂ) : ℂ :=
  (S.sign : ℂ) * (1 + δ * q / w) * v + S.field.value (principalArguments S q Q w χ η v) / w

/-- The complex action `w + δ q log (w / q)`. -/
def complexAction (q δ w : ℂ) : ℂ := w + δ * q * Complex.log (w / q)

/-- The room `(q, δ, A)` of the inverse action: a small correction, an action
value of modulus above half the inner clock, and `A q̄` off the sector of
half-angle `π / 3` about the negative ray. -/
def inverseActionRoom : Set (ℂ × ℂ × ℂ) :=
  {p | ‖p.2.1‖ < 1 / 64 ∧ ‖p.1‖ / 2 < ‖p.2.2‖ ∧
    -(‖p.2.2‖ * ‖p.1‖ / 2) < (p.2.2 * starRingEnd ℂ p.1).re}

/-- Frozen moduli fit a complex clock pair: the inner one within a factor
`5/4` of the inner modulus and beyond the lateral threshold, the outer one
between `5/3` and `5/2` times the outer modulus. -/
def GoodModuli (L : AdditiveALateralLinearization S) (q Q : ℂ) (q' R : ℝ) : Prop :=
  max 1 L.geometry.threshold < q' ∧ 4 * ‖q‖ < 5 * q' ∧ 4 * q' < 5 * ‖q‖ ∧
    5 * ‖Q‖ < 3 * R ∧ 2 * R < 5 * ‖Q‖

end Hilbert16.AdditiveA
