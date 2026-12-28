import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Arguments, domain and path of the complex residual additive passage

The two clocks `q`, `Q` of the residual additive model and its bounded arguments
(logarithmic correction `δ`, slow amplitudes `χ`, left and right fast amplitudes
`e`, `d`, input state `z` and ordinary parameters `η`) are complexified. The
passage is traversed from `q` to the outer endpoint `p`, `A(p) = Q` for the
action `A(w) = w + δ q log (w / q)`. In the action plane the path joins `q` to
`q + M log Q`, then to `Q - M log Q`, then to `Q`; the first and last pieces
carry the decay of the left and right fast profiles at their own endpoints, and
on the middle piece both margins `|Q|^{-M}` pay every fixed power and the
length. With the principal logarithm of `Q` the corners depend holomorphically
on the clocks; each piece is traversed by a smooth step, so the path is
continuously differentiable with zero speed at the corners. The endpoint path
is the inverse action of the action path.

Source: `06-additive.tex:28–107,129–163`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (inverseAction inverseActionRoom additiveAClockRoom complexAction)

/-- Complex bounded arguments of the residual passage: logarithmic correction,
slow amplitudes, left and right fast amplitudes, input state and ordinary
parameters. -/
abbrev AdditiveBBoundedPoint (S : AdditiveBSpec) :=
  ℂ × ComplexSpace S.slow.count × ComplexSpace S.left.count × ComplexSpace S.right.count × ℂ ×
    ComplexSpace S.ordinaryDimension

/-- The complex box of bounded arguments: correction and amplitudes below `r`,
input state within `σ` of the state center, parameters within `ρ` of the
parameter center. -/
def additiveBBoundedBox (S : AdditiveBSpec) (r σ ρ : ℝ) : Set (AdditiveBBoundedPoint S) :=
  {y | ‖y.1‖ < r ∧ ‖y.2.1‖ < r ∧ ‖y.2.2.1‖ < r ∧ ‖y.2.2.2.1‖ < r ∧
    ‖y.2.2.2.2.1 - (S.stateCenter : ℂ)‖ < σ ∧
    ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ < ρ}

/- The wide clock room (`3 ‖q‖ < ‖Q‖`) is shared with the damped model. -/
export Hilbert16.AdditiveA (additiveWideClockRoom additiveAClockRoom_subset_wide)

/-- The domain of the continued residual passage on one lateral side: the wide
clock room of that side and the bounded box. -/
def additiveBLateralDomain (S : AdditiveBSpec) (threshold slope angle r σ ρ : ℝ) (upper : Bool) :
    Set (ℂ × ℂ × AdditiveBBoundedPoint S) :=
  {p | (p.1, p.2.1) ∈ additiveWideClockRoom threshold slope angle upper ∧
    p.2.2 ∈ additiveBBoundedBox S r σ ρ}

/-- The domain of the continued residual passage: the union of both sides. -/
def additiveBPassageDomain (S : AdditiveBSpec) (threshold slope angle r σ ρ : ℝ) :
    Set (ℂ × ℂ × AdditiveBBoundedPoint S) :=
  additiveBLateralDomain S threshold slope angle r σ ρ true ∪
    additiveBLateralDomain S threshold slope angle r σ ρ false

/-- The smooth step `3 s² - 2 s³`: from `0` to `1` on the unit interval, with
zero slope at both ends. -/
def smoothStep (s : ℝ) : ℝ := 3 * s ^ 2 - 2 * s ^ 3

/-- The slope `6 s (1 - s)` of the smooth step. -/
def smoothStepDeriv (s : ℝ) : ℝ := 6 * s * (1 - s)

/-- The margin of the action path: two plus the moduli of all fast powers, so that
`|Q|^{-M}` pays the power and the length on the middle piece.
Source: `06-additive.tex:134–137,150–155`. -/
def passageMargin (D : AdditiveBRoomData) : ℝ :=
  2 + ∑ j, |((D.leftPower j : ℚ) : ℝ)| + ∑ j, |((D.rightPower j : ℚ) : ℝ)|

/-- The action path with horizontal margin `M log Q`: from `q` to `q + M log Q`,
to `Q - M log Q`, to `Q`, each third of the parameter interval traversed by the
smooth step. Source: `06-additive.tex:134–137`. -/
def additiveBActionPath (M : ℝ) (q Q : ℂ) (τ : ℝ) : ℂ :=
  if τ ≤ 1 / 3 then q + (smoothStep (3 * τ) : ℂ) * ((M : ℂ) * Complex.log Q)
  else if τ ≤ 2 / 3 then (q + (M : ℂ) * Complex.log Q) +
    (smoothStep (3 * τ - 1) : ℂ) * (Q - q - 2 * ((M : ℂ) * Complex.log Q))
  else (Q - (M : ℂ) * Complex.log Q) + (smoothStep (3 * τ - 2) : ℂ) * ((M : ℂ) * Complex.log Q)

/-- The parameter derivative of the action path. -/
def additiveBActionPathDeriv (M : ℝ) (q Q : ℂ) (τ : ℝ) : ℂ :=
  if τ ≤ 1 / 3 then (3 * smoothStepDeriv (3 * τ) : ℂ) * ((M : ℂ) * Complex.log Q)
  else if τ ≤ 2 / 3 then
    (3 * smoothStepDeriv (3 * τ - 1) : ℂ) * (Q - q - 2 * ((M : ℂ) * Complex.log Q))
  else (3 * smoothStepDeriv (3 * τ - 2) : ℂ) * ((M : ℂ) * Complex.log Q)

/-- The endpoint path: the inverse action along the action path. -/
def additiveBPassagePath (M : ℝ) (q δ Q : ℂ) (τ : ℝ) : ℂ :=
  inverseAction (q, δ, additiveBActionPath M q Q τ)

/-- The parameter derivative of the endpoint path: the speed of the action path
divided by `A'(w) = 1 + δ q / w`. -/
def additiveBPassagePathDeriv (M : ℝ) (q δ Q : ℂ) (τ : ℝ) : ℂ :=
  additiveBActionPathDeriv M q Q τ / (1 + δ * q / additiveBPassagePath M q δ Q τ)

/-- The principal slow profiles `χ_j (w/q)^{r_j}` (`r_j < 0`) and
`χ_j (w/Q)^{r_j}` (`r_j > 0`) at the endpoint value `w`.
Source: `06-additive.tex:50–55`. -/
def passageSlowProfiles (S : AdditiveBSpec) (q Q w : ℂ) (χ : ComplexSpace S.slow.count) :
    ComplexSpace S.slow.count :=
  fun j => χ j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
    (Complex.log w - Complex.log (if S.slow.exponent j < 0 then q else Q)))

/-- The principal left fast profiles `e_s (w/q)^{β_s} exp (-a_s (A(w) - q))`.
Source: `06-additive.tex:70–73`. -/
def passageLeftProfiles (S : AdditiveBSpec) (q δ w : ℂ) (e : ComplexSpace S.left.count) :
    ComplexSpace S.left.count :=
  fun j => e j * Complex.exp (((S.leftPower j : ℚ) : ℂ) * (Complex.log w - Complex.log q)) *
    Complex.exp (-(S.left.weight j : ℂ) * (complexAction q δ w - q))

/-- The principal right fast profiles `d_s (w/Q)^{ν_s} exp (-b_s (Q - A(w)))`.
Source: `06-additive.tex:70–73`. -/
def passageRightProfiles (S : AdditiveBSpec) (q Q δ w : ℂ) (d : ComplexSpace S.right.count) :
    ComplexSpace S.right.count :=
  fun j => d j * Complex.exp (((S.rightPower j : ℚ) : ℂ) * (Complex.log w - Complex.log Q)) *
    Complex.exp (-(S.right.weight j : ℂ) * (Q - complexAction q δ w))

/-- The field arguments of the residual passage at the endpoint value `w` and
state `z`: slow, left and right profiles, the state and the ordinary parameters. -/
def passageArguments (S : AdditiveBSpec) (q Q : ℂ) (y : AdditiveBBoundedPoint S) (w z : ℂ) :
    ComplexSpace (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (Fin.append (passageSlowProfiles S q Q w y.2.1)
    (passageLeftProfiles S q y.1 w y.2.2.1)) (passageRightProfiles S q Q y.1 w y.2.2.2.1))
      (fun _ : Fin 1 => z)) y.2.2.2.2.2

/-- The complex residual equation `dz/dw = G(X, E, H, z)`.
Source: `06-additive.tex:62–68`. -/
def passageEquation (S : AdditiveBSpec) (q Q : ℂ) (y : AdditiveBBoundedPoint S) (w z : ℂ) : ℂ :=
  S.field.value (passageArguments S q Q y w z)

/-- The complexified clocks and bounded arguments of a real kernel argument. -/
def additiveBRealPoint {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (x : Space a) : ℂ × ℂ × AdditiveBBoundedPoint S :=
  ((C.layout x).1, (C.layout x).2.1, ((C.layout x).2.2.1, complexify (C.layout x).2.2.2.1,
    complexify (C.layout x).2.2.2.2.1, complexify (C.layout x).2.2.2.2.2.1,
    (C.layout x).2.2.2.2.2.2.1, complexify (C.layout x).2.2.2.2.2.2.2))

end Hilbert16.AdditiveB
