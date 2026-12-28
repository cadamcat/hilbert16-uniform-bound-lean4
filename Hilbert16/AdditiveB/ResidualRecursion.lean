import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The triangular recursion of the residual coefficients

The composed field `G(X,E,H,u+t)` has no term linear in a coefficient of the
current total fast degree, because `G(X,0,0,·) = 0`; the drift product
`∂ᵤt · 𝒞` only uses coefficients of smaller total degree, because the
drift has no constant term and the transformation has none either. Hence
all coefficients are defined by a finite recursion in total fast degree:
an imbalanced coefficient is the zero-data solution, at its decaying vertex,
of its diagonal equation with the forcing of the lower degrees, and a
balanced coefficient of positive charge is the balanced part of the
composed field. Source: `06-additive.tex:247–281`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Classical
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- `t` is an analytic solution of the diagonal equation
`t' + (Δ(1+Z) + κ/w) t = f` of the index `μ` with zero data at the decaying
vertex (the left one when `Δ > 0`). Source: `06-additive.tex:262–265,335–347`. -/
def ResidualSolves (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ)
    (μ : AdditiveFastIndex S) (f t : AdditiveBPoint S → ℂ) : Prop :=
  AnalyticOnNhd ℂ t
      (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R) ∧
    (∀ x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R,
      HasDerivAt (fun w => t ((x.1.1, w, x.1.2.2), x.2))
        (f x - ((additiveImbalance S μ : ℂ) *
            (1 + lateralSlowProfiles G S.slow upper q R x.1 (Fin.last S.slow.count)) +
            (additiveFastPower S μ : ℂ) / x.1.2.1) * t x) x.1.2.1) ∧
    ∀ z a u, z ∈ G.innerRoom upper q R →
      a ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R →
      ‖u - (S.stateCenter : ℂ)‖ < stateRadius →
      t ((z, (if 0 < additiveImbalance S μ then -(G.factor * R) else G.factor * R : ℝ), a), u) = 0

/-- The chosen zero-data solution, or `0` when the forcing admits none. -/
def residualSolve (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ)
    (μ : AdditiveFastIndex S) (f : AdditiveBPoint S → ℂ) : AdditiveBPoint S → ℂ :=
  if h : ∃ t, ResidualSolves S G profileRadius parameterRadius stateRadius upper q R μ f t then
    Classical.choose h else 0

/-- The right side of the imbalanced equation: composed field minus drift
product. Source: `06-additive.tex:262–265`. -/
def residualForcing (G : AdditiveLateralGeometry) (S : AdditiveBSpec) (upper : Bool) (q R : ℝ)
    (t c : AdditiveResidualCoefficients S) (μ : AdditiveFastIndex S) (x : AdditiveBPoint S) : ℂ :=
  additiveBCompositionCoefficient G S upper q R t μ x - additiveBDriftProduct S t c μ x

/-- Transformation and drift coefficients together. -/
abbrev ResidualPair (S : AdditiveBSpec) :=
  AdditiveResidualCoefficients S × AdditiveResidualCoefficients S

/-- Define all coefficients of total fast degree `N` from the given lower
ones; keep the others. -/
def residualStep (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ)
    (N : ℕ) (p : ResidualPair S) : ResidualPair S :=
  (fun μ => if additiveFastDegree μ = N then
      (if additiveImbalance S μ = 0 then 0 else
        residualSolve S G profileRadius parameterRadius stateRadius upper q R μ
          (residualForcing G S upper q R p.1 p.2 μ))
    else p.1 μ,
   fun μ => if additiveFastDegree μ = N then
      (if additiveLeftCharge S μ ≠ 0 ∧ additiveImbalance S μ = 0 then
        additiveBCompositionCoefficient G S upper q R p.1 μ else 0)
    else p.2 μ)

/-- After `N` steps all coefficients of total degree below `N` are defined;
the others are still zero. -/
def residualStage (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ) :
    ℕ → ResidualPair S
  | 0 => (0, 0)
  | N + 1 => residualStep S G profileRadius parameterRadius stateRadius upper q R N
      (residualStage S G profileRadius parameterRadius stateRadius upper q R N)

/-- The actual transformation coefficients. -/
def residualTransform (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ) :
    AdditiveResidualCoefficients S :=
  fun μ => (residualStage S G profileRadius parameterRadius stateRadius upper q R
    (additiveFastDegree μ + 1)).1 μ

/-- The actual balanced drift coefficients. -/
def residualDrift (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ) :
    AdditiveResidualCoefficients S :=
  fun μ => (residualStage S G profileRadius parameterRadius stateRadius upper q R
    (additiveFastDegree μ + 1)).2 μ

/-- The fraction of the model's boxes used for the residual rooms: the
smaller of the state and fast fractions of the estimates and a fixed
fraction of the profile growth bound. -/
def residualRoomFraction (cs cf : AdditiveBRoomData → ℝ) (D : AdditiveBRoomData) : ℝ :=
  min (min (cs D) (cf D)) (1 / (64 * Hilbert16.AdditiveA.lateralProfileGrowth D.slow))

end Hilbert16.AdditiveB
