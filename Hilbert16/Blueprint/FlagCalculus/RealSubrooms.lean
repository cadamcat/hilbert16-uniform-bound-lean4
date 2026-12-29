import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathFamily
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
/-!
# Restricting an actual real implicit equation

A finite calculation may shrink the source neighborhood while retaining
the equation, unknown ball, inverse linearization and selected real branch.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {p q : ℕ} {P : RealRegularImplicitProblem p q}

/-- A nonempty open source subroom, with the original independent unknown
ball left in place. Source: 04-calculus.tex:675–687,847–855. -/
structure RealImplicitSourceSubroom (P : RealRegularImplicitProblem p q) where
  domain : Set (Space p)
  isOpen : IsOpen domain
  point : Space p
  contains : point ∈ domain
  inside : domain ⊆ P.sourceDomain

/-- Restrict only the source of the actual numerical equation. -/
def RealRegularImplicitProblem.restrictSource (P : RealRegularImplicitProblem p q)
    (U : RealImplicitSourceSubroom P) : RealRegularImplicitProblem p q where
  sourceDomain := U.domain
  source_open := U.isOpen
  sourcePoint := U.point
  source_contains := U.contains
  root := P.root
  radius := P.radius
  radius_positive := P.radius_positive
  equation := P.equation
  ambient := P.ambient
  ambient_open := P.ambient_open
  analytic := P.analytic
  full_room := fun y hy => P.full_room y (U.inside hy)
  linearization := P.linearization
  derivative_close := fun y hy => P.derivative_close y (U.inside hy)
  residual_small := fun y hy => P.residual_small y (U.inside hy)

/-- The original real root restricts without a new root selection. Its
value and all ambient derivative maps are unchanged. -/
def RealOrdinaryBranch.restrictSource (B : RealOrdinaryBranch P)
    (U : RealImplicitSourceSubroom P) : RealOrdinaryBranch (P.restrictSource U) where
  value := B.value
  analytic := B.analytic.mono U.inside
  smooth := B.smooth.mono U.inside
  inside := fun y hy => B.inside y (U.inside hy)
  equation := fun y hy => B.equation y (U.inside hy)
  unique := fun y hy => B.unique y (U.inside hy)
  correction := fun y hy => B.correction y (U.inside hy)
  jacobian := B.jacobian
  actual_jacobian := fun y hy => B.actual_jacobian y (U.inside hy)
  inverse_bound := fun y hy => B.inverse_bound y (U.inside hy)
  first_derivative := fun y hy => B.first_derivative y (U.inside hy)

@[simp]
theorem RealOrdinaryBranch.restrictSource_value (B : RealOrdinaryBranch P)
    (U : RealImplicitSourceSubroom P) : (B.restrictSource U).value = B.value := rfl

end Hilbert16.Blueprint
