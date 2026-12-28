import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitFieldBounds
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathEquation
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathFamily
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealTimeUnknownPoint
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealVectorIndependentJet
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.SlowRealBranchJets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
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

/-- The original nonempty source room supplies a subroom without any
additional existence premise. -/
def RealImplicitSourceSubroom.whole (P : RealRegularImplicitProblem p q) :
    RealImplicitSourceSubroom P where
  domain := P.sourceDomain
  isOpen := P.source_open
  point := P.sourcePoint
  contains := P.source_contains
  inside := Subset.rfl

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

/-- A finite ambient bound remains valid on every further source subroom.
The independent unknown ball is the original full ball. -/
theorem RealImplicitFieldBounds.restrictSource {d : ℕ} {M : ℝ}
    (H : RealImplicitFieldBounds P d M) (U : RealImplicitSourceSubroom P) :
    RealImplicitFieldBounds (P.restrictSource U) d M where
  derivative := fun a ha hd y hy => H.derivative a ha hd y (U.inside hy)

/-- A path lying in a subroom is the same actual path for the original
equation. The full-ball mixed derivatives and smallness modulus are kept. -/
def RealImplicitPathFamily.widenSource (U : RealImplicitSourceSubroom P)
    {d : ℕ} {M : ℝ} {ι : Type}
    (T : RealImplicitPathFamily (P.restrictSource U) d M ι) :
    RealImplicitPathFamily P d M ι where
  start := T.start
  path := T.path
  path_smooth := T.path_smooth
  path_room := fun i u hu => U.inside (T.path_room i u hu)
  small := T.small
  small_le_one := T.small_le_one
  derivative_bound := T.derivative_bound
  time_small := T.time_small
  residual_return := T.residual_return

/-- Actual solution jets on a restricted path are also the jets of the
original branch on that path. -/
def SlowRealBranchJets.widenSource {B : RealOrdinaryBranch P}
    (U : RealImplicitSourceSubroom P) {d : ℕ} {M : ℝ} {ι : Type}
    {T : RealImplicitPathFamily (P.restrictSource U) d M ι}
    (J : SlowRealBranchJets (B.restrictSource U) T) :
    SlowRealBranchJets B (T.widenSource U) where
  small := J.small
  positive_jet := J.positive_jet
  return_to_root := J.return_to_root

#print axioms RealImplicitSourceSubroom.whole
#print axioms RealRegularImplicitProblem.restrictSource
#print axioms RealOrdinaryBranch.restrictSource
#print axioms RealOrdinaryBranch.restrictSource_value
#print axioms RealImplicitFieldBounds.restrictSource
#print axioms RealImplicitPathFamily.widenSource
#print axioms SlowRealBranchJets.widenSource

end Hilbert16.Blueprint
