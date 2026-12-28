import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveBResidualTransformation.drift_positive_balanced_charge`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

/-- A surviving drift coefficient carries an equal, strictly positive
integer charge on both sides. This is the charge of its primitive word.
Source: `06-additive.tex:266–272,735–741`. -/
theorem AdditiveBResidualTransformation.drift_positive_balanced_charge {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) (q R : ℝ)
    (μ : AdditiveFastIndex S) (x : AdditiveBPoint S)
    (h : T.driftCoefficient upper q R μ x ≠ 0) :
    0 < additiveLeftCharge S μ ∧ additiveLeftCharge S μ = additiveRightCharge S μ := by
  have hleft : additiveLeftCharge S μ ≠ 0 := by
    intro hz
    exact h (T.drift_support upper q R μ x (Or.inl hz))
  have hbalance : additiveImbalance S μ = 0 := by
    by_contra hn
    exact h (T.drift_support upper q R μ x (Or.inr hn))
  have hi : (additiveRightCharge S μ : ℤ) = (additiveLeftCharge S μ : ℤ) :=
    sub_eq_zero.mp hbalance
  refine ⟨Nat.pos_of_ne_zero hleft, ?_⟩
  exact_mod_cast hi.symm
