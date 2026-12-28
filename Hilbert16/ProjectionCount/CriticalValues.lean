import Mathlib.MeasureTheory.Function.Jacobian
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Critical values in finite-dimensional spaces

For a smooth map between spaces of the same finite dimension, the image of the
set where its derivative is singular has measure zero.
-/

namespace Hilbert16.ProjectionCount

open MeasureTheory
open Hilbert16.Blueprint

/-- The critical values of a differentiable map between equal-dimensional real
coordinate spaces form a null set. -/
theorem critical_values_null {n : ℕ} (f : Space n → Space n) (s : Set (Space n))
    (hdiff : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hsing : ∀ x ∈ s, ¬ Function.Surjective (fderiv ℝ f x)) : volume (f '' s) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun x => fderiv ℝ f x)
  · intro x hx
    exact (hdiff x hx).hasFDerivAt.hasFDerivWithinAt
  · intro x hx
    change LinearMap.det (fderiv ℝ f x).toLinearMap = 0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot]
    exact fun hinj => hsing x hx (LinearMap.injective_iff_surjective.mp hinj)

end Hilbert16.ProjectionCount
