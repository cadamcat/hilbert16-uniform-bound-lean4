import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-!
# Derivative bounds for inverse maps

If `g` is an inverse of `f` with `Dg = (Df ∘ g)⁻¹`, and `L⁻¹ Df` stays in the
closed ball of radius `1/2` about the identity, then every derivative of `g`
through a fixed order has a bound by a power of `‖L⁻¹‖ · max_j ‖D^j f‖`, with a
constant depending only on the space and the order. The constant comes from
compactness: the inversion map has bounded derivatives on the closed
`1/2`-ball about the identity.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric ContinuousLinearMap
open scoped Topology Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isInvertible_of_norm_sub_one_lt [CompleteSpace E] {M : E →L[ℝ] E}
    (h : ‖M - 1‖ < 1) : M.IsInvertible := by
  have h' : ‖1 - M‖ < 1 := by rwa [norm_sub_rev]
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub (1 - M) h'), ?_⟩
  ext x
  simp [Units.val_oneSub]

end Hilbert16.EliminationNumerics
