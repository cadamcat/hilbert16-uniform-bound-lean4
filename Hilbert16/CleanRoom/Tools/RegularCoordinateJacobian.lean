import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.LayoutRecordDerivative
/-! # The real inverse Jacobian of a regular derivative coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Function Hilbert16.Blueprint ContinuousLinearMap
open scoped Topology

/-- The inverse of a regular coordinate substitution is read by
keeping the other ordinary coordinates and evaluating its defining
scalar in the replaced coordinate. Its inverse derivative is
bounded by the derivative norm of that scalar and one. -/
theorem regular_coordinate_jacobian {n : ℕ} (f : Space n → Space n)
    (G : Space n → ℝ) (i : Fin n) (x : Space n)
    (fDiff : DifferentiableAt ℝ f x) (GDiff : DifferentiableAt ℝ G (f x))
    (other : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → f y j = y j)
    (equation : ∀ᶠ y in 𝓝 x, G (f y) = y i) :
    (fderiv ℝ f x).IsInvertible ∧
      ‖(fderiv ℝ f x).inverse‖ ≤ max 1 ‖fderiv ℝ G (f x)‖ := by
  let g (y : Space n) (j : Fin n) := if j=i then G y else y j
  have gDiff : DifferentiableAt ℝ g (f x) := by
    apply differentiableAt_pi.mpr
    intro j
    by_cases eq : j=i
    · simpa only [g,eq,if_true] using GDiff
    · simp only [g,eq,if_false]
      exact (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).differentiableAt
  have inverse : g ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [other,equation] with y hy hG
    funext j
    by_cases eq : j=i
    · subst j
      change (if i=i then G (f y) else f y i) = y i
      rw [if_pos rfl]
      exact hG
    · change (if j=i then G (f y) else f y j) = y j
      rw [if_neg eq]
      exact hy j eq
  let A := fderiv ℝ f x
  let B := fderiv ℝ g (f x)
  have left : B ∘L A = .id ℝ (Space n) :=
    ((gDiff.hasFDerivAt.comp x fDiff.hasFDerivAt).congr_of_eventuallyEq inverse.symm).unique
      (hasFDerivAt_id x)
  have injective : Function.Injective A := by
    intro a b eq
    have read := congrArg B eq
    change (B ∘L A) a = (B ∘L A) b at read
    rw [left] at read
    exact read
  have surjective : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (show Module.finrank ℝ (Space n) = Module.finrank ℝ (Space n) from rfl)
      (f := A.toLinearMap)).mp injective
  have right : A ∘L B = .id ℝ (Space n) := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨z,rfl⟩ := surjective y
    change A ((B ∘L A) z) = A z
    rw [left]
    rfl
  refine ⟨ContinuousLinearMap.IsInvertible.of_inverse right left,?_⟩
  have readInverse : A.inverse = B := ContinuousLinearMap.inverse_eq right left
  change ‖A.inverse‖ ≤ _
  rw [readInverse]
  apply ContinuousLinearMap.opNorm_le_bound B (zero_le_one.trans (le_max_left _ _))
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let P : Space n →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have reading : P (B v) = fderiv ℝ (P ∘ g) (f x) v := by
    rw [fderiv_comp _ P.differentiableAt gDiff,ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
  by_cases eq : j=i
  · have eqFn : P ∘ g = G := funext fun y => by simp [P,g,eq]
    change ‖P (B v)‖ ≤ _
    rw [reading,eqFn]
    exact ((fderiv ℝ G (f x)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · have eqFn : P ∘ g = P := funext fun y => by simp [P,g,eq]
    change ‖P (B v)‖ ≤ _
    rw [reading,eqFn,ContinuousLinearMap.fderiv]
    change ‖v j‖ ≤ _
    refine (norm_le_pi_norm _ j).trans ?_
    calc ‖v‖ = 1 * ‖v‖ := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

#print axioms regular_coordinate_jacobian

end Hilbert16.CleanRoom
