import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RegularCoordinateJacobian
/-! # The uniform inverse Jacobian of an affine and regular substitution -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Function Hilbert16.Blueprint ContinuousLinearMap
open scoped Topology

/-- A differentiable local left inverse of a map between real spaces
of the same finite dimension is its inverse derivative. -/
theorem inverse_jacobian_of_left_inverse {n : ℕ} (f g : Space n → Space n) (x : Space n)
    (fDiff : DifferentiableAt ℝ f x) (gDiff : DifferentiableAt ℝ g (f x))
    (inverse : g ∘ f =ᶠ[𝓝 x] id) :
    (fderiv ℝ f x).IsInvertible ∧ (fderiv ℝ f x).inverse = fderiv ℝ g (f x) := by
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
  exact ⟨IsInvertible.of_inverse right left,inverse_eq right left⟩

/-- An affine map supplies all independent coordinates of the
inverse except the replaced one. That coordinate is the defining
scalar evaluated on an affine embedding with the free tuple held
fixed. The inverse Jacobian loss is uniform when the scalar
derivative is uniformly bounded. -/
theorem regular_affine_inverse_jacobian {n m : ℕ} (f : Space n → Space n)
    (F : Space m → ℝ) (i : Fin n) (x : Space n)
    (A : Space n →L[ℝ] Space n) (B : Space n →L[ℝ] Space m)
    (a : Space n) (b : Space m) (K : ℝ)
    (fDiff : DifferentiableAt ℝ f x)
    (FDiff : DifferentiableAt ℝ F (b + B (f x)))
    (bound : ‖fderiv ℝ F (b + B (f x))‖ ≤ K)
    (inverse : (fun y : Space n => fun j => if j=i then F (b+B (f y)) else (a+A (f y)) j)
      =ᶠ[𝓝 x] id) :
    (fderiv ℝ f x).IsInvertible ∧
      ‖(fderiv ℝ f x).inverse‖ ≤ max ‖A‖ (K * ‖B‖) := by
  let g (y : Space n) (j : Fin n) := if j=i then F (b+B y) else (a+A y) j
  have linA : HasFDerivAt (fun y => a + A y) A (f x) := A.hasFDerivAt.const_add _
  have linB : HasFDerivAt (fun y => b + B y) B (f x) := B.hasFDerivAt.const_add _
  have scalar : HasFDerivAt (fun y => F (b+B y)) (fderiv ℝ F (b+B (f x)) ∘L B) (f x) :=
    FDiff.hasFDerivAt.comp (f x) linB
  have gDiff : DifferentiableAt ℝ g (f x) := by
    apply differentiableAt_pi.mpr
    intro j
    by_cases eq : j=i
    · simpa only [g,eq,if_true] using scalar.differentiableAt
    · simp only [g,eq,if_false]
      exact (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).differentiableAt.comp _ linA.differentiableAt
  obtain ⟨inv,read⟩ := inverse_jacobian_of_left_inverse f g x fDiff gDiff inverse
  refine ⟨inv,?_⟩
  rw [read]
  apply opNorm_le_bound _ ((norm_nonneg A).trans (le_max_left _ _))
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let P : Space n →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have eq : P (fderiv ℝ g (f x) v) = fderiv ℝ (P ∘ g) (f x) v := by
    rw [fderiv_comp _ P.differentiableAt gDiff,ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
  change ‖P (fderiv ℝ g (f x) v)‖ ≤ _
  rw [eq]
  by_cases same : j=i
  · have eqFn : P ∘ g = fun y => F (b+B y) := funext fun y => by simp [P,g,same]
    rw [eqFn,scalar.fderiv]
    calc
      _ ≤ ‖fderiv ℝ F (b+B (f x))‖ * ‖B v‖ := (fderiv ℝ F _).le_opNorm _
      _ ≤ K * (‖B‖ * ‖v‖) := by
        exact mul_le_mul bound (B.le_opNorm _) (norm_nonneg _) ((norm_nonneg _).trans bound)
      _ ≤ max ‖A‖ (K * ‖B‖) * ‖v‖ := by rw [← mul_assoc]; gcongr; exact le_max_right _ _
  · have eqFn : P ∘ g = fun y => P (a+A y) := funext fun y => by simp [P,g,same]
    have lin : HasFDerivAt (fun y => P (a+A y)) (P ∘L A) (f x) :=
      P.hasFDerivAt.comp (f x) linA
    rw [eqFn,lin.fderiv]
    exact (norm_le_pi_norm (A v) j).trans ((A.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

#print axioms inverse_jacobian_of_left_inverse
#print axioms regular_affine_inverse_jacobian

end Hilbert16.CleanRoom
