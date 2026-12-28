import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.TestedSheets
/-! # First derivatives of implicit sheets

The first derivative of a sheet which solves an equation is the solution of one linear system: the partial
derivative of the equation in the unknown, applied to it, cancels the partial derivative in the input. When the
partial derivative in the unknown is within one half of a fixed invertible map, the derivative of the sheet is at
most twice the inverse of that map times the partial derivative in the input. A function which is constant along a
line through a point has derivative zero in the direction of the line.
Source: `04-calculus.tex:893–905,944–955`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology

section Implicit

variable {Y X Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The derivative of an implicit solution is bounded by the partial derivative of the equation in the input, when the
partial derivative in the unknown is within one half of an invertible map. Source: `04-calculus.tex:893–905,944–955`. -/
theorem implicit_fderiv_le {E : Y × X → Z} {φ : Y → X} {y : Y} {E' : Y × X →L[ℝ] Z} {φ' : Y →L[ℝ] X}
    (hE : HasFDerivAt E E' (y, φ y)) (hφ : HasFDerivAt φ φ' y) (zero : ∀ᶠ w in 𝓝 y, E (w, φ w) = 0)
    (L : X ≃L[ℝ] Z)
    (close : ‖ContinuousLinearMap.id ℝ X - (L.symm : Z →L[ℝ] X).comp (fderiv ℝ (fun x => E (y, x)) (φ y))‖ ≤ 1 / 2)
    (v : Y) : ‖φ' v‖ ≤ 2 * ‖(L.symm : Z →L[ℝ] X)‖ * ‖E' (v, 0)‖ := by
  -- the partial derivative in the unknown
  have inUnknown : fderiv ℝ (fun x => E (y, x)) (φ y) = E'.comp (ContinuousLinearMap.inr ℝ Y X) :=
    (hE.comp (φ y) (hasFDerivAt_prodMk_right y (φ y))).fderiv
  -- the derivative of the composite vanishes
  have composite : HasFDerivAt (fun w => E (w, φ w)) (E'.comp ((ContinuousLinearMap.id ℝ Y).prod φ')) y :=
    hE.comp y ((hasFDerivAt_id y).prodMk hφ)
  have vanish : E'.comp ((ContinuousLinearMap.id ℝ Y).prod φ') = 0 :=
    composite.unique ((hasFDerivAt_const (0 : Z) y).congr_of_eventuallyEq zero)
  have linear : E' (v, 0) + E' (0, φ' v) = 0 := by
    have h := congrArg (fun T : Y →L[ℝ] Z => T v) vanish
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.zero_apply] at h
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact h
  let A : X →L[ℝ] X := (L.symm : Z →L[ℝ] X).comp (E'.comp (ContinuousLinearMap.inr ℝ Y X))
  have Av : A (φ' v) = -(L.symm : Z →L[ℝ] X) (E' (v, 0)) := by
    change (L.symm : Z →L[ℝ] X) (E' (0, φ' v)) = _
    rw [eq_neg_of_add_eq_zero_right linear, map_neg]
  have split : φ' v = (ContinuousLinearMap.id ℝ X - A) (φ' v) + A (φ' v) := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, sub_add_cancel]
  have first : ‖(ContinuousLinearMap.id ℝ X - A) (φ' v)‖ ≤ 1 / 2 * ‖φ' v‖ := by
    refine ((ContinuousLinearMap.id ℝ X - A).le_opNorm _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have : A = (L.symm : Z →L[ℝ] X).comp (fderiv ℝ (fun x => E (y, x)) (φ y)) := by rw [inUnknown]
    rw [this]
    exact close
  have second : ‖A (φ' v)‖ ≤ ‖(L.symm : Z →L[ℝ] X)‖ * ‖E' (v, 0)‖ := by
    rw [Av, norm_neg]
    exact (L.symm : Z →L[ℝ] X).le_opNorm _
  have total : ‖φ' v‖ ≤ 1 / 2 * ‖φ' v‖ + ‖(L.symm : Z →L[ℝ] X)‖ * ‖E' (v, 0)‖ := by
    calc ‖φ' v‖ = ‖(ContinuousLinearMap.id ℝ X - A) (φ' v) + A (φ' v)‖ := by rw [← split]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add first second)
  linarith

end Implicit

section Line

variable {Y X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A function which is constant along a line through a point has derivative zero in the direction of the line. -/
theorem fderiv_apply_eq_zero_of_line {f : Y → X} {y v : Y} (hf : DifferentiableAt ℝ f y)
    (const : ∀ᶠ t in 𝓝 (0 : ℝ), f (y + t • v) = f y) : fderiv ℝ f y v = 0 := by
  have path : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have along : HasDerivAt (fun t : ℝ => f (y + t • v)) (fderiv ℝ f y v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 path (by simp)
  exact along.unique ((hasDerivAt_const (0 : ℝ) (f y)).congr_of_eventuallyEq const)

end Line

#print axioms implicit_fderiv_le
#print axioms fderiv_apply_eq_zero_of_line

end Hilbert16.CleanRoom
