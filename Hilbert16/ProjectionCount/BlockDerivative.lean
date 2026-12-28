import Mathlib.Topology.Algebra.Module.FiniteDimension
import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.ZeroLevelChart
/-!
# Derivatives of augmented equation maps

Adjoining the parameter coordinates to an equation map gives an invertible
derivative precisely when its derivative in the unknown coordinates is invertible.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint

/-- Concatenating two coordinate blocks is a continuous linear equivalence. -/
def appendCoordinates (r n : ℕ) : (Space r × Space n) ≃L[ℝ] Space (r + n) :=
  ({ toFun := fun z => Fin.append z.1 z.2
     invFun := fun z => (parameterCoordinates z, fun i => z (Fin.natAdd r i))
     left_inv := by
       intro z
       ext i <;> simp [parameterCoordinates]
     right_inv := by
       intro z
       exact Fin.append_castAdd_natAdd
     map_add' := by
       intro z w
       ext i
       refine Fin.addCases ?_ ?_ i
       · intro j
         simp
       · intro j
         simp
     map_smul' := by
       intro c z
       ext i
       refine Fin.addCases ?_ ?_ i
       · intro j
         simp
       · intro j
         simp } : (Space r × Space n) ≃ₗ[ℝ] Space (r + n)).toContinuousLinearEquiv

/-- A triangular linear map is bijective exactly when its second diagonal
block is bijective. -/
theorem bijective_triangular_iff
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E × F →L[ℝ] G) :
    Function.Bijective (fun z : E × F => (z.1, A z)) ↔
      Function.Bijective (fun x : F => A (0, x)) := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      have hh : ((0 : E), A (0, x)) = (0, A (0, y)) := Prod.ext rfl hxy
      exact congrArg Prod.snd (h.1 (show
        (fun z : E × F => (z.1, A z)) (0, x) =
          (fun z : E × F => (z.1, A z)) (0, y) from hh))
    · intro g
      obtain ⟨⟨q, x⟩, hqx⟩ := h.2 (0, g)
      have hq : q = 0 := congrArg Prod.fst hqx
      subst q
      exact ⟨x, congrArg Prod.snd hqx⟩
  · intro h
    have hsplit (q : E) (x : F) : A (q, x) = A (q, 0) + A (0, x) := by
      rw [← map_add]
      simp
    constructor
    · rintro ⟨q, x⟩ ⟨q', y⟩ hxy
      have hq : q = q' := congrArg Prod.fst hxy
      subst q'
      have hA : A (q, x) = A (q, y) := congrArg Prod.snd hxy
      rw [hsplit q x, hsplit q y] at hA
      exact Prod.ext rfl (h.1 (add_left_cancel hA))
    · rintro ⟨q, g⟩
      obtain ⟨x, hx⟩ := h.2 (g - A (q, 0))
      change A (0, x) = g - A (q, 0) at hx
      refine ⟨(q, x), Prod.ext rfl ?_⟩
      change A (q, x) = g
      rw [hsplit q x, hx]
      abel

/-- The augmented derivative in product coordinates is invertible exactly when
the derivative in the unknown block is invertible. -/
theorem product_augmented_derivative_bijective_iff
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E × F → G) (q : E) (x : F) (hf : DifferentiableAt ℝ f (q, x)) :
    Function.Bijective (fderiv ℝ (fun z => (z.1, f z)) (q, x)) ↔
      Function.Bijective (fderiv ℝ (fun y => f (q, y)) x) := by
  have haug := (hasFDerivAt_fst (𝕜 := ℝ) (p := (q, x))).prodMk hf.hasFDerivAt
  have hblock : HasFDerivAt (fun y => f (q, y))
      ((fderiv ℝ f (q, x)).comp (ContinuousLinearMap.inr ℝ E F)) x :=
    hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right q x)
  rw [haug.fderiv, hblock.fderiv]
  exact bijective_triangular_iff (fderiv ℝ f (q, x))

/-- The derivative criterion for the augmented equation map in concatenated
coordinates reduces to regularity of its square unknown block. -/
theorem augmented_derivative_bijective_iff {r n : ℕ}
    (F : Space (r + n) → Space n) (q : Space r) (x : Space n)
    (hF : DifferentiableAt ℝ F (Fin.append q x)) :
    Function.Bijective (fderiv ℝ (augmentedEquationMap F) (Fin.append q x)) ↔
      Function.Bijective (fderiv ℝ (fun y => F (Fin.append q y)) x) := by
  let e := appendCoordinates r n
  have hFe : DifferentiableAt ℝ (F ∘ e) (q, x) := hF.comp (q, x) e.differentiableAt
  have hprefix : DifferentiableAt ℝ (parameterCoordinates (r := r) (n := n))
      (Fin.append q x) := by
    fun_prop [parameterCoordinates]
  have haug : DifferentiableAt ℝ (augmentedEquationMap F) (Fin.append q x) :=
    hprefix.prodMk hF
  have hcomp : (augmentedEquationMap F) ∘ e = fun z => (z.1, (F ∘ e) z) := by
    funext z
    apply Prod.ext
    · change parameterCoordinates (Fin.append z.1 z.2) = z.1
      ext i
      simp [parameterCoordinates]
    · rfl
  have hD : fderiv ℝ (fun z => (z.1, (F ∘ e) z)) (q, x) =
      (fderiv ℝ (augmentedEquationMap F) (Fin.append q x)).comp
        e.toContinuousLinearMap := by
    rw [← hcomp]
    exact (haug.hasFDerivAt.comp (q, x) e.hasFDerivAt).fderiv
  have hprod := product_augmented_derivative_bijective_iff (F ∘ e) q x hFe
  rw [hD] at hprod
  have hbij : Function.Bijective
      ((fderiv ℝ (augmentedEquationMap F) (Fin.append q x)).comp
        e.toContinuousLinearMap) ↔
      Function.Bijective (fderiv ℝ (augmentedEquationMap F) (Fin.append q x)) := by
    change Function.Bijective
      ((fderiv ℝ (augmentedEquationMap F) (Fin.append q x)) ∘ e) ↔ _
    exact Function.Bijective.of_comp_iff _ e.bijective
  rw [hbij] at hprod
  exact hprod

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.bijective_triangular_iff
#print axioms Hilbert16.ProjectionCount.product_augmented_derivative_bijective_iff
#print axioms Hilbert16.ProjectionCount.augmented_derivative_bijective_iff
