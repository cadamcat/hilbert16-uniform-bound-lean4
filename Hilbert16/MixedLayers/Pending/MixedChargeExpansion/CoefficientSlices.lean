import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.RecipeDerivative
/-! # Joint and sliced derivatives of recipe coefficients -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem fderiv_slice_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ × ℂ → ℂ} {z : E × ℂ × ℂ} (hF : DifferentiableAt ℂ F z) (e : E) :
    fderiv ℂ (fun y : E => F (y, z.2.1, z.2.2)) z.1 e = fderiv ℂ F z (e, 0, 0) := by
  have hι : HasFDerivAt (fun y : E => (y, z.2.1, z.2.2))
      (ContinuousLinearMap.inl ℂ E (ℂ × ℂ)) z.1 :=
    hasFDerivAt_prodMk_left z.1 (z.2.1, z.2.2)
  have hd : fderiv ℂ (fun y : E => F (y, z.2.1, z.2.2)) z.1 =
      (fderiv ℂ F z).comp (ContinuousLinearMap.inl ℂ E (ℂ × ℂ)) := by
    simpa only [Function.comp_def, hι.fderiv] using
      fderiv_comp (f := fun y : E => (y, z.2.1, z.2.2)) (x := z.1) (g := F)
        hF hι.differentiableAt
  rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rfl

theorem deriv_slice_snd_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ × ℂ → ℂ} {z : E × ℂ × ℂ} (hF : DifferentiableAt ℂ F z) :
    deriv (fun s : ℂ => F (z.1, s, z.2.2)) z.2.1 = fderiv ℂ F z (0, 1, 0) := by
  have hι : HasFDerivAt (fun s : ℂ => ((z.1, (s, z.2.2)) : E × ℂ × ℂ))
      ((ContinuousLinearMap.inr ℂ E (ℂ × ℂ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) z.2.1 :=
    (hasFDerivAt_prodMk_right z.1 (z.2.1, z.2.2)).comp
      (f := fun s : ℂ => ((s, z.2.2) : ℂ × ℂ)) (x := z.2.1)
      (hasFDerivAt_prodMk_left z.2.1 z.2.2)
  have hd : fderiv ℂ (fun s : ℂ => F (z.1, s, z.2.2)) z.2.1 =
      (fderiv ℂ F z).comp
        ((ContinuousLinearMap.inr ℂ E (ℂ × ℂ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) := by
    simpa only [Function.comp_def, hι.fderiv] using
      fderiv_comp (f := fun s : ℂ => ((z.1, (s, z.2.2)) : E × ℂ × ℂ)) (x := z.2.1) (g := F)
        hF hι.differentiableAt
  rw [← fderiv_apply_one_eq_deriv, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]

theorem deriv_slice_snd_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ × ℂ → ℂ} {z : E × ℂ × ℂ} (hF : DifferentiableAt ℂ F z) :
    deriv (fun s : ℂ => F (z.1, z.2.1, s)) z.2.2 = fderiv ℂ F z (0, 0, 1) := by
  have hι : HasFDerivAt (fun s : ℂ => ((z.1, (z.2.1, s)) : E × ℂ × ℂ))
      ((ContinuousLinearMap.inr ℂ E (ℂ × ℂ)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)) z.2.2 :=
    (hasFDerivAt_prodMk_right z.1 (z.2.1, z.2.2)).comp
      (f := fun s : ℂ => ((z.2.1, s) : ℂ × ℂ)) (x := z.2.2)
      (hasFDerivAt_prodMk_right z.2.1 z.2.2)
  have hd : fderiv ℂ (fun s : ℂ => F (z.1, z.2.1, s)) z.2.2 =
      (fderiv ℂ F z).comp
        ((ContinuousLinearMap.inr ℂ E (ℂ × ℂ)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)) := by
    simpa only [Function.comp_def, hι.fderiv] using
      fderiv_comp (f := fun s : ℂ => ((z.1, (z.2.1, s)) : E × ℂ × ℂ)) (x := z.2.2) (g := F)
        hF hι.differentiableAt
  rw [← fderiv_apply_one_eq_deriv, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.inr_apply]

theorem fderiv_joint_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ × ℂ → ℂ} {z : E × ℂ × ℂ} (hF : DifferentiableAt ℂ F z)
    (e : E) (a b : ℂ) :
    fderiv ℂ F z (e, a, b) = fderiv ℂ (fun y => F (y, z.2.1, z.2.2)) z.1 e +
      a * deriv (fun s => F (z.1, s, z.2.2)) z.2.1 +
        b * deriv (fun s => F (z.1, z.2.1, s)) z.2.2 := by
  rw [fderiv_slice_fst hF, deriv_slice_snd_fst hF, deriv_slice_snd_snd hF]
  have hv : (e, a, b) = (e, 0, 0) + a • (0, 1, 0) + b • (0, 0, 1) := by
    ext <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem coefficient_line_hasDeriv {S : MixedSpec} (R : MixedComplexRecipe S) (p : ℕ)
    (z v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ)
    (hF : DifferentiableAt ℂ
      (fun y : MixedCoefficientPoint S × ℂ × ℂ => R.coefficient p y.1 y.2.1 y.2.2)
      (z.2, z.1.1, z.1.2)) :
    HasDerivAt (fun t : ℂ => R.coefficient p (z.2 + t • v.2)
      (z.1.1 + t * v.1.1) (z.1.2 + t * v.1.2))
      ((MixedComplexRecipe.derivative v vL vW R).coefficient (11 * p) z.2 z.1.1 z.1.2) 0 := by
  have hx : HasDerivAt (fun t : ℂ => z.2 + t • v.2) v.2 0 := by
    apply HasDerivAt.const_add
    simpa only [one_smul] using! (hasDerivAt_id' (0 : ℂ)).smul_const v.2
  have hL : HasDerivAt (fun t : ℂ => z.1.1 + t * v.1.1) v.1.1 0 := by
    apply HasDerivAt.const_add
    simpa only [one_mul] using! (hasDerivAt_id' (0 : ℂ)).mul_const v.1.1
  have hW : HasDerivAt (fun t : ℂ => z.1.2 + t * v.1.2) v.1.2 0 := by
    apply HasDerivAt.const_add
    simpa only [one_mul] using! (hasDerivAt_id' (0 : ℂ)).mul_const v.1.2
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (hx.prodMk (hL.prodMk hW)) (by simp)
  rw [fderiv_joint_apply hF] at h
  simpa [MixedComplexRecipe.derivative, Function.comp_def] using h

end Hilbert16.MixedLayers.MixedChargeExpansion
