import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Logic.Equiv.Fin.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ChargeDerivative
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Numbering
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.RecipeShape
/-! # Reassembling the differentiated charge series -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem tsum_eleven_blocks (f : ℕ → ℂ) (hf : Summable f) :
    (∑' p : ℕ, ∑ k : Fin 11, f (11 * p + k)) = ∑' n : ℕ, f n := by
  have hprod : Summable (fun pk : ℕ × Fin 11 => f (11 * pk.1 + pk.2)) := by
    simpa only [Function.comp_def, Nat.divModEquiv_symm_apply, Nat.mul_comm] using
      (Nat.divModEquiv 11).symm.summable_iff.mpr hf
  calc (∑' p : ℕ, ∑ k : Fin 11, f (11 * p + k)) =
      ∑' p : ℕ, ∑' k : Fin 11, f (11 * p + k) := by simp only [tsum_fintype]
    _ = ∑' pk : ℕ × Fin 11, f (11 * pk.1 + pk.2) := hprod.tsum_prod.symm
    _ = _ := by
      simpa only [Function.comp_def, Nat.divModEquiv_symm_apply, Nat.mul_comm] using
        (Nat.divModEquiv 11).symm.tsum_eq f

theorem derivative_charge_blocks {S : MixedSpec} (R : MixedComplexRecipe S) (c₀ ν : ℝ)
    (z : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hsum : Summable (fun p => chargeTerm R c₀ ν z p)) :
    (∑' p : ℕ, ∑ k : Fin 11, chargeTerm R c₀ ν z (11 * p + k)) = mixedChargeFunction R c₀ ν z :=
  tsum_eleven_blocks _ hsum

/-- A normally convergent derivative series differentiates the actual charge function.
The coefficient differentiability and convergence hypotheses are local to the chosen open set. -/
theorem chargeFunction_fderiv_of_bound {S : MixedSpec} (R : MixedComplexRecipe S) {c₀ : ℝ}
    (hT : recipeTranslation c₀ R) (hS : recipeSimple R) (ν : ℝ)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ)
    (hvL : v.1.1 = (vL : ℂ)) (hvW : v.1.2 = (vW : ℂ))
    (U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)) (hU : IsOpen U) (hpre : IsPreconnected U)
    (hF : ∀ p z, z ∈ U → DifferentiableAt ℂ
      (fun y : MixedCoefficientPoint S × ℂ × ℂ => R.coefficient p y.1 y.2.1 y.2.2)
      (z.2, z.1.1, z.1.2))
    (hL : ∀ z ∈ U, z.1.1 ≠ 0) (b : ℕ → ℝ) (hb : Summable b)
    (hbound : ∀ p z, z ∈ U → ‖fderiv ℂ (fun y => chargeTerm R c₀ ν y p) z‖ ≤ b p)
    (z₀ : (ℂ × ℂ) × MixedCoefficientPoint S) (hz₀ : z₀ ∈ U)
    (hbase : Summable (fun p => chargeTerm R c₀ ν z₀ p))
    (z : (ℂ × ℂ) × MixedCoefficientPoint S) (hz : z ∈ U)
    (hchild : Summable (fun p => chargeTerm (MixedComplexRecipe.derivative v vL vW R) c₀ ν z p)) :
    fderiv ℂ (mixedChargeFunction R c₀ ν) z v =
      mixedChargeFunction (MixedComplexRecipe.derivative v vL vW R) c₀ ν z := by
  have hdiff : ∀ p y, y ∈ U → DifferentiableAt ℂ (fun w => chargeTerm R c₀ ν w p) y :=
    fun p y hy => chargeTerm_differentiable R hT hS ν p y (hF p y hy) (hL y hy)
  have ht := hasFDerivAt_tsum_of_isPreconnected hb hU hpre
    (fun p y hy => (hdiff p y hy).hasFDerivAt) hbound hz₀ hbase hz
  have hs : Summable (fun p => fderiv ℂ (fun y => chargeTerm R c₀ ν y p) z) :=
    Summable.of_norm_bounded hb (fun p => hbound p z hz)
  change fderiv ℂ (fun y => ∑' p, chargeTerm R c₀ ν y p) z v = _
  rw [ht.fderiv]
  have he : (∑' p, fderiv ℂ (fun y => chargeTerm R c₀ ν y p) z) v =
      ∑' p, fderiv ℂ (fun y => chargeTerm R c₀ ν y p) z v := by
    simpa only [ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℂ ℂ v).map_tsum hs
  rw [he]
  calc (∑' p, fderiv ℂ (fun y => chargeTerm R c₀ ν y p) z v) =
      ∑' p, ∑ k : Fin 11,
        chargeTerm (MixedComplexRecipe.derivative v vL vW R) c₀ ν z (11 * p + k) :=
      tsum_congr (fun p => chargeTerm_fderiv R hT hS ν p z v vL vW hvL hvW (hF p z hz) (hL z hz))
    _ = _ := derivative_charge_blocks _ c₀ ν z hchild

end Hilbert16.MixedLayers.MixedChargeExpansion
