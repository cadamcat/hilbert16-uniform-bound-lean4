import Mathlib.Logic.Equiv.Fin.Basic
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ChargeTerms
import Hilbert16.MixedLayers.SeparatedComplexRecipe
/-! # Regrouping the numbered slots of a derivative recipe -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem summable_eleven_blocks {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} (hf : Summable f) :
    Summable (fun p : ℕ => ∑ k : Fin 11, f (11 * p + k)) := by
  have hs := hf.comp_injective (Nat.divModEquiv 11).symm.injective
  simpa only [Function.comp_def, Nat.divModEquiv_symm_apply, mul_comm,
    tsum_fintype] using hs.prod

theorem tsum_eleven_blocks {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} (hf : Summable f) :
    (∑' p : ℕ, ∑ k : Fin 11, f (11 * p + k)) = ∑' p : ℕ, f p := by
  have hs := hf.comp_injective (Nat.divModEquiv 11).symm.injective
  have he := (Nat.divModEquiv 11).symm.tsum_eq f
  calc
    _ = ∑' p : ℕ × Fin 11, f ((Nat.divModEquiv 11).symm p) := by
      simpa only [Function.comp_def, Nat.divModEquiv_symm_apply, mul_comm,
        tsum_fintype] using hs.tsum_prod.symm
    _ = _ := he

theorem chargeFunction_derivative_blocks {S : MixedSpec} (R : MixedComplexRecipe S)
    (c₀ ν vL vW : ℝ) (vx : MixedCoefficientPoint S)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hs : Summable (fun p : ℕ => chargeTerm
      (MixedComplexRecipe.derivative (((vL : ℂ), (vW : ℂ)), vx) vL vW R) c₀ ν p q)) :
    (∑' p : ℕ, ∑ k : Fin 11, chargeTerm
      (MixedComplexRecipe.derivative (((vL : ℂ), (vW : ℂ)), vx) vL vW R)
        c₀ ν (11 * p + k) q) =
      mixedSepChargeFunction
        (MixedComplexRecipe.derivative (((vL : ℂ), (vW : ℂ)), vx) vL vW R) c₀ ν q := by
  rw [tsum_eleven_blocks hs, chargeFunction_eq_tsum]

end Hilbert16.MixedLayers.MixedSepExpansion
