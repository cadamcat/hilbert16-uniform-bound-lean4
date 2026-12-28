import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Numbering
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.PhysicalDerivative
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.RecipeShape
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Differentiating a charge summand into the eleven recipe pieces -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem physicalTerm_differentiable {S : MixedSpec} (R : MixedComplexRecipe S) (p : ℕ)
    (z : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hF : DifferentiableAt ℂ
      (fun y : MixedCoefficientPoint S × ℂ × ℂ => R.coefficient p y.1 y.2.1 y.2.2)
      (z.2, z.1.1, z.1.2)) (hLne : z.1.1 ≠ 0) :
    DifferentiableAt ℂ (physicalTerm R p) z := by
  have hL : DifferentiableAt ℂ (fun y : (ℂ × ℂ) × MixedCoefficientPoint S => y.1.1) z := by fun_prop
  have hW : DifferentiableAt ℂ (fun y : (ℂ × ℂ) × MixedCoefficientPoint S => y.1.2) z := by fun_prop
  have hswap : DifferentiableAt ℂ
      (fun y : (ℂ × ℂ) × MixedCoefficientPoint S => (y.2, y.1.1, y.1.2)) z := by fun_prop
  have hc : DifferentiableAt ℂ
      (fun y : (ℂ × ℂ) × MixedCoefficientPoint S => R.coefficient p y.2 y.1.1 y.1.2) z :=
    hF.comp (f := fun y : (ℂ × ℂ) × MixedCoefficientPoint S => (y.2, y.1.1, y.1.2)) z hswap
  have hE₀ := (Complex.hasDerivAt_exp _).differentiableAt.comp z
    (hL.const_mul (-((R.monomial p).rate 0 : ℂ)))
  have hE₁ := (Complex.hasDerivAt_exp _).differentiableAt.comp z
    (hW.const_mul (-((R.monomial p).rate 1 : ℂ)))
  have hi := (hasDerivAt_inv hLne).differentiableAt.comp z hL
  exact (((hc.mul hE₀).mul hE₁).mul (hL.pow ((R.monomial p).clockPower 0))).mul
    (hi.pow ((R.monomial p).inversePower 0))

theorem physicalCharge_line_children {S : MixedSpec} (R : MixedComplexRecipe S)
    (hS : recipeSimple R) (c₀ ν : ℝ) (p : ℕ)
    (z v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ)
    (hvL : v.1.1 = (vL : ℂ)) (hvW : v.1.2 = (vW : ℂ))
    (hF : DifferentiableAt ℂ
      (fun y : MixedCoefficientPoint S × ℂ × ℂ => R.coefficient p y.1 y.2.1 y.2.2)
      (z.2, z.1.1, z.1.2)) (hLne : z.1.1 ≠ 0) :
    HasDerivAt (fun t : ℂ => physicalChargeTerm R c₀ ν p (z + t • v))
      (∑ k : Fin 11,
        physicalChargeTerm (MixedComplexRecipe.derivative v vL vW R) c₀ ν (11 * p + k) z) 0 := by
  classical
  have hdiv (k : Fin 11) : (11 * p + (k : ℕ)) / 11 = p := by omega
  have hmod (k : Fin 11) : (11 * p + (k : ℕ)) % 11 = k := by omega
  have hrate (k : Fin 11) :
      ((MixedComplexRecipe.derivative v vL vW R).monomial (11 * p + k)).rate = (R.monomial p).rate := by
    simp only [MixedComplexRecipe.derivative, hdiv, monomialShift_rate]
  by_cases hcharge : (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν
  · simp only [physicalChargeTerm, hcharge, hrate, ↓reduceIte]
    by_cases hc : simpleMonomial (R.monomial p)
    · exact physical_line_children R p z v vL vW hvL hvW hc hF hLne
    · have hz : ∀ x L W, R.coefficient p x L W = 0 := hS p hc
      have hzd (k : Fin 11) :
          (MixedComplexRecipe.derivative v vL vW R).coefficient (11 * p + k) z.2 z.1.1 z.1.2 = 0 := by
        simp only [MixedComplexRecipe.derivative, hdiv, hmod]
        split_ifs <;> simp [hz]
      have hf : (fun t : ℂ => physicalTerm R p (z + t • v)) = fun _ => 0 := by
        funext t
        simp [physicalTerm, hz]
      rw [hf]
      have hs : (∑ k : Fin 11, physicalTerm (MixedComplexRecipe.derivative v vL vW R) (11 * p + k) z) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp [physicalTerm, hzd k]
      rw [hs]
      simpa using! hasDerivAt_const (0 : ℂ) (0 : ℂ)
  · simp only [physicalChargeTerm, hcharge, hrate, ↓reduceIte, Finset.sum_const_zero]
    simpa using! hasDerivAt_const (0 : ℂ) (0 : ℂ)

theorem chargeTerm_differentiable {S : MixedSpec} (R : MixedComplexRecipe S) {c₀ : ℝ}
    (hT : recipeTranslation c₀ R) (hS : recipeSimple R) (ν : ℝ) (p : ℕ)
    (z : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hF : DifferentiableAt ℂ
      (fun y : MixedCoefficientPoint S × ℂ × ℂ => R.coefficient p y.1 y.2.1 y.2.2)
      (z.2, z.1.1, z.1.2)) (hLne : z.1.1 ≠ 0) :
    DifferentiableAt ℂ (fun y => chargeTerm R c₀ ν y p) z := by
  classical
  have he : (fun y => chargeTerm R c₀ ν y p) = physicalChargeTerm R c₀ ν p :=
    funext fun y => chargeTerm_eq_physical hT hS ν y p
  rw [he]
  change DifferentiableAt ℂ (fun y =>
    if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν then physicalTerm R p y else 0) z
  by_cases hcharge : (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν
  · simp only [physicalChargeTerm, hcharge, ↓reduceIte]
    exact physicalTerm_differentiable R p z hF hLne
  · simp only [physicalChargeTerm, hcharge, ↓reduceIte]
    exact differentiableAt_const _

theorem chargeTerm_fderiv {S : MixedSpec} (R : MixedComplexRecipe S) {c₀ : ℝ}
    (hT : recipeTranslation c₀ R) (hS : recipeSimple R) (ν : ℝ) (p : ℕ)
    (z v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ)
    (hvL : v.1.1 = (vL : ℂ)) (hvW : v.1.2 = (vW : ℂ))
    (hF : DifferentiableAt ℂ
      (fun y : MixedCoefficientPoint S × ℂ × ℂ => R.coefficient p y.1 y.2.1 y.2.2)
      (z.2, z.1.1, z.1.2)) (hLne : z.1.1 ≠ 0) :
    fderiv ℂ (fun y => chargeTerm R c₀ ν y p) z v =
      ∑ k : Fin 11, chargeTerm (MixedComplexRecipe.derivative v vL vW R) c₀ ν z (11 * p + k) := by
  have ht := recipeTranslation_derivative hT v vL vW
  have hs := recipeSimple_derivative hS v vL vW
  have hline : HasLineDerivAt ℂ (fun y => chargeTerm R c₀ ν y p)
      (∑ k : Fin 11, chargeTerm (MixedComplexRecipe.derivative v vL vW R) c₀ ν z (11 * p + k)) z v := by
    simpa only [HasLineDerivAt, chargeTerm_eq_physical hT hS, chargeTerm_eq_physical ht hs] using
      physicalCharge_line_children R hS c₀ ν p z v vL vW hvL hvW hF hLne
  exact ((chargeTerm_differentiable R hT hS ν p z hF hLne).hasFDerivAt.hasLineDerivAt v).unique hline

end Hilbert16.MixedLayers.MixedChargeExpansion
