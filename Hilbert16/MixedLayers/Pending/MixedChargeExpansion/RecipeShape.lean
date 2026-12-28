import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Numbering
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
/-! # The monomials and clock translation of comparable recipes -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def simpleMonomial (μ : MixedMonomial) : Prop :=
  μ.clockPower 1 = 0 ∧ μ.inversePower 1 = 0 ∧ μ.detuningPower = 0 ∧ μ.inverseDetuningPower = 0

def recipeSimple {S : MixedSpec} (R : MixedComplexRecipe S) : Prop :=
  ∀ p, ¬ simpleMonomial (R.monomial p) → ∀ x L W, R.coefficient p x L W = 0

def recipeTranslation {S : MixedSpec} (c₀ : ℝ) (R : MixedComplexRecipe S) : Prop :=
  ∀ p x L W, R.coefficient p x L W = R.coefficient p x 0 (W - (c₀ : ℂ) * L)

theorem monomialShift_rate (μ : MixedMonomial) (k : ℕ) :
    (mixedMonomialShift μ k).rate = μ.rate := by
  unfold mixedMonomialShift
  split <;> rfl

theorem base_recipe_simple {S : MixedSpec} (c₀ : ℝ) :
    recipeSimple (mixedComparableComplexRecipe S c₀) := by
  classical
  intro p hp
  exfalso
  apply hp
  unfold mixedComparableComplexRecipe
  dsimp only
  split_ifs with h
  · cases h.choose with
    | none => simp [simpleMonomial, mixedComparableMonomial]
    | some i => rcases i with ⟨ν, a, q⟩; simp [simpleMonomial, mixedComparableMonomial]
  · simp [simpleMonomial, mixedComparableMonomial]

theorem recipeSimple_derivative {S : MixedSpec} {R : MixedComplexRecipe S}
    (hR : recipeSimple R) (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ) :
    recipeSimple (MixedComplexRecipe.derivative v vL vW R) := by
  intro p hp x L W
  by_cases hc : simpleMonomial (R.monomial (p / 11))
  · obtain ⟨hc, hi, hd, he⟩ := hc
    have hk : p % 11 < 11 := Nat.mod_lt _ (by decide)
    interval_cases hmod : p % 11 <;>
      simp_all [MixedComplexRecipe.derivative, simpleMonomial, mixedMonomialShift,
        mixedMonomialFactor, Function.update]
  · have hz : ∀ y A B, R.coefficient (p / 11) y A B = 0 := hR _ hc
    simp only [MixedComplexRecipe.derivative]
    split_ifs <;> simp [hz]

theorem jet_recipe_simple {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (c₀ : ℝ) (word : List (Fin a)) :
    recipeSimple (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) := by
  induction word with
  | nil => exact base_recipe_simple c₀
  | cons j rest ih => exact recipeSimple_derivative ih _ _ _

theorem base_recipe_translation {S : MixedSpec} (c₀ : ℝ) :
    recipeTranslation c₀ (mixedComparableComplexRecipe S c₀) := by
  classical
  intro p x L W
  unfold mixedComparableComplexRecipe
  dsimp only
  split_ifs with h
  · cases h.choose with
    | none => rfl
    | some i => rcases i with ⟨ν, a, q⟩; simp
  · rfl

theorem recipeTranslation_derivative {S : MixedSpec} {c₀ : ℝ} {R : MixedComplexRecipe S}
    (hR : recipeTranslation c₀ R) (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ) :
    recipeTranslation c₀ (MixedComplexRecipe.derivative v vL vW R) := by
  intro p x L W
  simp only [MixedComplexRecipe.derivative]
  by_cases hp : p % 11 = 0
  · simp only [hp, if_true]
    have e1 : (fun y => R.coefficient (p / 11) y L W) =
        fun y => R.coefficient (p / 11) y 0 (W - (c₀ : ℂ) * L) := funext fun y => hR _ y L W
    have hL : ∀ A B : ℂ, deriv (fun s => R.coefficient (p / 11) x s B) A =
        -((c₀ : ℂ) * deriv (fun t => R.coefficient (p / 11) x 0 t) (B - (c₀ : ℂ) * A)) := by
      intro A B
      have he : (fun s => R.coefficient (p / 11) x s B) =
          fun s => (fun t => R.coefficient (p / 11) x 0 t) (B - (c₀ : ℂ) * s) :=
        funext fun s => hR _ x s B
      have hm := deriv_comp_mul_left
        (f := fun u => (fun t => R.coefficient (p / 11) x 0 t) (B - u))
        (c := (c₀ : ℂ)) (x := A)
      have hs := deriv_comp_const_sub (f := fun t => R.coefficient (p / 11) x 0 t)
        (a := B) (x := (c₀ : ℂ) * A)
      simp only [smul_eq_mul] at hm
      rw [hs] at hm
      rw [he]
      change deriv (fun s => (fun u => R.coefficient (p / 11) x 0 (B - u))
        ((c₀ : ℂ) * s)) A = _
      rw [hm]
      ring
    have hW : deriv (fun s => R.coefficient (p / 11) x L s) W =
        deriv (fun t => R.coefficient (p / 11) x 0 t) (W - (c₀ : ℂ) * L) := by
      have he : (fun s => R.coefficient (p / 11) x L s) =
          fun s => (fun t => R.coefficient (p / 11) x 0 t) (s - (c₀ : ℂ) * L) :=
        funext fun s => hR _ x L s
      rw [he, deriv_comp_sub_const]
    rw [e1, hL L W, hW, hL 0 (W - (c₀ : ℂ) * L)]
    simp only [mul_zero, sub_zero]
  · simp only [hp, if_false]
    rw [hR]

theorem jet_recipe_translation {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (c₀ : ℝ) (word : List (Fin a)) :
    recipeTranslation c₀ (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) := by
  induction word with
  | nil => exact base_recipe_translation c₀
  | cons j rest ih => exact recipeTranslation_derivative ih _ _ _

/-- A recipe term evaluated at the physical clocks. -/
def physicalTerm {S : MixedSpec} (R : MixedComplexRecipe S) (p : ℕ)
    (z : (ℂ × ℂ) × MixedCoefficientPoint S) : ℂ :=
  R.coefficient p z.2 z.1.1 z.1.2 *
    Complex.exp (-((R.monomial p).rate 0 : ℂ) * z.1.1) *
      Complex.exp (-((R.monomial p).rate 1 : ℂ) * z.1.2) *
        z.1.1 ^ (R.monomial p).clockPower 0 * (z.1.1⁻¹) ^ (R.monomial p).inversePower 0

def physicalChargeTerm {S : MixedSpec} (R : MixedComplexRecipe S) (c₀ ν : ℝ) (p : ℕ)
    (z : (ℂ × ℂ) × MixedCoefficientPoint S) : ℂ := by
  classical
  exact if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν then physicalTerm R p z else 0

theorem chargeTerm_eq_physical {S : MixedSpec} {c₀ : ℝ} {R : MixedComplexRecipe S}
    (hR : recipeTranslation c₀ R) (hS : recipeSimple R) (ν : ℝ)
    (z : (ℂ × ℂ) × MixedCoefficientPoint S) (p : ℕ) :
    chargeTerm R c₀ ν z p = physicalChargeTerm R c₀ ν p z := by
  classical
  by_cases hcharge : (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν
  · by_cases hc : simpleMonomial (R.monomial p)
    · obtain ⟨hc, hi, hd, he⟩ := hc
      have hν : (ν : ℂ) = ((R.monomial p).rate 0 : ℂ) +
          (c₀ : ℂ) * ((R.monomial p).rate 1 : ℂ) := by exact_mod_cast hcharge.symm
      have hexp : Complex.exp (-((R.monomial p).rate 1 : ℂ) *
          (z.1.2 - (c₀ : ℂ) * z.1.1)) * Complex.exp (-(ν : ℂ) * z.1.1) =
          Complex.exp (-((R.monomial p).rate 0 : ℂ) * z.1.1) *
            Complex.exp (-((R.monomial p).rate 1 : ℂ) * z.1.2) := by
        rw [← Complex.exp_add, ← Complex.exp_add, hν]
        congr 1
        ring
      simp only [chargeTerm, physicalChargeTerm, physicalTerm, hcharge, hc, hi, hd, he,
        and_self, ↓reduceIte]
      rw [hR p z.2 z.1.1 z.1.2]
      calc _ = R.coefficient p z.2 0 (z.1.2 - (c₀ : ℂ) * z.1.1) *
          (Complex.exp (-((R.monomial p).rate 1 : ℂ) *
            (z.1.2 - (c₀ : ℂ) * z.1.1)) * Complex.exp (-(ν : ℂ) * z.1.1)) *
              z.1.1 ^ (R.monomial p).clockPower 0 * (z.1.1⁻¹) ^ (R.monomial p).inversePower 0 := by ring
        _ = _ := by rw [hexp]; ring
    · simp [chargeTerm, physicalChargeTerm, physicalTerm, hS p hc]
  · simp [chargeTerm, physicalChargeTerm, hcharge]

theorem chargeFunction_eq_physical {S : MixedSpec} {c₀ : ℝ} {R : MixedComplexRecipe S}
    (hR : recipeTranslation c₀ R) (hS : recipeSimple R) (ν : ℝ)
    (z : (ℂ × ℂ) × MixedCoefficientPoint S) :
    mixedChargeFunction R c₀ ν z = ∑' p, physicalChargeTerm R c₀ ν p z :=
  tsum_congr (chargeTerm_eq_physical hR hS ν z)

end Hilbert16.MixedLayers.MixedChargeExpansion
