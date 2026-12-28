import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.MonomialBounds
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Rates and clock exponents of comparable recipe jets -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem jet_monomial_clock_inverse {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (R0 : MixedComplexRecipe S) (word : List (Fin a)) :
    ∀ p : ℕ, ((MixedComplexRecipe.jet C word R0).monomial p).clockPower 0 ≤
        (R0.monomial (p / 11 ^ word.length)).clockPower 0 ∧
      (R0.monomial (p / 11 ^ word.length)).inversePower 0 ≤
        ((MixedComplexRecipe.jet C word R0).monomial p).inversePower 0 ∧
      ((MixedComplexRecipe.jet C word R0).monomial p).inversePower 0 ≤
        (R0.monomial (p / 11 ^ word.length)).inversePower 0 + word.length := by
  induction word with
  | nil =>
    intro p
    simp [MixedComplexRecipe.jet]
  | cons j rest ih =>
    intro p
    have hmono : (MixedComplexRecipe.jet C (j :: rest) R0).monomial p =
        mixedMonomialShift ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) (p % 11) := rfl
    have hdiv : p / 11 / 11 ^ rest.length = p / 11 ^ (rest.length + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    obtain ⟨h1, h2, h3⟩ := ih (p / 11)
    rw [hdiv] at h1 h2 h3
    rw [List.length_cons, hmono]
    have hcl : ∀ (μ : MixedMonomial) (k : ℕ),
        (mixedMonomialShift μ k).clockPower 0 ≤ μ.clockPower 0 := by
      intro μ k
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
        simp [mixedMonomialShift, Function.update_apply] <;> omega
    have hiv : ∀ (μ : MixedMonomial) (k : ℕ),
        μ.inversePower 0 ≤ (mixedMonomialShift μ k).inversePower 0 ∧
          (mixedMonomialShift μ k).inversePower 0 ≤ μ.inversePower 0 + 1 := by
      intro μ k
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
        simp [mixedMonomialShift, Function.update_apply] <;> omega
    refine ⟨le_trans (hcl _ _) h1, ?_, ?_⟩
    · exact le_trans h2 (hiv _ _).1
    · have := (hiv ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) (p % 11)).2
      push_cast
      linarith

/-- The rates of a jet monomial are those of the base monomial, and the slope too. -/
theorem jet_monomial_rate {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (R0 : MixedComplexRecipe S) (word : List (Fin a)) :
    ∀ p : ℕ, ((MixedComplexRecipe.jet C word R0).monomial p).rate =
      (R0.monomial (p / 11 ^ word.length)).rate := by
  induction word with
  | nil =>
    intro p
    simp [MixedComplexRecipe.jet]
  | cons j rest ih =>
    intro p
    have hmono : (MixedComplexRecipe.jet C (j :: rest) R0).monomial p =
        mixedMonomialShift ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) (p % 11) := rfl
    have hdiv : p / 11 / 11 ^ rest.length = p / 11 ^ (rest.length + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [List.length_cons, hmono]
    have hrate : ∀ (μ : MixedMonomial) (k : ℕ), (mixedMonomialShift μ k).rate = μ.rate := by
      intro μ k
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [mixedMonomialShift]
    rw [hrate, ih (p / 11), hdiv]

theorem monoWeight_comparable_base {S : MixedSpec} (c₀ ν : ℝ) (Ac : ℕ)
    [Countable (OrderedMixedTree S)] (i : MixedComparableIndex S c₀)
    (hcl : (mixedComparableMonomial c₀ i).rate 0 + c₀ * (mixedComparableMonomial c₀ i).rate 1 = ν)
    (hAc : (mixedComparableMonomial c₀ i).clockPower 0 ≤ Ac) :
    monoWeight (mixedComparableMonomial c₀ i) ≤
      3 + |ν| + (Ac : ℝ) + ((mixedComparableMonomial c₀ i).inversePower 0 : ℝ) := by
  rcases i with _ | ⟨⟨ν', hν'⟩, a', q'⟩
  · simp only [mixedComparableMonomial, monoWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at hcl hAc ⊢
    have h1 : |(if S.damped then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    have h2 : (0 : ℝ) ≤ (Ac : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ |ν| := abs_nonneg _
    simp only [Nat.cast_zero, abs_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    simp
    linarith
  · simp only [mixedComparableMonomial, monoWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at hcl hAc ⊢
    have h2 : (0 : ℝ) ≤ (Ac : ℝ) := Nat.cast_nonneg _
    have hν'0 : (0 : ℝ) ≤ |ν| := abs_nonneg _
    have hcl' : ν' = ν := by simpa using hcl
    rw [hcl']
    simp
    have hAc' : (a' : ℝ) ≤ Ac := by exact_mod_cast hAc
    linarith

end Hilbert16.MixedLayers.MixedChargeExpansion
