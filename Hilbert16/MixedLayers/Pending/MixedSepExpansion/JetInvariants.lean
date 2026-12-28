import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.RecipeNumbering
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Invariants of the separated derivative recipes -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def ClockIndependent {S : MixedSpec} (R : MixedComplexRecipe S) : Prop :=
  ∀ p x oL oW, R.coefficient p x oL oW = R.coefficient p x 0 0

def SecondClockSupported {S : MixedSpec} (R : MixedComplexRecipe S) : Prop :=
  ∀ p, ((R.monomial p).clockPower 1 = 0 ∧ (R.monomial p).inversePower 1 = 0) ∨
    ∀ x oL oW, R.coefficient p x oL oW = 0

theorem shift_rate (μ : MixedMonomial) (k : ℕ) : (mixedMonomialShift μ k).rate = μ.rate := by
  unfold mixedMonomialShift
  split <;> rfl

theorem shift_slope (μ : MixedMonomial) (k : ℕ) : (mixedMonomialShift μ k).slope = μ.slope := by
  unfold mixedMonomialShift
  split <;> rfl

theorem derivative_coefficient_of_independent {S : MixedSpec} {R : MixedComplexRecipe S}
    (hR : ClockIndependent R) (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ)
    (p : ℕ) (x : MixedCoefficientPoint S) (oL oW : ℂ) :
    (MixedComplexRecipe.derivative v vL vW R).coefficient p x oL oW =
      if p % 11 = 0 then fderiv ℂ (fun y => R.coefficient (p / 11) y 0 0) x v.2
      else mixedMonomialFactor (R.monomial (p / 11)) vL vW (p % 11) *
        R.coefficient (p / 11) x 0 0 := by
  have hc (p : ℕ) (x : MixedCoefficientPoint S) (s t : ℂ) :
      R.coefficient p x s t = R.coefficient p x 0 0 := hR p x s t
  simp only [MixedComplexRecipe.derivative, hc, deriv_const, mul_zero, add_zero]

theorem independent_derivative {S : MixedSpec} {R : MixedComplexRecipe S}
    (hR : ClockIndependent R) (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ) :
    ClockIndependent (MixedComplexRecipe.derivative v vL vW R) := by
  intro p x oL oW
  rw [derivative_coefficient_of_independent hR, derivative_coefficient_of_independent hR]

theorem separated_independent (S : MixedSpec) [Countable (OrderedMixedTree S)] (c₀ : ℝ) :
    ClockIndependent (mixedSeparatedComplexRecipe S c₀) := by
  intro p x oL oW
  classical
  by_cases h : ∃ i, mixedSeparatedNumbering S c₀ i = p
  · simp only [mixedSeparatedComplexRecipe, dif_pos h]
    cases h.choose with
    | none => rfl
    | some t => rcases t with ⟨ν, B, l, e⟩; rfl
  · simp only [mixedSeparatedComplexRecipe, dif_neg h]

theorem separated_slope (S : MixedSpec) [Countable (OrderedMixedTree S)] (c₀ : ℝ) (p : ℕ) :
    ((mixedSeparatedComplexRecipe S c₀).monomial p).slope = c₀ := by
  classical
  by_cases h : ∃ i, mixedSeparatedNumbering S c₀ i = p
  · simp only [mixedSeparatedComplexRecipe, dif_pos h]
    cases h.choose with
    | none => rfl
    | some t => rcases t with ⟨ν, B, l, e⟩; rfl
  · simp only [mixedSeparatedComplexRecipe, dif_neg h]
    rfl

theorem separated_second_clock (S : MixedSpec) [Countable (OrderedMixedTree S)] (c₀ : ℝ) :
    SecondClockSupported (mixedSeparatedComplexRecipe S c₀) := by
  intro p
  left
  classical
  by_cases h : ∃ i, mixedSeparatedNumbering S c₀ i = p
  · simp only [mixedSeparatedComplexRecipe, dif_pos h]
    cases h.choose with
    | none => exact ⟨rfl, rfl⟩
    | some t => rcases t with ⟨ν, B, l, e⟩; exact ⟨rfl, rfl⟩
  · simp only [mixedSeparatedComplexRecipe, dif_neg h]
    exact ⟨rfl, rfl⟩

theorem second_clock_derivative {S : MixedSpec} {R : MixedComplexRecipe S}
    (hR : SecondClockSupported R) (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ) :
    SecondClockSupported (MixedComplexRecipe.derivative v vL vW R) := by
  intro p
  rcases hR (p / 11) with hgood | hzero
  · by_cases hk : p % 11 = 8
    · right
      intro x oL oW
      simp only [MixedComplexRecipe.derivative, hk, show ¬(8 : ℕ) = 0 by decide, if_false,
        mixedMonomialFactor, hgood.2, Nat.cast_zero, neg_zero, zero_mul]
    · left
      dsimp only [MixedComplexRecipe.derivative]
      unfold mixedMonomialShift
      split <;> simp_all [Function.update]
  · right
    intro x oL oW
    simp only [MixedComplexRecipe.derivative, hzero, fderiv_const_apply, deriv_const,
      ContinuousLinearMap.zero_apply, mul_zero, add_zero, ite_self]

theorem jet_independent {S : MixedSpec} [Countable (OrderedMixedTree S)] {a : ℕ}
    {K : ScalarKernel a} (C : MixedCertificate K S) (c₀ : ℝ) (word : List (Fin a)) :
    ClockIndependent (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) := by
  induction word with
  | nil => exact separated_independent S c₀
  | cons j rest ih => exact independent_derivative ih _ _ _

theorem jet_slope {S : MixedSpec} [Countable (OrderedMixedTree S)] {a : ℕ}
    {K : ScalarKernel a} (C : MixedCertificate K S) (c₀ : ℝ) (word : List (Fin a)) (p : ℕ) :
    ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).slope = c₀ := by
  induction word generalizing p with
  | nil => exact separated_slope S c₀ p
  | cons j rest ih => exact (shift_slope _ _).trans (ih _)

theorem jet_second_clock {S : MixedSpec} [Countable (OrderedMixedTree S)] {a : ℕ}
    {K : ScalarKernel a} (C : MixedCertificate K S) (c₀ : ℝ) (word : List (Fin a)) :
    SecondClockSupported (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) := by
  induction word with
  | nil => exact separated_second_clock S c₀
  | cons j rest ih => exact second_clock_derivative ih _ _ _

end Hilbert16.MixedLayers.MixedSepExpansion
