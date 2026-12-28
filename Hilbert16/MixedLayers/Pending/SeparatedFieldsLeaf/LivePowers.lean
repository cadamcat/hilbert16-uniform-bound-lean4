import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Private
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private def SecondClockPower (μ : MixedMonomial) : Prop :=
  μ.clockPower 1 ≠ 0 ∨ μ.inversePower 1 ≠ 0

private theorem second_shift_factor (μ : MixedMonomial) (vL vW : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hk10 : k ≤ 10) (h1 : μ.clockPower 1 = 0) (h2 : μ.inversePower 1 = 0)
    (hb : SecondClockPower (mixedMonomialShift μ k)) : mixedMonomialFactor μ vL vW k = 0 := by
  interval_cases k <;> simp_all [SecondClockPower, mixedMonomialShift, mixedMonomialFactor, Function.update_apply]

private theorem second_derivative_zero {S : MixedSpec} (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ)
    (R : MixedComplexRecipe S)
    (hR : ∀ q, SecondClockPower (R.monomial q) → ∀ x oL oW, R.coefficient q x oL oW = 0) :
    ∀ p, SecondClockPower ((MixedComplexRecipe.derivative v vL vW R).monomial p) →
      ∀ x oL oW, (MixedComplexRecipe.derivative v vL vW R).coefficient p x oL oW = 0 := by
  intro p hp x oL oW
  have hk1 : p % 11 < 11 := Nat.mod_lt _ (by norm_num)
  have hp' : SecondClockPower (mixedMonomialShift (R.monomial (p / 11)) (p % 11)) := hp
  by_cases hk0 : p % 11 = 0
  · have hbq : SecondClockPower (R.monomial (p / 11)) := by
      have h := hp'
      rw [hk0] at h
      simpa [mixedMonomialShift] using h
    have hzf : (fun y => R.coefficient (p / 11) y oL oW) = fun _ => 0 :=
      funext fun y => hR _ hbq y oL oW
    have hzg : (fun s => R.coefficient (p / 11) x s oW) = fun _ => 0 :=
      funext fun s => hR _ hbq x s oW
    have hzh : (fun s => R.coefficient (p / 11) x oL s) = fun _ => 0 :=
      funext fun s => hR _ hbq x oL s
    simp only [MixedComplexRecipe.derivative, hk0, if_true]
    rw [hzf, hzg, hzh]
    simp
  · simp only [MixedComplexRecipe.derivative, hk0, if_false]
    by_cases hbq : SecondClockPower (R.monomial (p / 11))
    · rw [hR _ hbq x oL oW, mul_zero]
    · have hbq' := hbq
      unfold SecondClockPower at hbq'
      push_neg at hbq'
      obtain ⟨h1, h2⟩ := hbq'
      rw [second_shift_factor (R.monomial (p / 11)) vL vW (p % 11) (Nat.one_le_iff_ne_zero.mpr hk0)
        (by omega) h1 h2 hp', zero_mul]


private theorem separated_base_good {S : MixedSpec} (c₀ : ℝ) (q : ℕ) :
    ¬ SecondClockPower ((mixedSeparatedComplexRecipe S c₀).monomial q) := by
  have hgood : ∀ i : MixedSeparatedIndex S c₀, ¬ SecondClockPower (mixedSeparatedMonomial c₀ i) := by
    intro i
    cases i with
    | none => simp [SecondClockPower, mixedSeparatedMonomial]
    | some x =>
      obtain ⟨ν, B, l, e⟩ := x
      simp [SecondClockPower, mixedSeparatedMonomial]
  unfold mixedSeparatedComplexRecipe
  dsimp only
  split_ifs <;> exact hgood _

private theorem separated_jet_second_zero {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (word : List (Fin a)) (c₀ : ℝ) :
    ∀ p, SecondClockPower ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p) →
      ∀ x oL oW, (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).coefficient p x oL oW = 0 := by
  induction word with
  | nil =>
    intro p hp
    exact absurd hp (separated_base_good c₀ p)
  | cons j rest ih =>
    exact second_derivative_zero _ _ _ (MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)) ih

theorem live_second_powers {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (word : List (Fin a)) (c₀ : ℝ) (p : ℕ)
    (hlive : (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).coefficient p ≠ 0) :
    ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).clockPower 1 = 0 ∧
      ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).inversePower 1 = 0 := by
  by_contra h
  have hbad : SecondClockPower ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p) := by
    simpa only [SecondClockPower, not_and_or, ne_eq] using h
  apply hlive
  funext x oL oW
  exact separated_jet_second_zero C word c₀ p hbad x oL oW

theorem jet_slope {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (word : List (Fin a)) (c₀ : ℝ) :
    ∀ p, ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p).slope = c₀ := by
  have hbase : ∀ i : MixedSeparatedIndex S c₀, (mixedSeparatedMonomial c₀ i).slope = c₀ := by
    intro i
    cases i with
    | none => rfl
    | some x => obtain ⟨ν, B, l, e⟩ := x; rfl
  induction word with
  | nil =>
    intro p
    change ((mixedSeparatedComplexRecipe S c₀).monomial p).slope = c₀
    unfold mixedSeparatedComplexRecipe
    dsimp only
    split_ifs <;> exact hbase _
  | cons j rest ih =>
    intro p
    change (mixedMonomialShift ((MixedComplexRecipe.jet C rest (mixedSeparatedComplexRecipe S c₀)).monomial
      (p / 11)) (p % 11)).slope = c₀
    have hshift : ∀ (μ : MixedMonomial) (k : ℕ), (mixedMonomialShift μ k).slope = μ.slope := by
      intro μ k
      unfold mixedMonomialShift
      split <;> rfl
    rw [hshift]
    exact ih (p / 11)

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
