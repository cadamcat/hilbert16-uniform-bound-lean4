import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Polynomial bounds for derivative monomial factors -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def monoWeight (μ : MixedMonomial) : ℝ :=
  1 + |μ.rate 0| + |μ.rate 1| + |μ.slope| + (μ.clockPower 0 : ℝ) + (μ.clockPower 1 : ℝ) +
    (μ.inversePower 0 : ℝ) + (μ.inversePower 1 : ℝ) + (μ.detuningPower : ℝ) +
    (μ.inverseDetuningPower : ℝ)

/-- A jet shift raises the size of a monomial by at most one. -/
theorem monoWeight_shift_le (μ : MixedMonomial) (k : ℕ) :
    monoWeight (mixedMonomialShift μ k) ≤ monoWeight μ + 1 := by
  have hsub : ∀ c : ℕ, ((c - 1 : ℕ) : ℝ) ≤ (c : ℝ) := fun c => by exact_mod_cast Nat.sub_le c 1
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [mixedMonomialShift, monoWeight, Function.update_apply] <;> simp <;>
    first
    | linarith
    | (have := hsub (μ.clockPower 0); linarith)
    | (have := hsub (μ.clockPower 1); linarith)
    | (have := hsub (μ.detuningPower); linarith)

/-- The factor multiplying a jet term is bounded by the size of the monomial times the direction
(for monomials without slope, as all monomials of the comparable recipe are). -/
theorem norm_mixedMonomialFactor_le (μ : MixedMonomial) (hs : μ.slope = 0)
    (vL vW : ℝ) (k : ℕ) :
    ‖mixedMonomialFactor μ vL vW k‖ ≤ monoWeight μ * (|vL| + |vW|) := by
  have hr0 : |μ.rate 0| ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hr1 : |μ.rate 1| ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hc0 : ((μ.clockPower 0 : ℕ) : ℝ) ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hc1 : ((μ.clockPower 1 : ℕ) : ℝ) ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hi0 : ((μ.inversePower 0 : ℕ) : ℝ) ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hi1 : ((μ.inversePower 1 : ℕ) : ℝ) ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hd : ((μ.detuningPower : ℕ) : ℝ) ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hid : ((μ.inverseDetuningPower : ℕ) : ℝ) ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hM : 0 ≤ monoWeight μ := by
    unfold monoWeight
    have := abs_nonneg (μ.rate 0)
    have := abs_nonneg (μ.rate 1)
    have := abs_nonneg (μ.slope)
    have := (Nat.cast_nonneg (μ.clockPower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.clockPower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 0) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inversePower 1) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.detuningPower) : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg (μ.inverseDetuningPower) : (0 : ℝ) ≤ _)
    linarith
  have hv0 := abs_nonneg vL
  have hv1 := abs_nonneg vW
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [mixedMonomialFactor, hs, Complex.ofReal_zero, zero_mul, mul_zero, neg_zero,
      norm_zero, norm_mul, norm_neg, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs] <;>
    linarith [mul_le_mul_of_nonneg_right hr0 hv0, mul_le_mul_of_nonneg_right hr0 hv1,
      mul_le_mul_of_nonneg_right hr1 hv0, mul_le_mul_of_nonneg_right hr1 hv1,
      mul_le_mul_of_nonneg_right hc0 hv0, mul_le_mul_of_nonneg_right hc0 hv1,
      mul_le_mul_of_nonneg_right hc1 hv0, mul_le_mul_of_nonneg_right hc1 hv1,
      mul_le_mul_of_nonneg_right hi0 hv0, mul_le_mul_of_nonneg_right hi0 hv1,
      mul_le_mul_of_nonneg_right hi1 hv0, mul_le_mul_of_nonneg_right hi1 hv1,
      mul_le_mul_of_nonneg_right hd hv0, mul_le_mul_of_nonneg_right hd hv1,
      mul_le_mul_of_nonneg_right hid hv0, mul_le_mul_of_nonneg_right hid hv1,
      mul_nonneg hM hv0, mul_nonneg hM hv1]

/-- Jet shifts keep the slope of a monomial. -/
theorem mixedMonomialShift_slope (μ : MixedMonomial) (k : ℕ) :
    (mixedMonomialShift μ k).slope = μ.slope := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp [mixedMonomialShift]

/-- Along a jet word of length `L`, the monomial of the coefficient at `p` has size at most that of the
base monomial at `p / 11 ^ L` plus `L`, and the same slope. -/
theorem jet_monomial_weight {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (R0 : MixedComplexRecipe S) (word : List (Fin a)) :
    ∀ p : ℕ, monoWeight ((MixedComplexRecipe.jet C word R0).monomial p) ≤
        monoWeight (R0.monomial (p / 11 ^ word.length)) + word.length ∧
      ((MixedComplexRecipe.jet C word R0).monomial p).slope = (R0.monomial (p / 11 ^ word.length)).slope := by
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
    obtain ⟨h1, h2⟩ := ih (p / 11)
    rw [hdiv] at h1 h2
    rw [List.length_cons, hmono]
    refine ⟨?_, ?_⟩
    · have := monoWeight_shift_le ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) (p % 11)
      push_cast
      linarith
    · rw [mixedMonomialShift_slope, h2]

/-- The factor of the derivative of a monomial: the monomial's slope is zero for all base monomials. -/
theorem jet_monomial_slope_zero {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (R0 : MixedComplexRecipe S) (hs0 : ∀ n, (R0.monomial n).slope = 0)
    (word : List (Fin a)) (p : ℕ) :
    ((MixedComplexRecipe.jet C word R0).monomial p).slope = 0 := by
  rw [(jet_monomial_weight C R0 word p).2]
  exact hs0 _

end Hilbert16.MixedLayers.MixedChargeExpansion
