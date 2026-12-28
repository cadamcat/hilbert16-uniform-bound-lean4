import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.WidthTerms
import Hilbert16.Retest.PrefixSupport
/-! # Charging the inverse inside a positive width

If the sum with the width exponent is negative, the
two charged lower bounds multiply. Otherwise the width
itself is a lower bound for the denominator. The powers
are evaluated at the same corrected center hits.
Source: `05-elimination.tex:69–82,283–317,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Factors

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m M k B : ℕ} {F : FlagSignature M k}
  {w : ℕ → ℝ} {a : ℕ → Space m} {γ δ : Space m}

theorem exponential_le_one_at (A : FlagSequence F) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j))
    (pos : 0 ≤ exponentOfCoordinates m γ) :
    ∀ᶠ i in atTop, exponential γ (a i) ≤ 1 := by
  subst M
  obtain rfl : a = A.scale := funext fun i => funext (read i)
  exact (exponential_le_one_iff A γ).mpr pos

theorem exponential_add (γ δ x : Space m) :
    exponential (γ + δ) x = exponential γ x * exponential δ x := by
  simp only [exponential, Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add, Real.exp_add]

theorem moderate_of_lower (A : FlagSequence F) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j))
    (units : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1)
    (pos : 0 ≤ exponentOfCoordinates m γ)
    (lower : ∀ᶠ i in atTop, w i ^ B ≤ exponential γ (a i)) :
    moderate γ a w := by
  refine ⟨B, ?_⟩
  filter_upwards [units, lower, exponential_le_one_at A same read pos] with i hi low high
  exact ⟨low, (pow_le_one₀ hi.1.le hi.2).trans ((one_le_inv₀ (exponential_pos _ _)).mpr high)⟩

theorem width_lower (A : FlagSequence F) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j))
    (units : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1)
    (outer : ∀ᶠ i in atTop, w i ^ B ≤ exponential γ (a i))
    (net : exponentOfCoordinates m (δ + γ) < 0 →
      ∀ᶠ i in atTop, w i ^ B ≤ exponential (-(δ + γ)) (a i)) :
    ∀ᶠ i in atTop, w i ^ (B + B) ≤ exponential (-δ) (a i) := by
  have lower : ∀ᶠ i in atTop, w i ^ B ≤ exponential (-(δ + γ)) (a i) := by
    rcases lt_or_ge (exponentOfCoordinates m (δ + γ)) 0 with neg | pos
    · exact net neg
    filter_upwards [units, exponential_le_one_at A same read pos] with i hi high
    rw [exponential_neg]
    exact (pow_le_one₀ hi.1.le hi.2).trans ((one_le_inv₀ (exponential_pos _ _)).mpr high)
  filter_upwards [units, lower, outer] with i hi one two
  have sum : -(δ + γ) + γ = -δ := by abel
  rw [← sum, exponential_add, pow_add]
  exact mul_le_mul one two (pow_nonneg hi.1.le _) (exponential_pos _ _).le

#print axioms exponential_le_one_at
#print axioms exponential_add
#print axioms moderate_of_lower
#print axioms width_lower

end Hilbert16.CleanRoom.Factors
