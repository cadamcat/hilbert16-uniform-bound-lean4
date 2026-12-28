import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.WidthLowerOrder
import Hilbert16.Retest.PrefixSupport
/-! # The bound for a collected negative exponent

A factor of nonnegative order has upper bound one.
For any other factor use its power bound. Multiplication
gives the bound on the collected term. If that term has
negative order, this gives both bounds at the original hit.
Source: `05-elimination.tex:69–82,156–182,283–306,452–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Factors

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m M k : ℕ} {F : FlagSignature M k}
  {a : ℕ → Space m} {ρ : ℕ → ℝ} {ν γ : Space m}

def upper (γ : Space m) (a : ℕ → Space m) (ρ : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ᶠ i in atTop, ρ i ^ N ≤ exponential (-γ) (a i)

theorem moderate.upper_bound (h : moderate γ a ρ) : upper γ a ρ := by
  obtain ⟨N, both⟩ := h.neg
  exact ⟨N, both.mono fun _ hi => hi.1⟩

theorem upper.of_nonnegative (A : FlagSequence F) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j))
    (pos : 0 ≤ exponentOfCoordinates m γ) : upper γ a ρ := by
  refine ⟨0, ?_⟩
  filter_upwards [exponential_le_one_at A same read pos] with i hi
  rw [pow_zero, exponential_neg]
  exact (one_le_inv₀ (exponential_pos _ _)).mpr hi

theorem upper.add (h : upper γ a ρ) (g : upper ν a ρ)
    (pos : ∀ᶠ i in atTop, 0 ≤ ρ i) : upper (γ + ν) a ρ := by
  obtain ⟨M, left⟩ := h
  obtain ⟨N, right⟩ := g
  refine ⟨M + N, ?_⟩
  filter_upwards [pos, left, right] with i hi l r
  rw [pow_add, neg_add, exponential_add]
  exact mul_le_mul l r (pow_nonneg hi _) (exponential_pos _ _).le

theorem upper.inverted (A : FlagSequence F) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j))
    (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (bound : upper γ a ρ)
    (neg : exponentOfCoordinates m γ < 0) : moderate γ a ρ := by
  obtain ⟨N, lower⟩ := bound
  have pos : 0 ≤ exponentOfCoordinates m (-γ) := by
    rw [negate_order]
    exact neg_nonneg.mpr neg.le
  simpa only [neg_neg] using (moderate_of_lower A same read units pos lower).neg

#print axioms moderate.upper_bound
#print axioms upper.of_nonnegative
#print axioms upper.add
#print axioms upper.inverted

end Hilbert16.CleanRoom.Factors
