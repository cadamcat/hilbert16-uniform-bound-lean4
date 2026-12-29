import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Hilbert16.Blueprint.Subdivision.Covers.ResonanceSubdivision
/-! # Finite rate margins and assembly of resonance subdivisions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem finite_positive_floor {I : Type*} [Fintype I] (v : I → ℝ)
    (hv : ∀ i, 0 < v i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ v i := by
  classical
  suffices ∀ S : Finset I, ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ S, δ ≤ v i by
    obtain ⟨δ, hδ, hb⟩ := this Finset.univ
    exact ⟨δ, hδ, fun i => hb i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨δ, hδ, hb⟩ := ih
    refine ⟨min δ (v i), lt_min hδ (hv i), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hb j hj)

theorem slope_margin {a b c : ℝ} (ha : a ≠ 0)
    (hc : |c| < |a| / (2 * (|b| + 1))) : |a| / 2 ≤ |a + b * c| := by
  have hden : 0 < 2 * (|b| + 1) := by positivity
  have hc' := (lt_div_iff₀ hden).mp hc
  have hbc : |b * c| < |a| / 2 := by
    rw [abs_mul]
    have hnonneg := abs_nonneg c
    nlinarith
  have he : a = (a + b * c) + -(b * c) := by ring
  have ht := abs_add_le (a + b * c) (-(b * c))
  rw [← he, abs_neg] at ht
  linarith

/-- The small state derivative of a weighted field bounds the amplitude
of each new linear annulus. Source: 09-subdivision.tex:633–650. -/
theorem annulusAmplitude_le_four {A F logDerivative ε : ℝ}
    (hunit : |F + logDerivative - 1| ≤ 1 / 2)
    (hderivative : |A * (F + logDerivative)| ≤ 2 * ε) : |A| ≤ 4 * ε := by
  have ht := abs_add_le (F + logDerivative) (1 - (F + logDerivative))
  have hneg : |1 - (F + logDerivative)| = |F + logDerivative - 1| := abs_sub_comm _ _
  have hone : |(F + logDerivative) + (1 - (F + logDerivative))| = (1 : ℝ) := by
    ring_nf
    norm_num
  rw [hone, hneg] at ht
  rw [abs_mul] at hderivative
  have hA := abs_nonneg A
  nlinarith

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

end Hilbert16.ScalarSubdivision
