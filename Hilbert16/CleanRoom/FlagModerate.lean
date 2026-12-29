import Hilbert16.EliminationCenterPackages.Pending.FlagMonomialDecay
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.MonomialBounded
/-! # Two-sided monomial comparisons on the same ordered scales

A power comparison of two monomials is an order inequality on
their exponents. Hence it holds on any saturated sequence with
the same ordered scale positions, including a change of the
ordinary inputs at the reference free values.
Source: `02-flags.tex:17–49`, `05-elimination.tex:120–131,156–173,283–302`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Factors

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k k' : ℕ} {F : FlagSignature m k} {G : FlagSignature m k'}
  {γ ν : Space m} {a b : ℕ → Space m}

def exponential (γ : Space m) (x : Space m) : ℝ := Real.exp (-(∑ j, γ j * x j))

theorem exponential_pos (γ x : Space m) : 0 < exponential γ x := Real.exp_pos _

theorem exponential_neg (γ x : Space m) : exponential (-γ) x = (exponential γ x)⁻¹ := by
  simp only [exponential, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg, Real.exp_neg, inv_inv]

theorem exponential_decay (A : FlagSequence F) (positive : 0 < exponentOfCoordinates m γ) :
    Tendsto (exponential γ ∘ A.scale) atTop (𝓝 0) := by
  simpa only [exponentCoordinates_ofCoordinates, Function.comp_def, exponential] using
    Hilbert16.EliminationCenterPackages.flag_monomial_tendsto_zero A _ positive

theorem exponential_le_one_iff (A : FlagSequence F) (γ : Space m) :
    (∀ᶠ i in atTop, exponential γ (A.scale i) ≤ 1) ↔ 0 ≤ exponentOfCoordinates m γ := by
  constructor
  · intro eventual
    by_contra! neg
    have d : 0 < exponentOfCoordinates m (-γ) := by rw [negate_order]; exact neg_pos.mpr neg
    obtain ⟨i, hi, small⟩ := (eventual.and ((exponential_decay A d).eventually
      (gt_mem_nhds one_pos))).exists
    rw [Function.comp_apply, exponential_neg] at small
    exact (not_lt_of_ge ((one_le_inv₀ (exponential_pos _ _)).mpr hi)) small
  · intro nonnegative
    rcases nonnegative.eq_or_lt with eq | pos
    · obtain rfl := (exponentOfCoordinates_eq_zero_iff γ).mp eq.symm
      exact Eventually.of_forall fun _ => by simp [exponential]
    exact ((exponential_decay A pos).eventually (ge_mem_nhds one_pos))

theorem exponential_power_iff (ν γ x : Space m) (N : ℕ) :
    exponential ν x ^ N ≤ exponential γ x ↔
      exponential (fun j => (N : ℝ) * ν j - γ j) x ≤ 1 := by
  unfold exponential
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Real.exp_le_one_iff]
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  constructor <;> intro h <;> linarith

theorem exponential_power_transfer (A : FlagSequence F) (B : FlagSequence G)
    {N : ℕ} (h : ∀ᶠ i in atTop, exponential ν (A.scale i) ^ N ≤ exponential γ (A.scale i)) :
    ∀ᶠ i in atTop, exponential ν (B.scale i) ^ N ≤ exponential γ (B.scale i) := by
  simp only [exponential_power_iff] at h ⊢
  exact (exponential_le_one_iff B _).mpr ((exponential_le_one_iff A _).mp h)

end Hilbert16.CleanRoom.Factors
