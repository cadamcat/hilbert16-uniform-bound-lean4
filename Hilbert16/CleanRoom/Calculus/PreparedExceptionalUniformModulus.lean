import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedExceptionalModulus
/-! # Exceptional bounds for every power on the same ray -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- Each power has its own constant in the exceptional error.
Enlarging that constant on a bounded interval keeps the starting
column independent of the power. Source: `02-flags.tex:793–835`. -/
theorem preparedExceptional_allPowers {C : ℝ} (Cnonnegative : 0 ≤ C) :
    ∃ E : ℕ → VanishingModulus, ∀ (power : ℕ) (u f : ℝ), 1 ≤ f → Real.exp u ≤ f →
      C * f ≤ (E power).value u * Real.exp f / (1 + f) ^ power := by
  classical
  let cutoff (p : ℕ) := (preparedExceptionalModulus_pays Cnonnegative p).choose
  let K (p : ℕ) := max 1 (C * cutoff p * (1 + cutoff p) ^ p)
  have KOne (p : ℕ) : 1 ≤ K p := le_max_left _ _
  let E (p : ℕ) : VanishingModulus := {
    value := fun u => K p * preparedExceptionalModulus.value u
    nonnegative := fun u => mul_nonneg (zero_le_one.trans (KOne p)) (preparedExceptionalModulus.nonnegative u)
    tends_zero := by
      simpa only [mul_zero] using preparedExceptionalModulus.tends_zero.const_mul (K p) }
  refine ⟨E, fun p u f one clock => ?_⟩
  have fPositive := zero_lt_one.trans_le one
  have denominator : 0 < (1 + f) ^ p := by positivity
  have original := (preparedExceptionalModulus_pays Cnonnegative p).choose_spec
  rcases le_or_gt (cutoff p) f with above | below
  · have bound := original.2 u f above clock
    refine bound.trans (div_le_div_of_nonneg_right ?_ denominator.le)
    exact mul_le_mul_of_nonneg_right
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (KOne p) (preparedExceptionalModulus.nonnegative u))
      (Real.exp_pos _).le
  · have cutNonnegative : 0 ≤ cutoff p := zero_le_one.trans original.1
    have mass : C * f * (1 + f) ^ p ≤ K p := by
      have growth : C * f * (1 + f) ^ p ≤ C * cutoff p * (1 + cutoff p) ^ p :=
        mul_le_mul (mul_le_mul_of_nonneg_left below.le Cnonnegative)
          (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + f) (add_le_add le_rfl below.le) p)
          (by positivity) (mul_nonneg Cnonnegative cutNonnegative)
      exact growth.trans (le_max_right _ _)
    have EOne : 1 ≤ preparedExceptionalModulus.value u * Real.exp f := by
      change 1 ≤ Real.exp (-(Real.exp u / 2)) * Real.exp f
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith only [clock, one])
    apply (le_div_iff₀ denominator).mpr
    change C * f * (1 + f) ^ p ≤ K p * preparedExceptionalModulus.value u * Real.exp f
    calc
      _ ≤ K p * (preparedExceptionalModulus.value u * Real.exp f) :=
        mass.trans ((le_mul_iff_one_le_right (zero_lt_one.trans_le (KOne p))).mpr EOne)
      _ = _ := (mul_assoc _ _ _).symm

#print axioms preparedExceptional_allPowers

end Hilbert16.CleanRoom
