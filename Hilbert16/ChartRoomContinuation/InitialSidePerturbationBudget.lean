import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Exponential separation absorbs a fixed side buffer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter
open scoped Topology

/-- An absolute error controlled by the exponential of half the owning
logarithm is smaller than any fixed inverse-polynomial fraction of
the owning scale, beyond one reference floor.
Source: `02-flags.tex:409–424,626–633`. -/
theorem initialSide_half_exponential_budget_exists
    {C D η : ℝ} (nonnegative : 0 ≤ D) (accuracy : 0 < η) (n : ℕ) :
    ∃ floor : ℝ, ∀ f : ℝ, floor ≤ f →
      C * Real.exp (f / 2 + 1) + D < η * Real.exp f / (1 + f) ^ n := by
  let L := (C + D) * Real.exp (3 / 2)
  have changeAtTop : Tendsto (fun f : ℝ => 1 + f) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_id
  have limit : Tendsto
      (fun f : ℝ => L * ((1 + f) ^ (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 + f)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (1 / 2) (by norm_num)).comp
        changeAtTop).const_mul L
  obtain ⟨floor, bound⟩ := eventually_atTop.mp (limit.eventually (gt_mem_nhds accuracy))
  refine ⟨max 1 floor, ?_⟩
  intro f after
  have large : 1 ≤ f := (le_max_left _ _).trans after
  have denominator : 0 < (1 + f) ^ n := pow_pos (by linarith only [large]) _
  have small := bound f ((le_max_right _ _).trans after)
  change L * ((1 + f) ^ (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 + f))) < η at small
  rw [Real.rpow_natCast] at small
  have identity :
      L * ((1 + f) ^ n * Real.exp (-(1 / 2 : ℝ) * (1 + f))) =
        (C + D) * Real.exp (f / 2 + 1) * (1 + f) ^ n / Real.exp f := by
    calc
      _ = (C + D) * (1 + f) ^ n * Real.exp (3 / 2 - (1 / 2 : ℝ) * (1 + f)) := by
        dsimp only [L]
        rw [sub_eq_add_neg, ← neg_mul, Real.exp_add]
        ring
      _ = (C + D) * (1 + f) ^ n * Real.exp (f / 2 + 1 - f) := by
        rw [show (3 / 2 : ℝ) - (1 / 2 : ℝ) * (1 + f) = f / 2 + 1 - f by ring]
      _ = _ := by rw [Real.exp_sub]; ring
  rw [identity, div_lt_iff₀ (Real.exp_pos _)] at small
  have expOne : 1 ≤ Real.exp (f / 2 + 1) := calc
    (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [large])
  have paid : C * Real.exp (f / 2 + 1) + D ≤ (C + D) * Real.exp (f / 2 + 1) := by
    have := mul_le_mul_of_nonneg_left expOne nonnegative
    linarith
  exact paid.trans_lt ((lt_div_iff₀ denominator).mpr small)

#print axioms initialSide_half_exponential_budget_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
