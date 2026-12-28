import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Exponential
/-!
# Weighted Cauchy estimate for the derivative

If `‖f‖ δ^k ≤ A` on an open set where `δ` is a positive, `1`-Lipschitz room
function whose disks stay inside the set, then `‖f'‖ δ^(k+1) ≤ 3 (k+2) A`.
-/

noncomputable section

namespace Hilbert16.OneRateStable

open Metric

/- Proof sketch. Fix `z ∈ V` and put `r = δ z / (k + 2)`. Then `closedBall z r ⊆ ball z (δ z) ⊆ V`,
so `f` is `DiffContOnCl` on `ball z r` (`DifferentiableOn.diffContOnCl_ball`). For `w` on the
sphere, `δ w ≥ δ z - r = δ z (k+1)/(k+2) > 0`, hence `‖f w‖ ≤ A / (δ z (k+1)/(k+2))^k`.
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` gives
`‖f' z‖ δ z^(k+1) ≤ A (k+2) ((k+2)/(k+1))^k`, and
`((k+2)/(k+1))^k ≤ (1 + 1/(k+1))^(k+1) ≤ exp 1 < 3`.
`A ≥ 0` follows from the hypothesis at `z`. -/
/-- Nagumo's weighted derivative estimate on an open set. -/
theorem norm_deriv_mul_room_pow_le {f : ℂ → ℂ} {V : Set ℂ} (hf : DifferentiableOn ℂ f V)
    {δ : ℂ → ℝ} (hpos : ∀ z ∈ V, 0 < δ z) (hball : ∀ z ∈ V, ball z (δ z) ⊆ V)
    (hlip : ∀ z ∈ V, ∀ w ∈ V, δ z - ‖w - z‖ ≤ δ w) {k : ℕ} {A : ℝ}
    (hA : ∀ w ∈ V, ‖f w‖ * δ w ^ k ≤ A) :
    ∀ z ∈ V, ‖deriv f z‖ * δ z ^ (k + 1) ≤ 3 * (k + 2) * A := by
  intro z hz
  let d : ℝ := (k : ℝ) + 2
  let r : ℝ := δ z / d
  let L : ℝ := δ z - r
  have hd : 1 < d := by
    dsimp [d]
    have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
    linarith
  have hr : 0 < r := div_pos (hpos z hz) (by dsimp [d]; positivity)
  have hrlt : r < δ z := by
    dsimp [r]
    exact (div_lt_self (hpos z hz) hd)
  have hL : 0 < L := by
    dsimp [L]
    exact sub_pos.mpr hrlt
  have hclosed : closedBall z r ⊆ V :=
    (Metric.closedBall_subset_ball hrlt).trans (hball z hz)
  have hdiff : DiffContOnCl ℂ f (ball z r) := hf.diffContOnCl_ball hclosed
  have hA_nonneg : 0 ≤ A := by
    have hnonneg : 0 ≤ ‖f z‖ * δ z ^ k :=
      mul_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt (hpos z hz)) _)
    exact hnonneg.trans (hA z hz)
  have hL_eq : L = δ z * (((k : ℝ) + 1) / d) := by
    dsimp [L, r, d]
    field_simp
    ring
  have hr_eq : r = δ z / d := rfl
  have hC : ∀ w ∈ sphere z r, ‖f w‖ ≤ A / L ^ k := by
    intro w hw
    have hwV : w ∈ V := hclosed (sphere_subset_closedBall hw)
    have hdist : ‖w - z‖ = r := by
      simpa [mem_sphere_iff_norm] using hw
    have hroom : L ≤ δ w := by
      dsimp [L]
      rw [← hdist]
      exact hlip z hz w hwV
    have hpow : L ^ k ≤ δ w ^ k := pow_le_pow_left₀ (le_of_lt hL) hroom k
    have hprod : ‖f w‖ * L ^ k ≤ A := by
      exact (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans (hA w hwV)
    exact (le_div_iff₀ (pow_pos hL k)).2 hprod
  have hderiv : ‖deriv f z‖ ≤ (A / L ^ k) / r :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff hC
  let q : ℝ := d / ((k : ℝ) + 1)
  have hq_eq : q = 1 + ((k : ℝ) + 1)⁻¹ := by
    dsimp [q, d]
    field_simp
    ring
  have hq : 1 ≤ q := by
    rw [hq_eq]
    have : 0 ≤ ((k : ℝ) + 1)⁻¹ := inv_nonneg.mpr (by positivity)
    linarith
  have hqpow : q ^ k ≤ q ^ (k + 1) :=
    pow_le_pow_right₀ hq (Nat.le_succ k)
  have hqexp : q ^ (k + 1) ≤ Real.exp 1 := by
    rw [hq_eq]
    simpa [Nat.cast_add] using (Real.one_add_inv_pow_le_exp (n := k + 1))
  have hq3 : q ^ k ≤ 3 := by
    exact (calc
      q ^ k ≤ q ^ (k + 1) := hqpow
      _ ≤ Real.exp 1 := hqexp
      _ < 3 := by
        simpa [show (2 + (1 : ℝ)) / (2 - 1) = 3 by norm_num] using
          Real.exp_lt_two_add_div_two_sub (by norm_num : (0 : ℝ) < 1)
            (by norm_num : (1 : ℝ) < 2)).le
  have hscale : (A / L ^ k / r) * δ z ^ (k + 1) = A * (d * q ^ k) := by
    rw [hL_eq, hr_eq]
    dsimp [q, d]
    rw [mul_pow, div_pow]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hbase : ((k : ℝ) + 1) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) =
        (k : ℝ) + 2 := by
      field_simp [ne_of_gt hk1]
    field_simp [ne_of_gt (hpos z hz), ne_of_gt (show (0 : ℝ) < d by dsimp [d]; positivity),
      ne_of_gt (show (0 : ℝ) < (k : ℝ) + 1 by positivity)]
    calc
      _ = A * δ z ^ k * δ z * ((k : ℝ) + 2) ^ k := by rw [pow_succ]; ring
      _ = A * δ z ^ k * δ z *
          (((k : ℝ) + 1) * (((k : ℝ) + 2) / ((k : ℝ) + 1))) ^ k := by
        conv_lhs => rw [← hbase]
      _ = A * δ z ^ k * ((k : ℝ) + 1) ^ k * δ z * (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ k := by
        conv_lhs => rw [mul_pow]
        ring
  calc
    ‖deriv f z‖ * δ z ^ (k + 1) ≤ (A / L ^ k / r) * δ z ^ (k + 1) :=
      mul_le_mul_of_nonneg_right hderiv (pow_nonneg (le_of_lt (hpos z hz)) _)
    _ = A * (d * q ^ k) := hscale
    _ ≤ A * (d * 3) := by
      calc
        A * (d * q ^ k) = (A * d) * q ^ k := by ring
        _ ≤ (A * d) * 3 := mul_le_mul_of_nonneg_left hq3 (by positivity)
        _ = A * (d * 3) := by ring
    _ = 3 * (k + 2) * A := by
      dsimp [d]
      ring

end Hilbert16.OneRateStable
