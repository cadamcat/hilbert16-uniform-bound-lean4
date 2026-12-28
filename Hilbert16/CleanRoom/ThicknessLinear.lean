import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.ThicknessEstimate
/-! # The inverse estimate of the full thickness derivative

Measure the lower and transverse components separately. The
comparison error is absorbed once its exponent exceeds the
sum of the lower inverse loss and the thickness exponent.
Source: `05-elimination.tex:319–352,378–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N M K : ℕ}

theorem thickness_linear_bound {w s A B C δ : ℝ} (f : Space N →L[ℝ] Space N)
    (g : Space M →L[ℝ] Space M) (read : Space N →L[ℝ] Space K)
    (drop : Space N → Space M) (parameter : Space N → ℝ)
    (hw : 0 < w) (wle : w ≤ 1) (hs : 0 < s) (sle : s ≤ 1)
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 ≤ δ)
    (inverse : g.IsInvertible) (bound : ‖g.inverse‖ ≤ A * w⁻¹)
    (split : ∀ x, ‖x‖ ≤ max ‖drop x‖ |parameter x|)
    (lower : ∀ x, ‖g (drop x)‖ ≤ ‖f x‖ + δ * ‖x‖)
    (records : ∀ x, ‖read x‖ ≤ ‖f x‖ + B * ‖drop x‖ + δ * ‖x‖)
    (transverse : ∀ x, s * |parameter x| ≤ C * (‖f x‖ + ‖read x‖))
    (small : thicknessLossConstant A B C * δ ≤ w * s / 2) :
    f.IsInvertible ∧ ‖f.inverse‖ ≤ (2 * thicknessLossConstant A B C) * (w * s)⁻¹ := by
  refine inverse_of_lower_bound f (by unfold thicknessLossConstant; positivity) (fun x => ?_)
  refine thickness_tangent_bound hw wle hs sle hB hC (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hd (split x) ?_ (records x) (transverse x) small
  have inv := g.inverse.le_opNorm (g (drop x))
  rw [inverse.inverse_apply_self] at inv
  calc w * ‖drop x‖ ≤ w * (A * w⁻¹ * (‖f x‖ + δ * ‖x‖)) :=
        mul_le_mul_of_nonneg_left (inv.trans
          (mul_le_mul bound (lower x) (norm_nonneg _) (by positivity))) hw.le
    _ = _ := by field_simp

theorem thickness_error_small {ρ : ℕ → ℝ} {a p t : ℕ} (depth : a + p < t)
    (lim : Tendsto ρ atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < ρ i)
    (D K : ℝ) :
    ∀ᶠ i in atTop, D * (K * ρ i ^ t) ≤ ρ i ^ a * ρ i ^ p / 2 := by
  have vanish : Tendsto (fun i => (D * K) * ρ i ^ (t - (a + p))) atTop (𝓝 0) := by
    simpa only [zero_pow (show t - (a + p) ≠ 0 by omega), mul_zero] using
      (lim.pow (t - (a + p))).const_mul (D * K)
  filter_upwards [pos, vanish.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with i hi small
  have step := mul_le_mul_of_nonneg_right (le_of_lt small) (pow_nonneg hi.le (a + p))
  rw [mul_assoc (D * K), ← pow_add, Nat.sub_add_cancel depth.le] at step
  rw [← mul_assoc, ← pow_add]
  exact step.trans_eq (by ring)

#print axioms thickness_linear_bound
#print axioms thickness_error_small

end Hilbert16.CleanRoom
