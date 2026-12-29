import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
/-! # Scalar comparisons and growth on power balls -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N : ℕ}

/-- The Leibniz bound on an open set, for functions smooth there. -/
theorem norm_iteratedFDeriv_mul_le_of_isOpen {f g : Space N → ℝ} {s : Set (Space N)}
    (hs : IsOpen s) {n : ℕ} (hf : ∀ x ∈ s, ContDiffAt ℝ n f x) (hg : ∀ x ∈ s, ContDiffAt ℝ n g x)
    {x : Space N} (hx : x ∈ s) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have h := norm_iteratedFDerivWithin_mul_le (N := n) (fun y hy => (hf y hy).contDiffWithinAt)
    (fun y hy => (hg y hy).contDiffWithinAt) hs.uniqueDiffOn hx le_rfl
  have eq : ∀ (j : ℕ) (h : Space N → ℝ), iteratedFDerivWithin ℝ j h s x = iteratedFDeriv ℝ j h x :=
    fun j h => iteratedFDerivWithin_of_isOpen j hs hx
  simpa only [eq] using h

/-- One Leibniz sum with a small factor and a growing factor. -/
theorem leibniz_small_grow {u v : Space N → ℝ} {x : Space N} {n : ℕ} {ρ K G : ℝ} {A B : ℕ}
    (hρ : 0 < ρ) (le : B ≤ A) (hu : ∀ j ≤ n, ‖iteratedFDeriv ℝ j u x‖ ≤ K * ρ ^ A)
    (hv : ∀ j ≤ n, ‖iteratedFDeriv ℝ j v x‖ * ρ ^ B ≤ G) (hK : 0 ≤ K) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i u x‖ *
      ‖iteratedFDeriv ℝ (n - i) v x‖ ≤ 2 ^ n * (K * G) * ρ ^ (A - B) := by
  have term : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i u x‖ *
      ‖iteratedFDeriv ℝ (n - i) v x‖ ≤ (n.choose i : ℝ) * (K * G * ρ ^ (A - B)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have split : ρ ^ A = ρ ^ (A - B) * ρ ^ B := by
      rw [← pow_add, Nat.sub_add_cancel le]
    calc ‖iteratedFDeriv ℝ i u x‖ * ‖iteratedFDeriv ℝ (n - i) v x‖
        ≤ K * ρ ^ A * ‖iteratedFDeriv ℝ (n - i) v x‖ :=
          mul_le_mul_of_nonneg_right (hu i hi') (norm_nonneg _)
      _ = K * ρ ^ (A - B) * (‖iteratedFDeriv ℝ (n - i) v x‖ * ρ ^ B) := by rw [split]; ring
      _ ≤ K * ρ ^ (A - B) * G :=
          mul_le_mul_of_nonneg_left (hv _ (Nat.sub_le n i))
            (mul_nonneg hK (pow_nonneg hρ.le _))
      _ = K * G * ρ ^ (A - B) := by ring
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (K * G * ρ ^ (A - B)) :=
        Finset.sum_le_sum term
    _ = 2 ^ n * (K * G) * ρ ^ (A - B) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring

variable {a : ℕ → Space N} {ρ : ℕ → ℝ} {power order : ℕ}

namespace NearOn

end NearOn

namespace GrowOn

end GrowOn

end Hilbert16.CleanRoom
