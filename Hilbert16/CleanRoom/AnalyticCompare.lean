import Hilbert16.CleanRoom.Hadamard
/-! # Comparing a smooth function of two close argument families -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric MeasureTheory
open scoped Topology Interval Nat
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N s : ℕ}

/-- Uniform bounds for finitely many derivatives on a compact set where
the function is smooth. -/
theorem exists_iteratedFDeriv_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ψ : X → Y} {V K : Set X} (hV : IsOpen V)
    (hK : IsCompact K) (sub : K ⊆ V) {n : ℕ} (hψ : ContDiffOn ℝ n ψ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ n, ∀ p ∈ K, ‖iteratedFDeriv ℝ j ψ p‖ ≤ C := by
  have each : ∀ j ∈ Finset.range (n + 1), ∃ C : ℝ, ∀ p ∈ K, ‖iteratedFDeriv ℝ j ψ p‖ ≤ C := by
    intro j hj
    have hj' : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have cont : ContinuousOn (iteratedFDeriv ℝ j ψ) V :=
      ((hψ.continuousOn_iteratedFDerivWithin hj' hV.uniqueDiffOn).congr
        fun p hp => (iteratedFDerivWithin_of_isOpen j hV hp).symm)
    exact hK.exists_bound_of_continuousOn (cont.mono sub)
  choose! C hC using each
  refine ⟨∑ j ∈ Finset.range (n + 1), |C j|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun j hj p hp => ?_⟩
  have mem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact (hC j mem p hp).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) mem))

variable {a : ℕ → Space N} {ρ : ℕ → ℝ} {power order : ℕ}

theorem ball_sub_of_le {x y : Space N} {c c' r : ℝ} (hr : 0 ≤ r) (le : c ≤ c')
    (h : y ∈ ball x (c * r)) : y ∈ ball x (c' * r) :=
  ball_subset_ball (mul_le_mul_of_nonneg_right le hr) h

/-- The Leibniz sum with a growing first factor and a small second one. -/
theorem leibniz_grow_small' {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {v : Space N → X} {u : Space N → Y} {x : Space N}
    {n : ℕ} {ρ K G : ℝ} {A B : ℕ} (hρ : 0 < ρ) (le : B ≤ A)
    (hv : ∀ j ≤ n, ‖iteratedFDeriv ℝ j v x‖ * ρ ^ B ≤ G)
    (hu : ∀ j ≤ n, ‖iteratedFDeriv ℝ j u x‖ ≤ K * ρ ^ A) (hK : 0 ≤ K) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i v x‖ *
      ‖iteratedFDeriv ℝ (n - i) u x‖ ≤ 2 ^ n * (K * G) * ρ ^ (A - B) := by
  have term : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i v x‖ *
      ‖iteratedFDeriv ℝ (n - i) u x‖ ≤ (n.choose i : ℝ) * (K * G * ρ ^ (A - B)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have split : ρ ^ A = ρ ^ (A - B) * ρ ^ B := by rw [← pow_add, Nat.sub_add_cancel le]
    calc ‖iteratedFDeriv ℝ i v x‖ * ‖iteratedFDeriv ℝ (n - i) u x‖
        ≤ ‖iteratedFDeriv ℝ i v x‖ * (K * ρ ^ A) :=
          mul_le_mul_of_nonneg_left (hu _ (Nat.sub_le n i)) (norm_nonneg _)
      _ = K * ρ ^ (A - B) * (‖iteratedFDeriv ℝ i v x‖ * ρ ^ B) := by rw [split]; ring
      _ ≤ K * ρ ^ (A - B) * G :=
          mul_le_mul_of_nonneg_left (hv i hi') (mul_nonneg hK (pow_nonneg hρ.le _))
      _ = K * G * ρ ^ (A - B) := by ring
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (K * G * ρ ^ (A - B)) :=
        Finset.sum_le_sum term
    _ = 2 ^ n * (K * G) * ρ ^ (A - B) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring

end Hilbert16.CleanRoom
