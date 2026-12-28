import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
/-! # Monotonicity and the triangle inequality for power-ball comparisons -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CloseOn

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N p : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power order accuracy : ℕ}
  {admitted : ℕ → Set (Space N)} {f g h : ℕ → Space N → Space p}

/-- A smaller power ball, when the scale is eventually at most one. -/
theorem of_power_le (close : CloseOn a ρ power order accuracy admitted f g) {power' : ℕ}
    (le : power ≤ power') (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    CloseOn a ρ power' order accuracy admitted f g := by
  obtain ⟨c, K, hc, hK, ev⟩ := close
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [ev, unit] with i hi hu x hx
  exact hi x (ball_subset_ball
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1 hu.2 le) hc.le) hx)

/-- A lower accuracy, when the scale is eventually at most one. -/
theorem of_accuracy_le (close : CloseOn a ρ power order accuracy admitted f g) {accuracy' : ℕ}
    (le : accuracy' ≤ accuracy) (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    CloseOn a ρ power order accuracy' admitted f g := by
  obtain ⟨c, K, hc, hK, ev⟩ := close
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [ev, unit] with i hi hu x hx
  refine ⟨(hi x hx).1, fun j hj => ((hi x hx).2 j hj).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1 hu.2 le) hK.le

theorem of_order_le (close : CloseOn a ρ power order accuracy admitted f g) {order' : ℕ}
    (le : order' ≤ order) : CloseOn a ρ power order' accuracy admitted f g := by
  obtain ⟨c, K, hc, hK, ev⟩ := close
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [ev] with i hi x hx
  exact ⟨(hi x hx).1, fun j hj => (hi x hx).2 j (hj.trans le)⟩

theorem of_admitted (close : CloseOn a ρ power order accuracy admitted f g)
    {admitted' : ℕ → Set (Space N)} (sub : ∀ i, admitted i ⊆ admitted' i) :
    CloseOn a ρ power order accuracy admitted' f g := by
  obtain ⟨c, K, hc, hK, ev⟩ := close
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [ev] with i hi x hx
  exact ⟨sub i (hi x hx).1, (hi x hx).2⟩

theorem symm (close : CloseOn a ρ power order accuracy admitted f g) :
    CloseOn a ρ power order accuracy admitted g f := by
  obtain ⟨c, K, hc, hK, ev⟩ := close
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [ev] with i hi x hx
  refine ⟨(hi x hx).1, fun j hj => ?_⟩
  have flip : (fun z => g i z - f i z) = -(fun z => f i z - g i z) := by
    funext z
    simp
  rw [flip, iteratedFDeriv_neg_apply, norm_neg]
  exact (hi x hx).2 j hj

/-- Two comparisons on the same power balls combine, with the sum of
their constants, when both differences are smooth enough there.
Source: `05-elimination.tex:319–332,425–435` (the replay induction). -/
theorem trans (first : CloseOn a ρ power order accuracy admitted f g)
    (second : CloseOn a ρ power order accuracy admitted g h)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i)
    (smooth : ∀ᶠ i in atTop, ∀ x : Space N, ContDiffAt ℝ order (fun z => f i z - g i z) x ∧
      ContDiffAt ℝ order (fun z => g i z - h i z) x) :
    CloseOn a ρ power order accuracy admitted f h := by
  obtain ⟨c₁, K₁, hc₁, hK₁, ev₁⟩ := first
  obtain ⟨c₂, K₂, hc₂, hK₂, ev₂⟩ := second
  refine ⟨min c₁ c₂, K₁ + K₂, lt_min hc₁ hc₂, add_pos hK₁ hK₂, ?_⟩
  filter_upwards [ev₁, ev₂, nonneg, smooth] with i h₁ h₂ hρ hs x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  have in₁ : x ∈ ball (a i) (c₁ * ρ i ^ power) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) scale) hx
  have in₂ : x ∈ ball (a i) (c₂ * ρ i ^ power) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_right _ _) scale) hx
  refine ⟨(h₁ x in₁).1, fun j hj => ?_⟩
  have split : (fun z => f i z - h i z) =
      (fun z => f i z - g i z) + (fun z => g i z - h i z) := by
    funext z
    simp
  have sf : ContDiffAt ℝ j (fun z => f i z - g i z) x := (hs x).1.of_le (by exact_mod_cast hj)
  have sg : ContDiffAt ℝ j (fun z => g i z - h i z) x := (hs x).2.of_le (by exact_mod_cast hj)
  rw [split, iteratedFDeriv_add_apply sf sg, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((h₁ x in₁).2 j hj) ((h₂ x in₂).2 j hj))

#print axioms Hilbert16.CleanRoom.CloseOn.of_power_le
#print axioms Hilbert16.CleanRoom.CloseOn.of_accuracy_le
#print axioms Hilbert16.CleanRoom.CloseOn.of_order_le
#print axioms Hilbert16.CleanRoom.CloseOn.of_admitted
#print axioms Hilbert16.CleanRoom.CloseOn.symm
#print axioms Hilbert16.CleanRoom.CloseOn.trans

end Hilbert16.CleanRoom.CloseOn
