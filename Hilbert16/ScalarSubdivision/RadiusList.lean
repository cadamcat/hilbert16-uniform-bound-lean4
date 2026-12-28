import Mathlib.Data.Finset.Prod
import Hilbert16.ScalarSubdivision.PoleGeometry
/-! # The complete pole and numerator-balance radius list -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

def poleRadiusSet {q : ℕ} (pole : Fin q → ℂ) : Finset ℝ := by
  classical
  exact (Finset.univ.filter (fun j => pole j ≠ 0)).image (fun j => ‖pole j‖)

def balancePairs {N : ℕ} (coefficient : Fin (N + 1) → ℝ) :
    Finset (Fin (N + 1) × Fin (N + 1)) := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter (fun lr => lr.1 < lr.2)).filter
    (fun lr => coefficient lr.1 ≠ 0 ∧ coefficient lr.2 ≠ 0)

def balanceExponent {N : ℕ} (lr : Fin (N + 1) × Fin (N + 1)) : ℚ :=
  1 / ((lr.2.val : ℚ) - (lr.1.val : ℚ))

def balanceRadius {N : ℕ} (coefficient : Fin (N + 1) → ℝ)
    (lr : Fin (N + 1) × Fin (N + 1)) : ℝ :=
  Real.rpow |coefficient lr.1 / coefficient lr.2| (balanceExponent lr : ℝ)

def balanceRadiusSet {N : ℕ} (coefficient : Fin (N + 1) → ℝ) : Finset ℝ := by
  classical
  exact (balancePairs coefficient).image (balanceRadius coefficient)

/-- The list retains every nonzero pole modulus, even when the numerator has
no pair of nonzero coefficients. Source: 09-subdivision.tex:174–204. -/
def completeRadiusSet {q N : ℕ} (pole : Fin q → ℂ)
    (coefficient : Fin (N + 1) → ℝ) : Finset ℝ := by
  classical
  exact poleRadiusSet pole ∪ balanceRadiusSet coefficient

theorem poleRadiusSet_card_le {q : ℕ} (pole : Fin q → ℂ) :
    (poleRadiusSet pole).card ≤ q := by
  classical
  exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_eq (by simp)

theorem balanceRadiusSet_card_le {N : ℕ} (coefficient : Fin (N + 1) → ℝ) :
    (balanceRadiusSet coefficient).card ≤ N * (N + 1) / 2 := by
  classical
  have hcount : ((Finset.univ ×ˢ Finset.univ).filter
      (fun lr : Fin (N + 1) × Fin (N + 1) => lr.1 < lr.2)).card = N * (N + 1) / 2 := by
    rw [Finset.card_product_filter_lt]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel]
    rw [Nat.mul_comm]
  exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_eq hcount

theorem completeRadiusSet_card_le {q N : ℕ} (pole : Fin q → ℂ)
    (coefficient : Fin (N + 1) → ℝ) :
    (completeRadiusSet pole coefficient).card ≤ q + N * (N + 1) / 2 := by
  classical
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (poleRadiusSet_card_le pole) (balanceRadiusSet_card_le coefficient))

theorem poleRadius_mem_complete {q N : ℕ} (pole : Fin q → ℂ)
    (coefficient : Fin (N + 1) → ℝ) (j : Fin q) (hj : pole j ≠ 0) :
    ‖pole j‖ ∈ completeRadiusSet pole coefficient := by
  classical
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩

theorem balanceRadius_mem_complete {q N : ℕ} (pole : Fin q → ℂ)
    (coefficient : Fin (N + 1) → ℝ) (l r : Fin (N + 1))
    (hlr : l < r) (hl : coefficient l ≠ 0) (hr : coefficient r ≠ 0) :
    balanceRadius coefficient (l, r) ∈ completeRadiusSet pole coefficient := by
  classical
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨(l, r), ?_, rfl⟩
  simp [balancePairs, hlr, hl, hr]

theorem balanceExponent_positive {N : ℕ} (l r : Fin (N + 1)) (hlr : l < r) :
    0 < balanceExponent (l, r) := by
  apply one_div_pos.mpr
  apply sub_pos.mpr
  exact_mod_cast hlr

theorem completeRadiusSet_positive {q N : ℕ} (pole : Fin q → ℂ)
    (coefficient : Fin (N + 1) → ℝ) {ρ : ℝ}
    (hρ : ρ ∈ completeRadiusSet pole coefficient) : 0 < ρ := by
  classical
  rcases Finset.mem_union.mp hρ with h | h
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact norm_pos_iff.mpr (Finset.mem_filter.mp hj).2
  · obtain ⟨lr, hlr, rfl⟩ := Finset.mem_image.mp h
    have hcoeff := (Finset.mem_filter.mp hlr).2
    exact Real.rpow_pos_of_pos (abs_pos.mpr (div_ne_zero hcoeff.1 hcoeff.2)) _

#print axioms completeRadiusSet_card_le
#print axioms completeRadiusSet_positive

theorem balanceRadius_pow {N : ℕ} (coefficient : Fin (N + 1) → ℝ)
    (l r : Fin (N + 1)) (hlr : l < r) :
    balanceRadius coefficient (l, r) ^ (r.val - l.val) = |coefficient l / coefficient r| := by
  have he : (balanceExponent (l, r) : ℝ) = ((r.val - l.val : ℕ) : ℝ)⁻¹ := by
    simp only [balanceExponent, one_div, Rat.cast_inv, Rat.cast_sub,
      Rat.cast_natCast, Nat.cast_sub (Nat.le_of_lt hlr)]
  unfold balanceRadius
  rw [he]
  exact Real.rpow_inv_natCast_pow (abs_nonneg _) (Nat.ne_of_gt (Nat.sub_pos_of_lt hlr))

theorem balanceRadius_terms_equal {N : ℕ} (coefficient : Fin (N + 1) → ℝ)
    (l r : Fin (N + 1)) (hlr : l < r) (hr : coefficient r ≠ 0) :
    |coefficient l| * balanceRadius coefficient (l, r) ^ l.val =
      |coefficient r| * balanceRadius coefficient (l, r) ^ r.val := by
  have hrabs : |coefficient r| ≠ 0 := abs_ne_zero.mpr hr
  symm
  calc
    |coefficient r| * balanceRadius coefficient (l, r) ^ r.val =
        |coefficient r| * (balanceRadius coefficient (l, r) ^ l.val *
          balanceRadius coefficient (l, r) ^ (r.val - l.val)) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlr)]
    _ = |coefficient r| * (balanceRadius coefficient (l, r) ^ l.val *
        (|coefficient l| / |coefficient r|)) := by rw [balanceRadius_pow coefficient l r hlr, abs_div]
    _ = |coefficient l| * balanceRadius coefficient (l, r) ^ l.val := by
      field_simp
      <;> ring

#print axioms balanceRadius_pow
#print axioms balanceRadius_terms_equal

end Hilbert16.ScalarSubdivision
