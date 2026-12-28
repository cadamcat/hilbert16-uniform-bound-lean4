import Mathlib.Topology.Order.IntermediateValue
import Hilbert16.Rotation.AnalyticRoots
/-!
# Simple zeros under a small level perturbation
-/

noncomputable section

namespace Hilbert16.Rotation

open Set
open scoped Topology

/-- Two positive products with one common nonzero factor have positive product of the other
factors. -/
theorem mul_pos_transpose {a b c : ℝ} (hab : 0 < a * b) (hcb : 0 < c * b) :
    0 < a * c := by
  have hb : b ≠ 0 := by
    intro h
    rw [h] at hab
    norm_num at hab
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hprod : 0 < (a * c) * b ^ 2 := by
    calc
      0 < (a * b) * (c * b) := mul_pos hab hcb
      _ = (a * c) * b ^ 2 := by ring
  exact (mul_pos_iff_of_pos_right hb2).mp hprod

/-- Opposite endpoint signs give one simple solution for every sufficiently small nonzero level.
When the endpoint signs agree, a level with that sign gives one simple solution on each side of
the central zero. -/
theorem small_level_simple_roots {f : ℝ → ℝ} {m : ℕ} {q : ℝ}
    (hq : 0 < q) (hcont : ContinuousOn f (Icc (-q) q)) (hzero : f 0 = 0)
    (hleft : f (-q) ≠ 0) (hright : f q ≠ 0)
    (hodd : Odd m → f (-q) * f q < 0)
    (hderiv : ∀ r ∈ Icc (-q) q, r ≠ 0 → deriv f r ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ μ : ℝ, μ ≠ 0 → |μ| < η →
      (Odd m → ∃ r, -q < r ∧ r < q ∧ f r = μ ∧ deriv f r ≠ 0) ∧
      (Even m → 0 < μ * f q → 0 < μ * f (-q) →
        ∃ r₁ r₂, -q < r₁ ∧ r₁ < 0 ∧ 0 < r₂ ∧ r₂ < q ∧
          f r₁ = μ ∧ f r₂ = μ ∧ deriv f r₁ ≠ 0 ∧ deriv f r₂ ≠ 0) := by
  refine ⟨min |f (-q)| |f q|, lt_min (abs_pos.mpr hleft) (abs_pos.mpr hright), ?_⟩
  intro μ hμ hμsmall
  have hsmallLeft : |μ| < |f (-q)| := hμsmall.trans_le (min_le_left _ _)
  have hsmallRight : |μ| < |f q| := hμsmall.trans_le (min_le_right _ _)
  have hcontWhole : ContinuousOn f (uIcc (-q) q) := by
    rw [uIcc_of_le (by linarith : -q ≤ q)]
    exact hcont
  have hcontRight : ContinuousOn f (uIcc 0 q) := by
    rw [uIcc_of_le hq.le]
    exact hcont.mono (Icc_subset_Icc (by linarith) le_rfl)
  have hcontLeft : ContinuousOn f (uIcc (-q) 0) := by
    rw [uIcc_of_le (by linarith : -q ≤ 0)]
    exact hcont.mono (Icc_subset_Icc le_rfl (by linarith))
  have hrootBounds {r : ℝ} (hr : r ∈ Icc (-q) q) (hfr : f r = μ) :
      -q < r ∧ r < q := by
    have hrne : r ≠ 0 := by
      intro hr0
      apply hμ
      calc
        μ = f r := hfr.symm
        _ = f 0 := by rw [hr0]
        _ = 0 := hzero
    constructor
    · by_contra hn
      have heq : r = -q := le_antisymm (le_of_not_gt hn) hr.1
      have hval : f (-q) = μ := by simpa [heq] using hfr
      have habs : |f (-q)| = |μ| := congrArg abs hval
      linarith
    · by_contra hn
      have heq : r = q := le_antisymm hr.2 (le_of_not_gt hn)
      have hval : f q = μ := by simpa [heq] using hfr
      have habs : |f q| = |μ| := congrArg abs hval
      linarith
  constructor
  · intro hmOdd
    have hbetween : μ ∈ uIcc (f (-q)) (f q) := by
      rw [Set.mem_uIcc]
      rcases mul_neg_iff.mp (hodd hmOdd) with ⟨hLpos, hRneg⟩ | ⟨hLneg, hRpos⟩
      · right
        constructor
        · have hRμ : f q < μ := by
            rw [abs_of_neg hRneg] at hsmallRight
            calc
              f q < -|μ| := by linarith
              _ ≤ μ := neg_abs_le μ
          exact le_of_lt hRμ
        · have hμL : μ < f (-q) := by
            rw [abs_of_pos hLpos] at hsmallLeft
            exact (le_abs_self μ).trans_lt hsmallLeft
          exact le_of_lt hμL
      · left
        constructor
        · have hLμ : f (-q) < μ := by
            rw [abs_of_neg hLneg] at hsmallLeft
            calc
              f (-q) < -|μ| := by linarith
              _ ≤ μ := neg_abs_le μ
          exact le_of_lt hLμ
        · have hμR : μ < f q := by
            rw [abs_of_pos hRpos] at hsmallRight
            exact (le_abs_self μ).trans_lt hsmallRight
          exact le_of_lt hμR
    obtain ⟨r, hrU, hfr⟩ := (intermediate_value_uIcc hcontWhole) hbetween
    have hr : r ∈ Icc (-q) q := by
      rw [← uIcc_of_le (by linarith : -q ≤ q)]
      exact hrU
    obtain ⟨hrL, hrR⟩ := hrootBounds hr hfr
    have hrne : r ≠ 0 := by
      intro hr0
      apply hμ
      calc
        μ = f r := hfr.symm
        _ = f 0 := by rw [hr0]
        _ = 0 := hzero
    exact ⟨r, hrL, hrR, hfr, hderiv r hr hrne⟩
  · intro hmEven hμRight hμLeft
    have hbetweenRight : μ ∈ uIcc 0 (f q) := by
      rcases mul_pos_iff.mp hμRight with ⟨hμpos, hqpos⟩ | ⟨hμneg, hqneg⟩
      · have hμq : μ < f q := by
          rw [abs_of_pos hμpos, abs_of_pos hqpos] at hsmallRight
          exact hsmallRight
        exact mem_uIcc_of_le (le_of_lt hμpos) (le_of_lt hμq)
      · have hqμ : f q < μ := by
          rw [abs_of_neg hμneg, abs_of_neg hqneg] at hsmallRight
          linarith
        exact mem_uIcc_of_ge (le_of_lt hqμ) (le_of_lt hμneg)
    have hbetweenRight' : μ ∈ uIcc (f 0) (f q) := by
      rw [hzero]
      exact hbetweenRight
    obtain ⟨r₂, hr₂U, hfr₂⟩ := (intermediate_value_uIcc hcontRight) hbetweenRight'
    have hr₂ : r₂ ∈ Icc 0 q := by
      rw [uIcc_of_le hq.le] at hr₂U
      exact hr₂U
    have hr₂ne : r₂ ≠ 0 := by
      intro hr0
      apply hμ
      calc
        μ = f r₂ := hfr₂.symm
        _ = f 0 := by rw [hr0]
        _ = 0 := hzero
    have hr₂lt : r₂ < q := by
      by_contra hn
      have heq : r₂ = q := le_antisymm hr₂.2 (le_of_not_gt hn)
      have hval : f q = μ := by simpa [heq] using hfr₂
      have habs : |f q| = |μ| := congrArg abs hval
      linarith
    have hr₂pos : 0 < r₂ := lt_of_le_of_ne hr₂.1 (Ne.symm hr₂ne)
    have hbetweenLeft : μ ∈ uIcc (f (-q)) 0 := by
      rcases mul_pos_iff.mp hμLeft with ⟨hμpos, hLpos⟩ | ⟨hμneg, hLneg⟩
      · have hμL : μ < f (-q) := by
          rw [abs_of_pos hμpos, abs_of_pos hLpos] at hsmallLeft
          exact hsmallLeft
        exact mem_uIcc_of_ge (le_of_lt hμpos) (le_of_lt hμL)
      · have hLμ : f (-q) < μ := by
          rw [abs_of_neg hμneg, abs_of_neg hLneg] at hsmallLeft
          linarith
        exact mem_uIcc_of_le (le_of_lt hLμ) (le_of_lt hμneg)
    have hbetweenLeft' : μ ∈ uIcc (f (-q)) (f 0) := by
      rw [hzero]
      exact hbetweenLeft
    obtain ⟨r₁, hr₁U, hfr₁⟩ := (intermediate_value_uIcc hcontLeft) hbetweenLeft'
    have hr₁ : r₁ ∈ Icc (-q) 0 := by
      rw [uIcc_of_le (by linarith : -q ≤ 0)] at hr₁U
      exact hr₁U
    have hr₁ne : r₁ ≠ 0 := by
      intro hr0
      apply hμ
      calc
        μ = f r₁ := hfr₁.symm
        _ = f 0 := by rw [hr0]
        _ = 0 := hzero
    have hr₁gt : -q < r₁ := by
      by_contra hn
      have heq : r₁ = -q := le_antisymm (le_of_not_gt hn) hr₁.1
      have hval : f (-q) = μ := by simpa [heq] using hfr₁
      have habs : |f (-q)| = |μ| := congrArg abs hval
      linarith
    have hr₁neg : r₁ < 0 := lt_of_le_of_ne hr₁.2 hr₁ne
    have hr₁all : r₁ ∈ Icc (-q) q := ⟨hr₁.1, by linarith [hr₁.2]⟩
    have hr₂all : r₂ ∈ Icc (-q) q := ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩
    exact ⟨r₁, r₂, hr₁gt, hr₁neg, hr₂pos, hr₂lt, hfr₁, hfr₂,
      hderiv r₁ hr₁all hr₁ne, hderiv r₂ hr₂all hr₂ne⟩

end Hilbert16.Rotation
