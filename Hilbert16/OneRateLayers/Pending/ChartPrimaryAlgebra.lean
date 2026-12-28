import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-!
# A primary combination keeps half of its leading real part
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

/- Proof sketch. `Complex.re_sum` and `Complex.re_ofReal_mul` give `Re ∑ c_l Z_l = ∑ c_l Re Z_l`. Split the sum at `i` (`Finset.sum_eq_add_sum_diff_singleton` or `Finset.add_sum_erase`); terms with `l < i` vanish by `hlow`. Put `S := ∑ l', |if l' = i then 0 else c l' / c i|`. If `S = 0`, every `c l` with `l ≠ i` is zero (`Finset.sum_eq_zero_iff_of_nonneg`), so the sum is `c i * Re Z_i ≥ c i / 2 * Re Z_i` by `hi`. If `S > 0`, for `l > i`: `c l * Re Z_l ≥ -|c l| * |Re Z_l| = -c i * |c l / c i| * |Re Z_l| ≥ -c i * |c l / c i| * Re Z_i / (2 S)` by `hl`; summing over `l ≠ i` (terms `l < i` are zero, each `|c l/c i|` is the `l`-th summand of `S`) gives `∑_{l ≠ i} c l Re Z_l ≥ -c i * Re Z_i / 2`. -/
/-- If every later real part is small against the leading one, relative to the coefficient ratios, a primary combination with positive leading coefficient keeps half of its leading real part. -/
theorem primary_dominance_of_ratio {m : ℕ} (c : Space m) (i : Fin m) (hci : 0 < c i)
    (hlow : ∀ l, l < i → c l = 0) (Z : Fin m → ℂ) (hi : 0 ≤ (Z i).re)
    (hl : ∀ l, i < l →
      2 * (∑ l', |if l' = i then 0 else c l' / c i|) * |(Z l).re| ≤ (Z i).re) :
    c i / 2 * (Z i).re ≤ (∑ l, (c l : ℂ) * Z l).re := by
  have hre : (∑ l, (c l : ℂ) * Z l).re = ∑ l, c l * (Z l).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun l _ => Complex.re_ofReal_mul _ _
  rw [hre, ← Finset.add_sum_erase Finset.univ (fun l => c l * (Z l).re) (Finset.mem_univ i)]
  have hne : c i ≠ 0 := hci.ne'
  -- the weight sum; its `i`-th term vanishes
  have hsumw : ∑ l ∈ Finset.univ.erase i, |if l = i then (0:ℝ) else c l / c i|
      = ∑ l', |if l' = i then (0:ℝ) else c l' / c i| :=
    Finset.sum_erase _ (by simp)
  have hS0 : 0 ≤ ∑ l', |if l' = i then (0:ℝ) else c l' / c i| :=
    Finset.sum_nonneg fun l _ => abs_nonneg _
  rcases hS0.eq_or_lt with hS | hS
  · -- the weight sum is zero: every `c l` with `l ≠ i` vanishes
    have hc0 : ∀ l ∈ Finset.univ.erase i, c l = 0 := by
      intro l hmem
      have hli : l ≠ i := Finset.ne_of_mem_erase hmem
      have hle := Finset.single_le_sum
        (f := fun l' => |if l' = i then (0:ℝ) else c l' / c i|)
        (fun l' _ => abs_nonneg _) (Finset.mem_univ l)
      have h0 : |if l = i then (0:ℝ) else c l / c i| = 0 :=
        le_antisymm (hle.trans_eq hS.symm) (abs_nonneg _)
      rw [if_neg hli, abs_eq_zero, div_eq_zero_iff] at h0
      exact h0.resolve_right hne
    have hzero : ∑ l ∈ Finset.univ.erase i, c l * (Z l).re = 0 :=
      Finset.sum_eq_zero fun l hmem => by rw [hc0 l hmem, zero_mul]
    rw [hzero]
    nlinarith [mul_nonneg hci.le hi]
  · -- the weight sum is positive: bound each later term, then sum
    have hpt : ∀ l ∈ Finset.univ.erase i,
        -(c i * |if l = i then (0:ℝ) else c l / c i|) * (Z i).re
          ≤ c l * (Z l).re * (2 * ∑ l', |if l' = i then (0:ℝ) else c l' / c i|) := by
      intro l hmem
      have hli : l ≠ i := Finset.ne_of_mem_erase hmem
      rw [if_neg hli]
      rcases lt_or_gt_of_ne hli with hlt | hgt
      · simp [hlow l hlt]
      · have hb := hl l hgt
        have habs : |c l| = c i * |c l / c i| := by
          rw [abs_div, abs_of_pos hci]
          field_simp
        have h1 : -(|c l| * |(Z l).re|) ≤ c l * (Z l).re := by
          have := neg_abs_le (c l * (Z l).re)
          rwa [abs_mul] at this
        have hS2 : 0 ≤ 2 * ∑ l', |if l' = i then (0:ℝ) else c l' / c i| := by
          linarith
        have h3 := mul_le_mul_of_nonneg_right h1 hS2
        have h4 := mul_le_mul_of_nonneg_left hb (abs_nonneg (c l))
        rw [← habs]
        linarith [h3, h4]
    have hsum := Finset.sum_le_sum hpt
    have hL : ∑ l ∈ Finset.univ.erase i, -(c i * |if l = i then (0:ℝ) else c l / c i|) * (Z i).re
        = -(c i * (Z i).re) * ∑ l', |if l' = i then (0:ℝ) else c l' / c i| := by
      rw [← hsumw, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hL, ← Finset.sum_mul] at hsum
    have h5 : -(c i * (Z i).re) * (∑ l', |if l' = i then (0:ℝ) else c l' / c i|)
        ≤ (2 * ∑ l ∈ Finset.univ.erase i, c l * (Z l).re)
          * (∑ l', |if l' = i then (0:ℝ) else c l' / c i|) := by
      linarith [hsum]
    have h6 := le_of_mul_le_mul_right h5 hS
    linarith [h6]

end Hilbert16.OneRateLayers
