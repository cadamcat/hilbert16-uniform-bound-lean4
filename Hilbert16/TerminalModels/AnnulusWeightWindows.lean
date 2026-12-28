import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # Clock and state windows from monomial windows

A power of the clock between two positive bounds pins the clock within a
fixed ratio; together with a pinned weighted state this pins the state.
-/

noncomputable section

namespace Hilbert16.TerminalModels

/-- The lower clock bound of a power window. -/
def powWindowLow (lam L H c : ℝ) : ℝ := (if 0 < lam then L / c else H / c) ^ (1 / lam)

theorem pow_window {lam L H c τ : ℝ} (hlam : lam ≠ 0) (hL : 0 < L) (hLH : L ≤ H)
    (hc : 0 < c) (hτ : 0 < τ) (h1 : L < c * τ ^ lam) (h2 : c * τ ^ lam < H) :
    powWindowLow lam L H c ≤ τ ∧ τ ≤ (H / L) ^ (1 / |lam|) * powWindowLow lam L H c := by
  have hH : 0 < H := lt_of_lt_of_le hL hLH
  have hs : 0 < τ ^ lam := Real.rpow_pos_of_pos hτ _
  have hτeq : τ = (τ ^ lam) ^ (1 / lam) := by
    rw [← Real.rpow_mul hτ.le, mul_one_div_cancel hlam, Real.rpow_one]
  have hlo : L / c < τ ^ lam := by rw [div_lt_iff₀ hc]; linarith
  have hhi : τ ^ lam < H / c := by rw [lt_div_iff₀ hc]; linarith
  have hLc : 0 < L / c := by positivity
  have hHc : 0 < H / c := by positivity
  unfold powWindowLow
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · have hnot : ¬ (0 < lam) := not_lt.mpr hneg.le
    rw [if_neg hnot, abs_of_neg hneg]
    have hinv : 1 / lam < 0 := by rw [one_div]; exact inv_lt_zero.mpr hneg
    constructor
    · rw [hτeq]; exact (Real.rpow_le_rpow_of_nonpos hs hhi.le hinv.le)
    · have h3 : (τ ^ lam) ^ (1 / lam) ≤ (L / c) ^ (1 / lam) :=
        Real.rpow_le_rpow_of_nonpos hLc hlo.le hinv.le
      have h4 : (L / c) ^ (1 / lam) = (H / L) ^ (1 / -lam) * (H / c) ^ (1 / lam) := by
        rw [show (1 : ℝ) / -lam = -(1 / lam) by ring, Real.rpow_neg (by positivity),
          ← Real.inv_rpow (by positivity), inv_div, ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp
      rw [hτeq]; linarith
  · rw [if_pos hpos, abs_of_pos hpos]
    have hinv : 0 < 1 / lam := by positivity
    constructor
    · rw [hτeq]; exact Real.rpow_le_rpow hLc.le hlo.le hinv.le
    · have h3 : (τ ^ lam) ^ (1 / lam) ≤ (H / c) ^ (1 / lam) :=
        Real.rpow_le_rpow hs.le hhi.le hinv.le
      have h4 : (H / c) ^ (1 / lam) = (H / L) ^ (1 / lam) * (L / c) ^ (1 / lam) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp
      rw [hτeq]; linarith

theorem powWindowLow_nonneg (lam L H c : ℝ) (hL : 0 ≤ L) (hH : 0 ≤ H) (hc : 0 ≤ c) :
    0 ≤ powWindowLow lam L H c := by
  unfold powWindowLow
  split_ifs <;> exact Real.rpow_nonneg (by positivity) _

/-- A pinned weighted state and a pinned clock pin the state. -/
theorem weight_window {q τ₀ Λ τ z uc : ℝ} (hτ₀ : 0 < τ₀) (hΛ : 1 ≤ Λ) (huc : 0 < uc)
    (hz : 0 < z) (h1 : τ₀ ≤ τ) (h2 : τ ≤ Λ * τ₀) (h3 : uc ≤ z * τ ^ q) (h4 : z * τ ^ q ≤ 2 * uc) :
    uc * τ₀ ^ (-q) * Λ ^ (-|q|) ≤ z ∧
      z ≤ (2 * Λ ^ (2 * |q|)) * (uc * τ₀ ^ (-q) * Λ ^ (-|q|)) := by
  have hτ : 0 < τ := lt_of_lt_of_le hτ₀ h1
  have hΛ0 : 0 < Λ := by linarith
  have hτq : 0 < τ ^ q := Real.rpow_pos_of_pos hτ _
  have hz_eq : z = (z * τ ^ q) * τ ^ (-q) := by
    rw [Real.rpow_neg hτ.le]; field_simp
  -- bounds on τ^(-q)
  have hr : τ / τ₀ ∈ Set.Icc 1 Λ := ⟨by rw [le_div_iff₀ hτ₀]; linarith,
    by rw [div_le_iff₀ hτ₀]; linarith⟩
  have hτsplit : τ ^ (-q) = τ₀ ^ (-q) * (τ / τ₀) ^ (-q) := by
    rw [← Real.mul_rpow hτ₀.le (by positivity)]; congr 1; field_simp
  have hb1 : Λ ^ (-|q|) ≤ (τ / τ₀) ^ (-q) := by
    have hge : 1 ≤ τ / τ₀ := hr.1
    rcases le_or_gt 0 q with hq | hq
    · rw [abs_of_nonneg hq]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hr.2 (by linarith)
    · rw [abs_of_neg hq, neg_neg]
      calc Λ ^ q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΛ hq.le
        _ ≤ (τ / τ₀) ^ (-q) := Real.one_le_rpow hge (by linarith)
  have hb2 : (τ / τ₀) ^ (-q) ≤ Λ ^ |q| := by
    have hge : 1 ≤ τ / τ₀ := hr.1
    rcases le_or_gt 0 q with hq | hq
    · calc (τ / τ₀) ^ (-q) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hge (by linarith)
        _ ≤ Λ ^ |q| := Real.one_le_rpow hΛ (abs_nonneg _)
    · rw [abs_of_neg hq]
      exact Real.rpow_le_rpow (by positivity) hr.2 (by linarith)
  have hΛq : Λ ^ (-|q|) * Λ ^ (2 * |q|) = Λ ^ |q| := by
    rw [← Real.rpow_add hΛ0]; ring_nf
  have hT0 : 0 < τ₀ ^ (-q) := Real.rpow_pos_of_pos hτ₀ _
  constructor
  · rw [hz_eq, hτsplit]
    have : uc * (τ₀ ^ (-q) * Λ ^ (-|q|)) ≤ (z * τ ^ q) * (τ₀ ^ (-q) * (τ / τ₀) ^ (-q)) :=
      mul_le_mul h3 (mul_le_mul_of_nonneg_left hb1 hT0.le) (by positivity) (by positivity)
    linarith
  · rw [hz_eq, hτsplit]
    have : (z * τ ^ q) * (τ₀ ^ (-q) * (τ / τ₀) ^ (-q)) ≤ (2 * uc) * (τ₀ ^ (-q) * Λ ^ |q|) :=
      mul_le_mul h4 (mul_le_mul_of_nonneg_left hb2 hT0.le) (by positivity) (by positivity)
    rw [← hΛq] at this
    nlinarith

end Hilbert16.TerminalModels
