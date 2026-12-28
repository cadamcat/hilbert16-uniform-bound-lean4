import Hilbert16.ScalarSubdivision.ResonanceMargins
/-! # Rate margins fixed by finite sets of exponent pairs

A finite set of rational exponent pairs `(a, β)` fixes, before any resonance
width or tolerance is chosen, a small-slope threshold below which every slope
`a + β t` with `a ≠ 0` keeps a uniform margin, and, for each resonance width,
a margin for slopes whose amplitude stays that far from every nonzero
generator resonance `-a / β`.
Source: 09-subdivision.tex:600–635.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.ScalarSubdivision

/-- A finite set of exponent pairs has a small-slope threshold and margin.
Source: 09-subdivision.tex:622–630. -/
theorem exists_exponentSet_smallSlope_margin (L : Finset (ℚ × ℚ)) :
    ∃ threshold margin : ℝ, 0 < threshold ∧ 0 < margin ∧
      ∀ t : ℝ, |t| < threshold → ∀ q ∈ L, q.1 ≠ 0 →
        margin ≤ |(q.1 : ℝ) + (q.2 : ℝ) * t| := by
  classical
  let v (q : L) : ℝ := if (q : ℚ × ℚ).1 = 0 then 1 else
    |((q : ℚ × ℚ).1 : ℝ)| / (2 * (|((q : ℚ × ℚ).2 : ℝ)| + 1))
  let w (q : L) : ℝ := if (q : ℚ × ℚ).1 = 0 then 1 else |((q : ℚ × ℚ).1 : ℝ)| / 2
  have hv (q : L) : 0 < v q := by
    dsimp only [v]
    split_ifs with h
    · exact zero_lt_one
    · have hn : (((q : ℚ × ℚ).1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h
      exact div_pos (abs_pos.mpr hn) (by positivity)
  have hw (q : L) : 0 < w q := by
    dsimp only [w]
    split_ifs with h
    · exact zero_lt_one
    · have hn : (((q : ℚ × ℚ).1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h
      exact half_pos (abs_pos.mpr hn)
  obtain ⟨threshold, ht, htv⟩ := finite_positive_floor v hv
  obtain ⟨margin, hm, hmw⟩ := finite_positive_floor w hw
  refine ⟨threshold, margin, ht, hm, fun t htc q hq hq1 => ?_⟩
  have hn : ((q.1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hq1
  have hb : |t| < |(q.1 : ℝ)| / (2 * (|(q.2 : ℝ)| + 1)) := by
    have := htc.trans_le (htv ⟨q, hq⟩)
    simpa only [v, hq1, ↓reduceIte] using this
  have hmw' : margin ≤ |(q.1 : ℝ)| / 2 := by
    have := hmw ⟨q, hq⟩
    simpa only [w, hq1, ↓reduceIte] using this
  exact hmw'.trans (slope_margin hn hb)

/-- Amplitudes a fixed distance away from every nonzero generator resonance
of a finite set of exponent pairs keep a uniform rate margin.
Source: 09-subdivision.tex:600–605,623–635. -/
theorem exists_exponentSet_far_margin (L : Finset (ℚ × ℚ)) {w : ℝ} (hw : 0 < w) :
    ∃ margin : ℝ, 0 < margin ∧ ∀ t : ℝ,
      (∀ q ∈ L, q.1 ≠ 0 → q.2 ≠ 0 → w ≤ |t + (q.1 : ℝ) / (q.2 : ℝ)|) →
      ∀ q ∈ L, q.1 ≠ 0 → margin ≤ |(q.1 : ℝ) + (q.2 : ℝ) * t| := by
  classical
  let v (q : L) : ℝ := if (q : ℚ × ℚ).2 = 0 then
    (if (q : ℚ × ℚ).1 = 0 then 1 else |((q : ℚ × ℚ).1 : ℝ)|)
    else |((q : ℚ × ℚ).2 : ℝ)| * w
  have hv (q : L) : 0 < v q := by
    dsimp only [v]
    split_ifs with h2 h1
    · exact zero_lt_one
    · exact abs_pos.mpr (by exact_mod_cast h1)
    · exact mul_pos (abs_pos.mpr (by exact_mod_cast h2)) hw
  obtain ⟨margin, hm, hmv⟩ := finite_positive_floor v hv
  refine ⟨margin, hm, fun t hfar q hq hq1 => (hmv ⟨q, hq⟩).trans ?_⟩
  by_cases hq2 : q.2 = 0
  · simp only [v, hq2, hq1, ↓reduceIte, Rat.cast_zero, zero_mul, add_zero, le_refl]
  · simp only [v, hq2, ↓reduceIte]
    have hn : ((q.2 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hq2
    have hid : (q.1 : ℝ) + (q.2 : ℝ) * t = (q.2 : ℝ) * (t + (q.1 : ℝ) / (q.2 : ℝ)) := by
      field_simp
      ring
    rw [hid, abs_mul]
    exact mul_le_mul_of_nonneg_left (hfar q hq hq1 hq2) (abs_nonneg _)

end Hilbert16.ResonantRedo
