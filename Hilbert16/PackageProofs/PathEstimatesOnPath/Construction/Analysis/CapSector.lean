import Mathlib.Analysis.SpecialFunctions.Exp
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

/- Proof sketch. `exp (-(1/2)) ≥ 1/2` gives `y / 2 ≤ η ≤ 2 x`, so `y ≤ 4 x`, `min x y ≥ y / 4`,
`g ≥ y / 8`, `fi ≥ y / 8` and `Λi ≥ y / 16 > 0`. From `hw`, `|w| Λi ≤ W`, so `|w| y ≤ 16 W`.
`hthr` gives `y ≥ 64 W` and `y ≥ 64 W D`, hence `|w| ≤ 1/4` and `|w| Λc ≤ |w| D ≤ 1/4`
(`0 ≤ Λc ≤ D`). Then `|vim| ≤ |w| Λc + 1/4 ≤ 1/2` and `|w - vim| ≤ |w| + |vim| ≤ 1`. -/
/-- In the regime where the gap is not small against the cap value, a point of a band segment
of a band at or before the capped node keeps the argument of the cap ratio below `1`. -/
theorem cap_sector_bound {x y η g fi Λi Λc D W w vim : ℝ} (hy : 0 < y)
    (hηlow : y * Real.exp (-(1 / 2)) ≤ η) (hc2 : η ≤ 2 * x) (hg : min x y / 2 ≤ g)
    (hfi : g ≤ fi) (hΛi : fi / 2 ≤ Λi) (hw : |w| ≤ W / Λi) (hW : 0 < W) (hΛc : Λc ≤ D)
    (hthr : 64 * W * (1 + D) ≤ y) (hΛc0 : 0 ≤ Λc) (him : |vim - w * Λc| ≤ 1 / 4) :
    |w - vim| ≤ 1 := by
  -- Step 1: `exp (-(1/2)) ≥ 1/2`, hence `y / 2 ≤ η ≤ 2 x` and `y / 4 ≤ x`.
  have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    have h := Real.add_one_le_exp (-(1 / 2))
    linarith
  have hyη : y / 2 ≤ η := by
    have h := mul_le_mul_of_nonneg_left hexp (le_of_lt hy)
    linarith
  have hxy : y / 4 ≤ x := by linarith
  have hmin : y / 4 ≤ min x y := le_min hxy (by linarith)
  -- Step 2: `g ≥ y / 8`, `fi ≥ y / 8`, `Λi ≥ y / 16 > 0`.
  have hg8 : y / 8 ≤ g := by linarith
  have hfi8 : y / 8 ≤ fi := le_trans hg8 hfi
  have hΛi16 : y / 16 ≤ Λi := by linarith
  have hΛipos : 0 < Λi := by linarith
  have hD0 : 0 ≤ D := le_trans hΛc0 hΛc
  -- Step 3: `|w| * Λi ≤ W`, hence `|w| * y ≤ 16 W`.
  have hwΛi : |w| * Λi ≤ W := by
    have h := mul_le_mul_of_nonneg_right hw (le_of_lt hΛipos)
    rwa [div_mul_cancel₀ W (ne_of_gt hΛipos)] at h
  have hwy16 : |w| * (y / 16) ≤ W := by
    have h := mul_le_mul_of_nonneg_left hΛi16 (abs_nonneg w)
    linarith
  have hwy : |w| * y ≤ 16 * W := by nlinarith
  -- Step 4: `|w| ≤ 1/4` and `|w| * Λc ≤ 1/4`.
  have hWy : 16 * W ≤ y / 4 := by nlinarith
  have hWDy : 16 * W * D ≤ y / 4 := by nlinarith
  have hw1 : |w| ≤ 1 / 4 := by
    have h : |w| * y ≤ (1 / 4) * y := by nlinarith
    exact (mul_le_mul_iff_of_pos_right hy).mp h
  have hwD : |w| * D ≤ 1 / 4 := by
    have h : (|w| * D) * y ≤ (1 / 4) * y := by nlinarith
    exact (mul_le_mul_iff_of_pos_right hy).mp h
  have hwΛc : |w| * Λc ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_left hΛc (abs_nonneg w)
    linarith
  have hwΛc' : |w * Λc| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hΛc0]
    exact hwΛc
  -- Step 5: `|vim| ≤ 1/2`.
  have hwim : |vim| ≤ 1 / 2 := by
    have h : |vim| ≤ |vim - w * Λc| + |w * Λc| := by
      calc |vim| = |vim - w * Λc + w * Λc| := congrArg abs (by ring)
        _ ≤ |vim - w * Λc| + |w * Λc| := abs_add_le _ _
    linarith
  -- Step 6: `|w - vim| ≤ |w| + |vim| ≤ 1`.
  have hfinal : |w - vim| ≤ |w| + |vim| := by
    have hr : w - vim = w + (-vim) := by ring
    rw [hr]
    simpa using abs_add_le w (-vim)
  linarith

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
