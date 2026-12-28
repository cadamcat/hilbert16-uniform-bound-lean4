import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonClearGeometry
/-!
# Numerical loss in the good-contour height gap

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Clear
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

/-- A half-epsilon phase gap loses less than one eighth of its height to
cubic sensitivity and the angular derivative error. -/
theorem center_gap_numeric {Λ εO E e φ gap : ℝ} (hΛ : 0 < Λ) (hεO : 0 < εO)
    (he : 0 ≤ e) (herrOle : e ≤ 1 / 25) (hEΛ : E / Λ ≤ (11 / 104) * εO)
    (hφlow : εO / (2 * Λ) - E / Λ ^ 2 ≤ φ)
    (hheight : φ ≤ (1 + e) * Λ * gap) :
    (3 / 8) * εO / Λ ^ 2 ≤ gap := by
  have herr25 : 1 + e ≤ (26 : ℝ) / 25 := by linarith [herrOle]
  have hkey : (3 / 8) * εO * (1 + e) ≤ εO / 2 - E / Λ := by
    have hle : 1 + e ≤ (26 : ℝ) / 25 := by linarith [herrOle]
    have hleft := mul_le_mul_of_nonneg_left hle
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8) hεO.le)
    have hrational : (3 / 8 : ℝ) * (26 / 25) ≤ 1 / 2 - 11 / 104 := by norm_num
    have hmid := mul_le_mul_of_nonneg_right hrational hεO.le
    have hsub : E / Λ ≤ (11 / 104) * εO := hEΛ
    have hhalf : εO / 2 - (11 / 104) * εO = (1 / 2 - 11 / 104) * εO := by ring
    linarith [hleft, hmid, hsub, hhalf]
  have hquot : (εO / (2 * Λ) - E / Λ ^ 2) / ((1 + e) * Λ) ≤ gap := by
    have herrnn := he
    have hden : 0 < (1 + e) * Λ := mul_pos (by linarith [herrnn]) hΛ
    rw [div_le_iff₀ hden]
    linarith [hheight, hφlow]
  have heq : (εO / 2 - E / Λ) / ((1 + e) * Λ ^ 2) =
      (εO / (2 * Λ) - E / Λ ^ 2) / ((1 + e) * Λ) := by
    have herrnn := he
    have ha : 0 < 1 + e := by linarith
    have hdenL : (1 + e) * Λ ^ 2 ≠ 0 :=
      (mul_pos ha (pow_pos hΛ 2)).ne'
    have hdenR : (1 + e) * Λ ≠ 0 := (mul_pos ha hΛ).ne'
    rw [div_eq_div_iff hdenL hdenR]
    have hL : (εO / 2 - E / Λ) * Λ = εO / 2 * Λ - E := by
      rw [sub_mul, div_mul_cancel₀ _ hΛ.ne']
    have hR : (εO / (2 * Λ) - E / Λ ^ 2) * Λ ^ 2 = εO / 2 * Λ - E := by
      rw [sub_mul, pow_two]
      have hA : (εO / (2 * Λ)) * (Λ * Λ) = εO / 2 * Λ := by field_simp [hΛ.ne']
      have hB : E / (Λ * Λ) * (Λ * Λ) = E :=
        div_mul_cancel₀ _ (mul_ne_zero hΛ.ne' hΛ.ne')
      rw [hA, hB]
    calc (εO / 2 - E / Λ) * ((1 + e) * Λ)
        = (1 + e) * ((εO / 2 - E / Λ) * Λ) := by rw [mul_left_comm]
      _ = (1 + e) * (εO / 2 * Λ - E) := by rw [hL]
      _ = (1 + e) *
          ((εO / (2 * Λ) - E / Λ ^ 2) * Λ ^ 2) := by rw [← hR]
      _ = (εO / (2 * Λ) - E / Λ ^ 2) *
          ((1 + e) * Λ ^ 2) := by rw [mul_left_comm]
  have hden2 : 0 < (1 + e) * Λ ^ 2 := by
    have herrnn := he
    exact mul_pos (by linarith [herrnn]) (pow_pos hΛ 2)
  have hstep : (3 / 8) * εO / Λ ^ 2 ≤
      (εO / 2 - E / Λ) / ((1 + e) * Λ ^ 2) := by
    rw [div_le_div_iff₀ (pow_pos hΛ 2) hden2]
    have hmul := mul_le_mul_of_nonneg_right hkey (sq_nonneg Λ)
    convert hmul using 1 <;> ring
  calc (3 / 8) * εO / Λ ^ 2
      ≤ (εO / 2 - E / Λ) / ((1 + e) * Λ ^ 2) := hstep
    _ = (εO / (2 * Λ) - E / Λ ^ 2) / ((1 + e) * Λ) := heq
    _ ≤ gap := hquot

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Clear
