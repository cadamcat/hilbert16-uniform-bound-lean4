import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Distances under a small change of center

A center displacement bounded by a fixed fraction of the original
distance defines a bounded normalized argument. The new distance is
the original distance times a strictly positive affine factor.
-/

namespace Hilbert16.Preparation

/-- A small relative center displacement gives a positive distance factor. -/
theorem centeredDistance_factor_of_close {s x a b ρ : ℝ}
    (hs : s = 1 ∨ s = -1) (hside : 0 < s * (x - a))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hclose : |b - a| ≤ ρ * |x - a|) :
    let d := |x - a|
    let t := (b - a) * ρ⁻¹ * d⁻¹
    |t| ≤ 1 ∧ 0 < 1 - s * ρ * t ∧ |x - b| = d * (1 - s * ρ * t) := by
  let d : ℝ := |x - a|
  let t : ℝ := (b - a) * ρ⁻¹ * d⁻¹
  change |t| ≤ 1 ∧ 0 < 1 - s * ρ * t ∧ |x - b| = d * (1 - s * ρ * t)
  have hd : 0 < d :=
    abs_pos.mpr ((mul_ne_zero_iff.mp (ne_of_gt hside)).2)
  have htd : ρ * d * t = b - a := by
    calc
      ρ * d * t = (ρ * ρ⁻¹) * (d * d⁻¹) * (b - a) := by dsimp only [t]; ring
      _ = b - a := by rw [mul_inv_cancel₀ hρ0.ne', mul_inv_cancel₀ hd.ne', one_mul, one_mul]
  have hnorm : |b - a| = ρ * d * |t| := by
    rw [← htd, abs_mul, abs_of_pos (mul_pos hρ0 hd)]
  have htbound : |t| ≤ 1 := by
    change |b - a| ≤ ρ * d at hclose
    rw [hnorm] at hclose
    apply (mul_le_mul_iff_right₀ (mul_pos hρ0 hd)).mp
    simpa only [mul_one] using hclose
  have hfactor : 0 < 1 - s * ρ * t := by
    rcases hs with rfl | rfl
    · have h := mul_le_mul_of_nonneg_left (abs_le.mp htbound).2 hρ0.le
      nlinarith
    · have h := mul_le_mul_of_nonneg_left (abs_le.mp htbound).1 hρ0.le
      nlinarith
  have hsigned : x - a = s * d := by
    rcases hs with hs | hs
    · have hpos : 0 < x - a := by simpa only [hs, one_mul] using hside
      simpa only [hs, one_mul, d] using (abs_of_pos hpos).symm
    · have hneg : x - a < 0 := by rw [hs] at hside; nlinarith
      simp only [hs, d, abs_of_neg hneg, neg_mul, one_mul, neg_neg]
  have halg : x - b = s * (d * (1 - s * ρ * t)) := by
    calc
      x - b = (x - a) - (b - a) := by ring
      _ = s * d - ρ * d * t := by rw [hsigned, htd]
      _ = s * (d * (1 - s * ρ * t)) := by
        rcases hs with hs | hs <;> rw [hs] <;> ring
  have hsabs : |s| = 1 := by
    rcases hs with hs | hs <;> simp only [hs, abs_neg, abs_one]
  refine ⟨htbound, hfactor, ?_⟩
  rw [halg, abs_mul, hsabs, one_mul, abs_of_pos (mul_pos hd hfactor)]

end Hilbert16.Preparation
