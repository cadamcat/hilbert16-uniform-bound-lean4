import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Hilbert16.PackageProofs.WeightedMaximum.GrowthMaximum
/-!
# Exponential barriers and domination of logarithmic growth

Source: 03-separation.tex:855–886.
-/

open Set Filter Complex
open scoped Topology

namespace Hilbert16.PackageProofs.WeightedMaximum

/-- A holomorphic barrier centered on the horizontal line of height `center`. -/
noncomputable def exponentialBarrier (a center : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((a : ℂ) * (z - (center : ℂ) * I))

/-- The real part is the rotated exponential-cosine barrier. -/
theorem exponentialBarrier_re (a center : ℝ) (z : ℂ) :
    (exponentialBarrier a center z).re =
      Real.exp (a * z.re) * Real.cos (a * (z.im - center)) := by
  simp [exponentialBarrier, Complex.exp_re, Complex.mul_re, Complex.mul_im]

/-- An angular margin gives a positive multiple of the full exponential rate. -/
theorem exponentialBarrier_re_lower {a center θ : ℝ} {z : ℂ}
    (hθ : θ < Real.pi / 2) (hy : |a * (z.im - center)| ≤ θ) :
    Real.cos θ * Real.exp (a * z.re) ≤ (exponentialBarrier a center z).re ∧
      0 < Real.cos θ := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans hy
  have hcos : Real.cos θ ≤ Real.cos (a * (z.im - center)) := by
    rw [← Real.cos_abs (a * (z.im - center))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_pos]) hy
  constructor
  · rw [exponentialBarrier_re]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩

theorem exists_exp_exp_growth_bound
    {a c A B ε : ℝ} (ha : 1 < a) (hc : 0 < c) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X P : ℝ, c * Real.exp (a * X) ≤ P →
      A * Real.exp (B * Real.exp X) ≤ M * Real.exp (ε * P) := by
  have hlim : Tendsto (fun X : ℝ => ε * c * Real.exp ((a - 1) * X)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr ha))).const_mul_atTop (mul_pos hε hc)
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop B))
  refine ⟨A * Real.exp (B * Real.exp X0), by positivity, fun X P hP => ?_⟩
  have hP0 : 0 ≤ P := (by positivity : 0 ≤ c * Real.exp (a * X)).trans hP
  have hexponent : B * Real.exp X ≤ B * Real.exp X0 + ε * P := by
    rcases le_total X X0 with hX | hX
    · have hlow : B * Real.exp X ≤ B * Real.exp X0 := by
        gcongr
      exact hlow.trans (le_add_of_nonneg_right (mul_nonneg hε.le hP0))
    · have hexp : Real.exp ((a - 1) * X) * Real.exp X = Real.exp (a * X) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hhigh : B * Real.exp X ≤ ε * (c * Real.exp (a * X)) := by
        calc
          B * Real.exp X ≤
              (ε * c * Real.exp ((a - 1) * X)) * Real.exp X :=
            mul_le_mul_of_nonneg_right (hX0 X hX) (Real.exp_pos _).le
          _ = ε * (c * Real.exp (a * X)) := by
            rw [mul_assoc (ε * c), hexp]
            ring
      exact (hhigh.trans (mul_le_mul_of_nonneg_left hP hε.le)).trans
        (le_add_of_nonneg_left (mul_nonneg hB (Real.exp_pos _).le))
  calc
    A * Real.exp (B * Real.exp X) ≤
        A * Real.exp (B * Real.exp X0 + ε * P) := by
      gcongr
    _ = (A * Real.exp (B * Real.exp X0)) * Real.exp (ε * P) := by
      rw [Real.exp_add, mul_assoc]

end Hilbert16.PackageProofs.WeightedMaximum
