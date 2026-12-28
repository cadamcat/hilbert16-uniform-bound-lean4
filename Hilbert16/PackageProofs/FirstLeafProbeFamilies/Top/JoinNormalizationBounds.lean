import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteSensitivity
/-!
# Bounds for a fixed later exponential normalization

Small later real parts control the new multiplier. An exponentially small
change of adjacent scales gives the corresponding multiplier difference,
with the explicit small real-phase loss retained.
Source: 03-separation.tex:291–294,1106–1114.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

/-- The actual endpoint real parts and adjacent-scale difference bound a
fixed normalization and its change between the two backgrounds. -/
theorem probe_join_normalization_bounds (a : ℝ) (x y : ℂ) (η J K c : ℝ)
    (hη : 0 ≤ η) (hJ : 0 ≤ J)
    (hx : |x.re| ≤ η * J) (hy₀ : 0 ≤ y.re) (hy : y.re ≤ 2 * η * J)
    (hdiff : ‖x - y‖ ≤ K * Real.exp (-c * J)) :
    ‖Complex.exp ((a : ℂ) * x)‖ ≤ Real.exp (|a| * η * J) ∧
    ‖Complex.exp ((a : ℂ) * x) - Complex.exp ((a : ℂ) * y)‖ ≤
      |a| * K * Real.exp ((2 * |a| * η - c) * J) := by
  have ha : 0 ≤ |a| := abs_nonneg _
  have hxre : ((a : ℂ) * x).re ≤ |a| * η * J := by
    rw [Complex.re_ofReal_mul]
    calc
      a * x.re ≤ |a * x.re| := le_abs_self _
      _ = |a| * |x.re| := abs_mul _ _
      _ ≤ |a| * (η * J) := mul_le_mul_of_nonneg_left hx ha
      _ = _ := by ring
  have hyre : ((a : ℂ) * y).re ≤ 2 * |a| * η * J := by
    rw [Complex.re_ofReal_mul]
    calc
      a * y.re ≤ |a| * y.re := mul_le_mul_of_nonneg_right (le_abs_self _) hy₀
      _ ≤ |a| * (2 * η * J) := mul_le_mul_of_nonneg_left hy ha
      _ = _ := by ring
  have hxcap : ((a : ℂ) * x).re ≤ 2 * |a| * η * J := by
    have hnonneg : 0 ≤ |a| * η * J := mul_nonneg (mul_nonneg ha hη) hJ
    linarith
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr hxre
  · have hd : ‖(a : ℂ) * x - (a : ℂ) * y‖ ≤ |a| * (K * Real.exp (-c * J)) := by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hdiff ha
    calc
      _ ≤ Real.exp (2 * |a| * η * J) * ‖(a : ℂ) * x - (a : ℂ) * y‖ :=
        probe_exp_difference hxcap hyre
      _ ≤ Real.exp (2 * |a| * η * J) * (|a| * (K * Real.exp (-c * J))) :=
        mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
      _ = _ := by
        rw [show (2 * |a| * η - c) * J = 2 * |a| * η * J + (-c * J) by ring, Real.exp_add]
        ring

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
