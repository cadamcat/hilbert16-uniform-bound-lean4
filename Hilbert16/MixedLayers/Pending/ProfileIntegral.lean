import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exp
/-!
# Integrated fast profiles
-/

noncomputable section

namespace Hilbert16.MixedLayers

open scoped Topology

private theorem realExp_hasDerivAt (x : ℝ) :
    HasDerivAt Real.exp (Real.exp x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hbig :
      (fun h : ℝ => Real.exp (x + h) - Real.exp x - h * Real.exp x) =O[𝓝 0]
        (fun h => h ^ 2) := by
    refine Asymptotics.IsBigO.of_bound ‖Real.exp x‖ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (ε := (1 : ℝ)) (by norm_num)] with h hh
    have hhball : dist h 0 < 1 := by simpa using hh
    have hh' : ‖h‖ ≤ 1 := by simpa [dist_eq_norm] using hhball.le
    have hbound := Real.norm_exp_sub_one_sub_id_le hh'
    calc
      ‖Real.exp (x + h) - Real.exp x - h * Real.exp x‖ =
          ‖Real.exp x * (Real.exp h - 1 - h)‖ := by
            rw [Real.exp_add]
            congr 1
            ring
      _ = ‖Real.exp x‖ * ‖Real.exp h - 1 - h‖ := norm_mul _ _
      _ ≤ ‖Real.exp x‖ * ‖h‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ = ‖Real.exp x‖ * ‖h ^ 2‖ := by simp
  exact hbig.trans_isLittleO
    (Asymptotics.isLittleO_pow_id (by norm_num : (1 : ℕ) < 2))

private theorem integral_scaled_exp_decay {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    ∫ s in (0 : ℝ)..1, L * Real.exp (-(c * L * s)) =
      (1 - Real.exp (-(c * L))) / c := by
  have hexp :
      ∫ x in (0 : ℝ)..(-(c * L)), Real.exp x = Real.exp (-(c * L)) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => realExp_hasDerivAt x)
      (Real.continuous_exp.intervalIntegrable 0 (-(c * L)))]
    simp
  have hchange :
      ∫ s in (0 : ℝ)..1, Real.exp (-(c * L * s)) =
        (-(c * L))⁻¹ • ∫ x in (0 : ℝ)..(-(c * L)), Real.exp x := by
    simpa only [neg_mul, zero_mul, mul_zero, mul_one, neg_zero] using
      (intervalIntegral.integral_comp_mul_left
        (f := Real.exp) (a := (0 : ℝ)) (b := 1) (c := -(c * L))
        (neg_ne_zero.mpr (mul_ne_zero hc.ne' hL.ne')))
  rw [intervalIntegral.integral_const_mul L, hchange, hexp]
  simp only [smul_eq_mul]
  field_simp [hc.ne', hL.ne']
  ring

/- Proof sketch. Both exponentials are continuous. `∫ 0..1, L exp (-(c L s)) = (1 - exp (-(c L)))/c`
by FTC with antiderivative `-exp (-(c L s))/c` (`integral_eq_sub_of_hasDerivAt`), and the
second integral is the same after `s ↦ 1 - s` (`intervalIntegral.integral_comp_sub_left`).
Each is `≤ 1/c` since `exp > 0` (`intervalIntegral.integral_add`). -/
/-- The integrated pair of fast profile exponentials is at most `2 / c`. -/
theorem integral_fastProfiles_le {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    ∫ s in (0 : ℝ)..1, L * (Real.exp (-(c * L * s)) + Real.exp (-(c * L * (1 - s)))) ≤ 2 / c := by
  have hfirst :
      ∫ s in (0 : ℝ)..1, L * Real.exp (-(c * L * s)) ≤ 1 / c := by
    rw [integral_scaled_exp_decay hc hL]
    exact div_le_div_of_nonneg_right
      (sub_le_self 1 (Real.exp_pos _).le) hc.le
  have hfirst_cont : Continuous (fun s : ℝ => L * Real.exp (-(c * L * s))) := by
    fun_prop
  have hsecond_cont :
      Continuous (fun s : ℝ => L * Real.exp (-(c * L * (1 - s)))) := by
    fun_prop
  have hfirst_int : IntervalIntegrable (fun s : ℝ => L * Real.exp (-(c * L * s)))
      MeasureTheory.volume 0 1 := hfirst_cont.intervalIntegrable 0 1
  have hsecond_int :
      IntervalIntegrable (fun s : ℝ => L * Real.exp (-(c * L * (1 - s))))
        MeasureTheory.volume 0 1 :=
    hsecond_cont.intervalIntegrable 0 1
  have hreflect :
      ∫ s in (0 : ℝ)..1, L * Real.exp (-(c * L * (1 - s))) =
        ∫ s in (0 : ℝ)..1, L * Real.exp (-(c * L * s)) := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left
        (f := fun s : ℝ => L * Real.exp (-(c * L * s))) (a := (0 : ℝ)) (b := 1) 1)
  have hsum :
      ∫ s in (0 : ℝ)..1,
        L * (Real.exp (-(c * L * s)) + Real.exp (-(c * L * (1 - s)))) =
        (∫ s in (0 : ℝ)..1, L * Real.exp (-(c * L * s))) +
          (∫ s in (0 : ℝ)..1, L * Real.exp (-(c * L * (1 - s)))) := by
    simpa only [mul_add] using
      (intervalIntegral.integral_add hfirst_int hsecond_int)
  calc
    ∫ s in (0 : ℝ)..1,
        L * (Real.exp (-(c * L * s)) + Real.exp (-(c * L * (1 - s)))) =
        (∫ s in (0 : ℝ)..1, L * Real.exp (-(c * L * s))) +
          (∫ s in (0 : ℝ)..1, L * Real.exp (-(c * L * (1 - s)))) := hsum
    _ = (∫ s in (0 : ℝ)..1, L * Real.exp (-(c * L * s))) +
          (∫ s in (0 : ℝ)..1, L * Real.exp (-(c * L * s))) := by rw [hreflect]
    _ ≤ 2 / c := by
      calc
        _ ≤ 1 / c + 1 / c := add_le_add hfirst hfirst
        _ = 2 / c := by ring

end Hilbert16.MixedLayers
