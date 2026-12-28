import Mathlib.Analysis.Analytic.ConvergenceRadius
import Hilbert16.Preparation.DividedDifference
import Hilbert16.Preparation.Statements
/-!
# Convergent divided-difference series

The degree-linear bound on homogeneous divided differences preserves the
radius of convergence. Polynomially weighted geometric summability controls
the coefficients on every smaller ball.
-/

namespace Hilbert16.Preparation

open scoped ENNReal NNReal

/-- Divided differences of a formal series converge at least wherever the original series does. -/
theorem exists_dividedDifferenceSeries {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Space n) ℝ) :
    ∃ q : FormalMultilinearSeries ℝ (Space n × Space n) (Space n →L[ℝ] ℝ),
      p.radius ≤ q.radius ∧ ∀ d : ℕ,
        ‖q d‖ ≤ ((d + 1 : ℕ) : ℝ) * ‖p (d + 1)‖ ∧
        ∀ x y : Space n,
          p (d + 1) (fun _ => y) - p (d + 1) (fun _ => x) =
            q d (fun _ => (x, y)) (y - x) := by
  classical
  choose q hq using fun d : ℕ => exists_homogeneousDividedDifference (p (d + 1))
  refine ⟨q, ?_, hq⟩
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  have hr' : (r : ℝ≥0∞) < p.shift.radius := by
    simpa only [FormalMultilinearSeries.radius_shift] using hr
  obtain ⟨a, ha, C, _, hp⟩ := p.shift.norm_mul_pow_le_mul_pow_of_lt_radius hr'
  have ha_norm : ‖a‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_pos ha.1] using ha.2
  have hsum : Summable (fun d : ℕ => ((d + 1 : ℕ) : ℝ) * a ^ d) := by
    simpa only [Nat.cast_add, Nat.cast_one, pow_one, add_mul, one_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 ha_norm).add
        (summable_geometric_of_norm_lt_one ha_norm)
  apply FormalMultilinearSeries.le_radius_of_summable
  refine Summable.of_nonneg_of_le (fun d => mul_nonneg (norm_nonneg _) (by positivity))
    (fun d => ?_) (hsum.mul_left C)
  calc
    ‖q d‖ * (r : ℝ) ^ d ≤
        ((d + 1 : ℕ) : ℝ) * (‖p.shift d‖ * (r : ℝ) ^ d) := by
      simpa only [FormalMultilinearSeries.shift, ContinuousMultilinearMap.curryRight_norm,
        Nat.succ_eq_add_one, mul_assoc] using
        mul_le_mul_of_nonneg_right (hq d).1 (pow_nonneg r.coe_nonneg d)
    _ ≤ ((d + 1 : ℕ) : ℝ) * (C * a ^ d) :=
      mul_le_mul_of_nonneg_left (hp d) (by positivity)
    _ = C * (((d + 1 : ℕ) : ℝ) * a ^ d) := by ring

end Hilbert16.Preparation
