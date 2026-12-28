import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.SectorDivisor
/-!
# The input divisors on the room of a cutoff
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem half_norm_le_norm_real_add_proved {c : ℂ} {t N : ℝ}
    (hN : 0 ≤ N) (hc : 64 * (N + 1) < ‖c‖) (hre : -‖c‖ / 2 < c.re)
    (ht : -N < t) : ‖c‖ / 2 ≤ ‖(t : ℂ) + c‖ := by
  have hsq : ‖(t : ℂ) + c‖ ^ 2 = t ^ 2 + 2 * t * c.re + ‖c‖ ^ 2 := by
    calc
      ‖(t : ℂ) + c‖ ^ 2 = (t + c.re) ^ 2 + c.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_add]
        ring
      _ = t ^ 2 + 2 * t * c.re + ‖c‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
  by_cases ht0 : 0 ≤ t
  · have hprod : 0 ≤ t * (c.re + ‖c‖ / 2) :=
      mul_nonneg ht0 (le_of_lt (by linarith [hre]))
    have hsqLower : (‖c‖ / 2) ^ 2 ≤ ‖(t : ℂ) + c‖ ^ 2 := by
      nlinarith [hsq, hprod, sq_nonneg (t - ‖c‖ / 2)]
    nlinarith [hsqLower, norm_nonneg ((t : ℂ) + c), norm_nonneg c]
  · have htneg : t < 0 := lt_of_not_ge ht0
    have hdiff : c - ((t : ℂ) + c) = -(t : ℂ) := by
      ring
    have htri : ‖c‖ - ‖(t : ℂ) + c‖ ≤ |t| := by
      calc
        ‖c‖ - ‖(t : ℂ) + c‖ ≤ ‖c - ((t : ℂ) + c)‖ := norm_sub_norm_le _ _
        _ = |t| := by rw [hdiff, norm_neg]; simp
    have htabs : |t| < N := by
      rw [abs_of_neg htneg]
      linarith
    have hlarge : 2 * |t| ≤ ‖c‖ := by
      nlinarith [hc]
    linarith

/- Proof sketch. Every summand of the left charge is nonnegative in the damped
model, so the imbalance is below the right charge and `-(imb : ℝ) > -N`.
Scaling `x.1` by `m` preserves its sector condition and increases its norm.
For a nonnegative real shift, expand the squared norm and complete a square;
for a negative shift, use the reverse triangle inequality and the large norm
bound. -/
/-- On the room of a cutoff the input divisors of positive state degree are at
least half the modulus of their scalar rate. -/
theorem fastInput_divisor (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ) {μ : MixedFastIndex S}
    (hB : mixedChartRightCharge S μ < N) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * ‖x.1‖ / 2 ≤ ‖(mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1‖ := by
  have hA : 0 ≤ mixedChartLeftCharge S μ := by
    simp [mixedChartLeftCharge, mixedLeftCost]
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (le_of_lt ((S.damped_rates h).1 j).2.1) (Nat.cast_nonneg _)
  have hImb : mixedChartImbalance S μ ≤ mixedChartRightCharge S μ := by
    rw [mixedChartImbalance]
    exact sub_le_self _ hA
  have hImbR : (mixedChartImbalance S μ : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_le_of_lt hImb hB
  have ht : -(N : ℝ) < -((mixedChartImbalance S μ : ℝ)) := by
    exact neg_lt_neg hImbR
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := lt_of_lt_of_le (by norm_num) hmR
  let c : ℂ := (m : ℂ) * x.1
  have hnorm : ‖c‖ = (m : ℝ) * ‖x.1‖ := by
    simp [c]
  have hnorm_le : ‖x.1‖ ≤ (m : ℝ) * ‖x.1‖ := by
    calc
      ‖x.1‖ = 1 * ‖x.1‖ := by ring
      _ ≤ (m : ℝ) * ‖x.1‖ := mul_le_mul_of_nonneg_right hmR (norm_nonneg _)
  have hc : 64 * ((N : ℝ) + 1) < ‖c‖ := by
    rw [hnorm]
    exact lt_of_lt_of_le hx.1 hnorm_le
  have hRe : c.re = (m : ℝ) * x.1.re := by
    simp [c, Complex.mul_re]
  have hre : -‖c‖ / 2 < c.re := by
    rw [hnorm, hRe]
    calc
      -((m : ℝ) * ‖x.1‖) / 2 = (m : ℝ) * (-‖x.1‖ / 2) := by ring
      _ < (m : ℝ) * x.1.re := mul_lt_mul_of_pos_left hx.2.1 hmpos
  have hhalf := half_norm_le_norm_real_add_proved hN hc hre ht
  have hcast : ((mixedChartImbalance S μ : ℝ) : ℂ) =
      (mixedChartImbalance S μ : ℂ) := by
    push_cast
    ring
  have hhalf' : ‖c‖ / 2 ≤ ‖-(mixedChartImbalance S μ : ℂ) + c‖ := by
    simpa only [Complex.ofReal_neg, hcast] using hhalf
  have hshift : (-(mixedChartImbalance S μ : ℝ) : ℂ) + c =
      -((mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1) := by
    simp only [c]
    push_cast
    ring
  have hshift' : -(mixedChartImbalance S μ : ℂ) + c =
      -((mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1) := by
    simpa only [Complex.ofReal_neg, hcast] using hshift
  calc
    (m : ℝ) * ‖x.1‖ / 2 = ‖c‖ / 2 := by rw [hnorm]
    _ ≤ ‖-(mixedChartImbalance S μ : ℂ) + c‖ := hhalf'
    _ = ‖(mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1‖ := by
      rw [hshift', norm_neg]

end Hilbert16.MixedLayers
