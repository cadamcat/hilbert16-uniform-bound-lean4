import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.SectorDivisor
/-!
# The output graph divisors on the room of a cutoff
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `mixedChartImbalance S μ = B - A` with `B ≥ 0` (`mixedChartCharge_mono` with
`0 ≤ μ`, and both charges vanish at `0`: unfold, `Nat.cast_zero`, `mul_zero`), so
`(imb : ℝ) > -N` from `hA`. Apply `half_norm_le_norm_real_add` with `t = (imb : ℝ)`,
`N` cast to `ℝ`, `hx.1`, `hx.2.1`; rewrite `((imb : ℚ) : ℂ) = ((imb : ℝ) : ℂ)`
(`Complex.ofReal_ratCast`/`Rat.cast` coercions). -/
/-- On the room of a cutoff the graph divisors are at least half the modulus
of the scalar rate. -/
theorem fastGraph_divisor (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ) {μ : MixedFastIndex S}
    (hA : mixedChartLeftCharge S μ < N) :
    ‖x.1‖ / 2 ≤ ‖(mixedChartImbalance S μ : ℂ) + x.1‖ := by
  let zero : MixedFastIndex S := fun _ => 0
  have hzero : mixedChartRightCharge S zero = 0 := by
    simp [zero, mixedChartRightCharge, mixedRightCost]
  have hzero_le : zero ≤ μ := by
    intro i
    exact Nat.zero_le (μ i)
  have hcharges := mixedChartCharge_mono S h hzero_le
  have hB : 0 ≤ mixedChartRightCharge S μ := by
    rw [← hzero]
    exact hcharges.2
  have himbQ : -(N : ℚ) < mixedChartImbalance S μ := by
    unfold mixedChartImbalance
    linarith
  have himb : -(N : ℝ) < (mixedChartImbalance S μ : ℝ) := by
    exact_mod_cast himbQ
  have hmain : ‖x.1‖ / 2 ≤ ‖((mixedChartImbalance S μ : ℝ) : ℂ) + x.1‖ :=
    half_norm_le_norm_real_add (c := x.1) (t := (mixedChartImbalance S μ : ℝ))
      (N := (N : ℝ)) (by positivity) hx.1 hx.2.1 himb
  simpa only [Complex.ofReal_ratCast] using hmain

end Hilbert16.MixedLayers
