import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RemainderDerivativeBounds
import Hilbert16.Blueprint.Controls
/-! # Vanishing and power bounds for differentiated Taylor remainders -/

noncomputable section

namespace Hilbert16.AnalyticOperations.ArgumentTaylor

open Hilbert16.Blueprint Set Metric Filter
open scoped Topology

variable {s : ℕ} {f : ComplexSpace s → ℂ} {z₀ : ComplexSpace s}
  {z : ComplexSpace (s + s)} {δ M : ℝ}

/-- All argument derivatives below the truncation order vanish when the
actual increment is zero. Positive Cauchy radii shrink to zero within the
same fixed admitted argument ball. -/
theorem iteratedFDeriv_remainder_zero (N r : ℕ) (hr : r < N)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ δ))
    (hM : ∀ y ∈ closedBall z₀ δ, ‖iteratedFDeriv ℂ N f y‖ ≤ M)
    (hM₀ : 0 ≤ M) (hz : increment z = 0) (hy : dist (base z) z₀ < δ) :
    iteratedFDeriv ℝ r (remainder N f) z = 0 := by
  let C := M * 2 ^ N * (2 * ((r : ℝ) + 1)) ^ r / ((N - 1).factorial : ℝ)
  have hq : N - r ≠ 0 := by omega
  have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun a : ℝ => C * a ^ (N - r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [hq] using tendsto_const_nhds.mul (hid.pow (N - r))
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a < (δ - dist (base z) z₀) / 3 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
  have hbound : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      ‖iteratedFDeriv ℝ r (remainder N f) z‖ ≤ C * a ^ (N - r) := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with a ha hroom
    have ha' : 0 < a := ha
    apply norm_iteratedFDeriv_remainder_scaled N r (by omega) hr.le hf hM hM₀ ha'
    · simpa [hz] using ha'.le
    · linarith
  apply norm_eq_zero.mp
  exact le_antisymm (ge_of_tendsto hlim hbound) (norm_nonneg _)

/-- Every lower-order real argument derivative obeys the Taylor power
bound at the actual increment, including the zero-increment case. -/
theorem norm_iteratedFDeriv_remainder (N r : ℕ) (hr : r < N)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ δ))
    (hM : ∀ y ∈ closedBall z₀ δ, ‖iteratedFDeriv ℂ N f y‖ ≤ M)
    (hM₀ : 0 ≤ M)
    (hroom : dist (base z) z₀ + 3 * ‖increment z‖ < δ) :
    ‖iteratedFDeriv ℝ r (remainder N f) z‖ ≤
      (M * 2 ^ N * (2 * ((r : ℝ) + 1)) ^ r / ((N - 1).factorial : ℝ)) *
        ‖increment z‖ ^ (N - r) := by
  by_cases hz : increment z = 0
  · have hbase : dist (base z) z₀ < δ := by simpa [hz] using hroom
    rw [iteratedFDeriv_remainder_zero N r hr hf hM hM₀ hz hbase]
    simp [hz, show N - r ≠ 0 by omega]
  · exact norm_iteratedFDeriv_remainder_scaled N r (by omega) hr.le hf hM hM₀
      (norm_pos_iff.mpr hz) le_rfl hroom.le

end Hilbert16.AnalyticOperations.ArgumentTaylor
