import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# Real summability from the weighted norm
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. Reindex `snorm T w (ser a)` by `Finsupp.equivFunOnFinite` (`Equiv.tsum_eq`) and use `ha` to drop the indicator: `snorm = ∑' μ, (‖a μ‖₊ * w ^ |μ| : ℝ≥0)` (`cf_ser`, `ENNReal.coe_pow`). A `ℝ≥0`-valued family with `∑' ≤ C < ⊤` in `ℝ≥0∞` is summable (`ENNReal.tsum_coe_ne_top_iff_summable`), and `ENNReal.coe_tsum` gives the real bound (`NNReal.coe_tsum`, `NNReal.summable_coe`). -/
/-- A finite weighted norm gives real summability of the weighted absolute coefficients, with the same bound. -/
theorem summable_of_snorm_le {T : Set (Fin n → ℕ)} {w : ℝ≥0} {a : (Fin n → ℕ) → ℂ} {C : ℝ≥0}
    (ha : ∀ μ, μ ∉ T → a μ = 0) (hC : snorm T w (ser a) ≤ C) :
    Summable (fun μ => ‖a μ‖ * (w : ℝ) ^ additiveFastDegree μ) ∧
      ∑' μ, ‖a μ‖ * (w : ℝ) ^ additiveFastDegree μ ≤ C := by
  let f : (Fin n → ℕ) → ℝ≥0 := fun μ => ‖a μ‖₊ * w ^ additiveFastDegree μ
  have hrewrite : snorm T w (ser a) = ∑' μ, (f μ : ℝ≥0∞) := by
    unfold snorm
    rw [← (Finsupp.equivFunOnFinite).tsum_eq]
    refine tsum_congr fun μ => ?_
    have heq : Finsupp.equivFunOnFinite μ = (↑μ : Fin n → ℕ) := rfl
    by_cases hμ : (↑μ : Fin n → ℕ) ∈ T
    · simp [f, hμ, heq, expWeight, ser, MvPowerSeries.coeff_apply,
        additiveFastDegree]
    · have haμ : a (↑μ : Fin n → ℕ) = 0 := ha _ hμ
      simp [f, hμ, haμ, heq, expWeight, ser, MvPowerSeries.coeff_apply,
        additiveFastDegree]
  have hbound : (∑' μ, (f μ : ℝ≥0∞)) ≤ C := by
    rw [← hrewrite]
    exact hC
  have hsummableNN : Summable f := by
    apply (ENNReal.tsum_coe_ne_top_iff_summable).mp
    apply ne_of_lt (lt_of_le_of_lt hbound ENNReal.coe_lt_top)
  have hsummableReal : Summable (fun μ => (f μ : ℝ)) :=
    NNReal.summable_coe.mpr hsummableNN
  have hboundNN : (∑' μ, f μ) ≤ C := by
    apply ENNReal.coe_le_coe.mp
    simpa [ENNReal.coe_tsum hsummableNN] using hbound
  have hboundReal : (∑' μ, (f μ : ℝ)) ≤ (C : ℝ) := by
    simpa only [← NNReal.coe_tsum] using (NNReal.coe_le_coe.mpr hboundNN)
  constructor
  · convert hsummableReal using 1
    ext μ
    simp [f, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]
  · convert hboundReal using 1
    simp [f, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]

end Hilbert16.MixedLayers
