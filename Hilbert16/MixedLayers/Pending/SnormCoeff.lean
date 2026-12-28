import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# Coefficients are bounded by the norm
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. `ENNReal.le_tsum (Finsupp.equivFunOnFinite.symm μ)`; the indicator is on (`⇑(equivFunOnFinite.symm μ) = μ`, `Finsupp.coe_equivFunOnFinite_symm`) and the term is the claimed one (`cf`, `expWeight`). -/
/-- One weighted coefficient is at most the norm. -/
theorem coeff_le_snorm (T : Set (Fin n → ℕ)) (w : ℝ≥0) (s : FastSeries n) {μ : Fin n → ℕ} (hμ : μ ∈ T) :
    (‖cf s μ‖₊ : ℝ≥0∞) * (w : ℝ≥0∞) ^ additiveFastDegree μ ≤ snorm T w s := by
  unfold snorm
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  have hd : (d : Fin n → ℕ) ∈ T := by
    simpa [d] using hμ
  have hds : d ∈ {e : Fin n →₀ ℕ | (e : Fin n → ℕ) ∈ T} := hd
  calc
    _ = ({e : Fin n →₀ ℕ | (e : Fin n → ℕ) ∈ T}.indicator
        (fun e => (‖MvPowerSeries.coeff e s‖₊ : ℝ≥0∞) * expWeight w e) d) := by
      rw [Set.indicator_of_mem hds]
      simp [d, cf, expWeight, Finsupp.coe_equivFunOnFinite_symm]
    _ ≤ ∑' e : Fin n →₀ ℕ,
        {e : Fin n →₀ ℕ | (e : Fin n → ℕ) ∈ T}.indicator
          (fun e => (‖MvPowerSeries.coeff e s‖₊ : ℝ≥0∞) * expWeight w e) e :=
      ENNReal.le_tsum d

end Hilbert16.MixedLayers
