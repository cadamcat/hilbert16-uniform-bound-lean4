import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# The joint norm as a limit over degrees
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

private def jointNormTerm {n : ℕ} (T : Set (Fin n → ℕ)) (w r : ℝ≥0)
    (f : StateSeries n) (p : ℕ × (Fin n →₀ ℕ)) : ℝ≥0∞ :=
  {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
    (fun d => (‖MvPowerSeries.coeff d (PowerSeries.coeff p.1 f)‖₊ : ℝ≥0∞) * expWeight w d)
    p.2 * (r : ℝ≥0∞) ^ p.1

private theorem jnorm_eq_tsum_jointNormTerm {n : ℕ} (T : Set (Fin n → ℕ))
    (w r : ℝ≥0) (f : StateSeries n) :
    jnorm T w r f = ∑' p : ℕ × (Fin n →₀ ℕ), jointNormTerm T w r f p := by
  unfold jnorm snorm jointNormTerm
  calc
    (∑' m : ℕ,
        (∑' d : Fin n →₀ ℕ,
          {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
            (fun d => (‖MvPowerSeries.coeff d (PowerSeries.coeff m f)‖₊ : ℝ≥0∞) *
              expWeight w d) d) * (r : ℝ≥0∞) ^ m) =
        ∑' m : ℕ, ∑' d : Fin n →₀ ℕ,
          {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
            (fun d => (‖MvPowerSeries.coeff d (PowerSeries.coeff m f)‖₊ : ℝ≥0∞) *
              expWeight w d) d * (r : ℝ≥0∞) ^ m := by
      congr 1
      funext m
      exact (ENNReal.tsum_mul_right).symm
    _ = ∑' p : ℕ × (Fin n →₀ ℕ),
          {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
            (fun d => (‖MvPowerSeries.coeff d (PowerSeries.coeff p.1 f)‖₊ : ℝ≥0∞) *
              expWeight w d) p.2 * (r : ℝ≥0∞) ^ p.1 :=
      (ENNReal.tsum_prod' (f := fun p : ℕ × (Fin n →₀ ℕ) =>
        {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
          (fun d => (‖MvPowerSeries.coeff d (PowerSeries.coeff p.1 f)‖₊ : ℝ≥0∞) *
            expWeight w d) p.2 * (r : ℝ≥0∞) ^ p.1)).symm

private theorem jointNormTerm_eq_of_degree_le {n : ℕ} {T : Set (Fin n → ℕ)}
    {w r : ℝ≥0} {f : StateSeries n} {D : ℕ} (p : ℕ × (Fin n →₀ ℕ))
    (hD : additiveFastDegree (⇑p.2) ≤ D) :
    jointNormTerm T w r f p = jointNormTerm (degLE T D) w r f p := by
  rcases p with ⟨m, d⟩
  have hD' : additiveFastDegree (⇑d) ≤ D := by simpa using hD
  by_cases hmem : ⇑d ∈ T <;> simp [jointNormTerm, degLE, hmem, hD']

/- Proof sketch. For each row, `snorm T w s = ⨆ D, snorm (degLE T D) w s` (monotone in `D`; every exponent lies in `degLE T D` for `D` large: `ENNReal.tsum` of indicators of an increasing union, or `snorm_le_of_degLE` style via `ENNReal.tsum_eq_iSup_sum` on finite sets of exponents). Then `jnorm T w r f = ⨆ D, jnorm (degLE T D) w r f`: finite partial sums over `m < M` commute with the monotone supremum (`ENNReal.finsetSum_iSup_nat` / `ENNReal.iSup_add_iSup_of_monotone`), and `ENNReal.tsum_eq_iSup_nat`. Conclude with `iSup_le h`. -/
/-- A bound on all degree truncations bounds the joint norm. -/
theorem jnorm_le_of_degLE {T : Set (Fin n → ℕ)} {w r : ℝ≥0} {f : StateSeries n} {C : ℝ≥0∞}
    (h : ∀ D, jnorm (degLE T D) w r f ≤ C) : jnorm T w r f ≤ C := by
  classical
  rw [jnorm_eq_tsum_jointNormTerm]
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro (F : Finset (ℕ × (Fin n →₀ ℕ)))
  let D : ℕ := F.sup (fun p : ℕ × (Fin n →₀ ℕ) => additiveFastDegree (⇑p.2))
  have hsum :
      (∑ p ∈ F, jointNormTerm T w r f p) =
        ∑ p ∈ F, jointNormTerm (degLE T D) w r f p := by
    apply Finset.sum_congr rfl
    intro p hp
    exact jointNormTerm_eq_of_degree_le p (by
      dsimp [D]
      exact Finset.le_sup (f := fun p : ℕ × (Fin n →₀ ℕ) => additiveFastDegree (⇑p.2)) hp)
  calc
    (∑ p ∈ F, jointNormTerm T w r f p) =
        ∑ p ∈ F, jointNormTerm (degLE T D) w r f p := hsum
    _ ≤ ∑' p : ℕ × (Fin n →₀ ℕ), jointNormTerm (degLE T D) w r f p :=
      ENNReal.sum_le_tsum F
    _ = jnorm (degLE T D) w r f := (jnorm_eq_tsum_jointNormTerm _ _ _ _).symm
    _ ≤ C := h D

end Hilbert16.MixedLayers
