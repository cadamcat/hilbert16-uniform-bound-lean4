import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped BigOperators ENNReal NNReal

private theorem summable_geom_fastDegree (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun ν : Fin n → ℕ => x ^ additiveFastDegree ν) := by
  induction n with
  | zero =>
      exact Summable.of_finite
  | succ n ih =>
      have hgeom : Summable (fun k : ℕ => x ^ k) := summable_geometric_of_lt_one hx0 hx1
      have hpair : Summable (fun p : ℕ × (Fin n → ℕ) =>
          x ^ p.1 * x ^ additiveFastDegree p.2) := by
        apply (summable_prod_of_nonneg (f := fun p : ℕ × (Fin n → ℕ) =>
          x ^ p.1 * x ^ additiveFastDegree p.2) (fun p =>
            mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hx0 _))).2
        constructor
        · intro k
          simpa using ih.mul_left (x ^ k)
        · have hsum : ∀ k : ℕ,
              (∑' ν : Fin n → ℕ, x ^ k * x ^ additiveFastDegree ν) =
                x ^ k * (∑' ν : Fin n → ℕ, x ^ additiveFastDegree ν) := by
            intro k
            rw [tsum_mul_left]
          rw [funext hsum]
          exact hgeom.mul_right _
      apply (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).summable_iff.mp
      convert hpair using 1
      ext p
      have hdeg : additiveFastDegree (Fin.cons p.1 p.2) =
          p.1 + additiveFastDegree p.2 := by
        simp [additiveFastDegree, Fin.sum_univ_succ]
      change x ^ additiveFastDegree (Fin.cons p.1 p.2) = _
      rw [hdeg, pow_add]

/-- A pointwise weighted bound with weight `w` on the indices of degree at most `D` bounds the norm with any smaller
weight `w'` on those indices by the same constant times a geometric sum.
Source: `08-mixed.tex:1094–1118`. -/
theorem snorm_degLE_le_of_pointwise {n : ℕ} (w' : ℝ≥0) {w C : ℝ} (hww : (w' : ℝ) < w) (hC : 0 ≤ C) (D : ℕ)
    (f : (Fin n → ℕ) → ℂ) (hf : ∀ ν, additiveFastDegree ν ≤ D → ‖f ν‖ * w ^ additiveFastDegree ν ≤ C) :
    snorm (degLE Set.univ D) w' (ser f) ≤
      ENNReal.ofReal (C * ∑' ν : Fin n → ℕ, ((w' : ℝ) / w) ^ additiveFastDegree ν) := by
  have hw : 0 < w := lt_of_le_of_lt (NNReal.coe_nonneg w') hww
  let r : ℝ := (w' : ℝ) / w
  have hr0 : 0 ≤ r := div_nonneg (NNReal.coe_nonneg w') hw.le
  have hr1 : r < 1 := by
    dsimp [r]
    exact (div_lt_iff₀ hw).2 (by simpa using hww)
  have hpow (k : ℕ) : w ^ k * r ^ k = (w' : ℝ) ^ k := by
    rw [← mul_pow]
    have hwr : w * r = (w' : ℝ) := by
      dsimp [r]
      field_simp
    rw [hwr]
  have hterm (ν : Fin n → ℕ) (hν : additiveFastDegree ν ≤ D) :
      ‖f ν‖ * (w' : ℝ) ^ additiveFastDegree ν ≤ C * r ^ additiveFastDegree ν := by
    calc
      ‖f ν‖ * (w' : ℝ) ^ additiveFastDegree ν =
          (‖f ν‖ * w ^ additiveFastDegree ν) * r ^ additiveFastDegree ν := by
            rw [mul_assoc, hpow]
      _ ≤ C * r ^ additiveFastDegree ν :=
        mul_le_mul_of_nonneg_right (hf ν hν) (pow_nonneg hr0 _)
  have hnonneg : ∀ ν : Fin n → ℕ, 0 ≤ C * r ^ additiveFastDegree ν :=
    fun ν => mul_nonneg hC (pow_nonneg hr0 _)
  have hsummable : Summable (fun ν : Fin n → ℕ => C * r ^ additiveFastDegree ν) :=
    (summable_geom_fastDegree n hr0 hr1).mul_left C
  calc
    snorm (degLE Set.univ D) w' (ser f) =
        ∑' d : Fin n →₀ ℕ, {d : Fin n →₀ ℕ | ⇑d ∈ degLE Set.univ D}.indicator
          (fun d => (‖MvPowerSeries.coeff d (ser f)‖₊ : ℝ≥0∞) *
            (w' : ℝ≥0∞) ^ additiveFastDegree ⇑d) d := rfl
    _ ≤ ∑' d : Fin n →₀ ℕ, ENNReal.ofReal (C * r ^ additiveFastDegree ⇑d) := by
      apply ENNReal.tsum_le_tsum
      intro d
      by_cases hd : ⇑d ∈ degLE Set.univ D
      · have hdeg : additiveFastDegree (⇑d) ≤ D := (show ⇑d ∈ Set.univ ∧
            additiveFastDegree (⇑d) ≤ D from by simpa [degLE] using hd).2
        have hbound := hterm (⇑d) hdeg
        have hboundENN :
            (‖f (⇑d)‖₊ : ℝ≥0∞) * (w' : ℝ≥0∞) ^ additiveFastDegree (⇑d) ≤
              ENNReal.ofReal (C * r ^ additiveFastDegree (⇑d)) := by
          rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
          apply ENNReal.ofReal_le_ofReal
          simpa [NNReal.coe_mul, NNReal.coe_pow] using hbound
        simpa [Set.indicator, hd, ser, MvPowerSeries.coeff_apply] using hboundENN
      · simp [Set.indicator, hd]
    _ = ∑' ν : Fin n → ℕ, ENNReal.ofReal (C * r ^ additiveFastDegree ν) := by
      rw [← (Finsupp.equivFunOnFinite).symm.tsum_eq]
      simp [Finsupp.coe_equivFunOnFinite_symm]
    _ = ENNReal.ofReal (C * ∑' ν : Fin n → ℕ, r ^ additiveFastDegree ν) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsummable, tsum_mul_left]
    _ = ENNReal.ofReal (C * ∑' ν : Fin n → ℕ,
          ((w' : ℝ) / w) ^ additiveFastDegree ν) := by rfl

end Hilbert16.MixedLayers
