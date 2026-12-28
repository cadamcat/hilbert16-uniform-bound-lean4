import Mathlib.Analysis.Analytic.OfScalars
import Hilbert16.MixedLayers.SmallChargeDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:691–705,1157–1165`.

The bounded scalar coefficients give the ofScalars formal multilinear series radius at least1. Identify its sum with the displayed tsum on a smaller ball and use its normalized iterated-derivative coefficient formula. Equivalently integrate the uniformly convergent series on a circle of radius1/2 and extract the single surviving Fourier mode. Constants: univariate bounded coefficients, no ordinary parameters; any radius strictly between0 and1 may be used. -/
theorem iteratedDeriv_tsum_pow_of_bounded (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ m, ‖a m‖ ≤ C) (m : ℕ) :
    iteratedDeriv m (fun z : ℂ => ∑' q : ℕ, a q * z ^ q) 0 / (m.factorial : ℂ) = a m := by
  let radius : ℝ := 1 / 2
  have hradius : 0 < radius := by norm_num [radius]
  let r : NNReal := ⟨radius, hradius.le⟩
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  let f : ℂ → ℂ := fun z => ∑' q : ℕ, a q * z ^ q
  have hrpos : 0 < r := hradius
  have hrad : (r : ENNReal) ≤ p.radius := by
    apply FormalMultilinearSeries.le_radius_of_bound p C
    intro n
    have hrpow : (r : ℝ) ^ n ≤ 1 := by
      change radius ^ n ≤ 1
      apply pow_le_one₀ hradius.le
      norm_num [radius]
    calc
      ‖p n‖ * (r : ℝ) ^ n = ‖a n‖ * (r : ℝ) ^ n := by
        simp [p]
      _ ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)
      _ ≤ C := by simpa using ha n
  have hradpos : 0 < p.radius := (ENNReal.coe_pos.mpr hrpos).trans_le hrad
  have hfsum : f = p.sum := by
    funext z
    simp [f, p, FormalMultilinearSeries.sum, mul_comm]
  have hpower : HasFPowerSeriesOnBall f p 0 (r : ENNReal) := by
    rw [hfsum]
    exact (p.hasFPowerSeriesOnBall hradpos).mono
      (ENNReal.coe_pos.mpr hrpos) hrad
  have hcoeff : iteratedDeriv m f 0 = (m.factorial : ℂ) * a m := by
    simpa [p, f, FormalMultilinearSeries.ofScalars_apply_eq,
      iteratedDeriv_eq_iteratedFDeriv] using (hpower.factorial_smul (1 : ℂ) m).symm
  rw [hcoeff]
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero]

end Hilbert16.MixedLayers
