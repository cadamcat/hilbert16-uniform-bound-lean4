import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.BaseFlowLayerDeriv
/-!
# The layer trajectory on the strip
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `0 < A` from `h1` (`norm_nonneg`). `pi_norm_lt_iff`; `Fin.addCases`; `Fin.append_left/right`; `norm_mul`, `Complex.norm_exp`: `‖exp (-(a : ℂ) * D)‖ = Real.exp (-(a * D.re)) ≤ 1` since `a ≥ 0`, `D.re ≥ 0`; `‖exp (-(b : ℂ) * (q - D))‖ = Real.exp (-(b * (q.re - D.re))) ≤ 1`; `‖w.1 i‖ ≤ ‖w.1‖ < A` (`norm_le_pi_norm`). -/
/-- For fast times whose real part lies between zero and the real part of the clock, the layer trajectory is bounded by the larger amplitude bound. -/
theorem layerFastProfile_norm_lt (S : LayerSpec) {q D : ℂ} (hD0 : 0 ≤ D.re) (hD1 : D.re ≤ q.re)
    {A : ℝ} {w : LayerBoundedPoint S} (h1 : ‖w.1‖ < A) (h2 : ‖w.2.1‖ < A) :
    ‖layerFastProfile S q D w‖ < A := by
  have hA : 0 < A := lt_of_le_of_lt (norm_nonneg _) h1
  have hleft (i : Fin S.left.count) :
      ‖Complex.exp (-(S.left.weight i : ℂ) * D)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hweight : 0 ≤ (S.left.weight i : ℝ) := Nat.cast_nonneg _
    have harg : (-(S.left.weight i : ℂ) * D).re =
        -((S.left.weight i : ℝ) * D.re) := by
      simp [Complex.mul_re]
    rw [harg]
    exact neg_nonpos.mpr (mul_nonneg hweight hD0)
  have hright (i : Fin S.right.count) :
      ‖Complex.exp (-(S.right.weight i : ℂ) * (q - D))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hweight : 0 ≤ (S.right.weight i : ℝ) := Nat.cast_nonneg _
    have hgap : 0 ≤ (q - D).re := by
      rw [Complex.sub_re]
      exact sub_nonneg.mpr hD1
    have harg : (-(S.right.weight i : ℂ) * (q - D)).re =
        -((S.right.weight i : ℝ) * (q.re - D.re)) := by
      simp [Complex.mul_re, Complex.sub_re]
    rw [harg]
    exact neg_nonpos.mpr (mul_nonneg hweight (sub_nonneg.mpr hD1))
  rw [layerFastProfile]
  refine (pi_norm_lt_iff hA).2 ?_
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    calc
      ‖w.1 i * Complex.exp (-(S.left.weight i : ℂ) * D)‖
          = ‖w.1 i‖ * ‖Complex.exp (-(S.left.weight i : ℂ) * D)‖ := norm_mul _ _
      _ ≤ ‖w.1 i‖ * 1 := mul_le_mul_of_nonneg_left (hleft i) (norm_nonneg _)
      _ = ‖w.1 i‖ := mul_one _
      _ ≤ ‖w.1‖ := norm_le_pi_norm _ _
      _ < A := h1
  · rw [Fin.append_right]
    calc
      ‖w.2.1 i * Complex.exp (-(S.right.weight i : ℂ) * (q - D))‖
          = ‖w.2.1 i‖ * ‖Complex.exp (-(S.right.weight i : ℂ) * (q - D))‖ := norm_mul _ _
      _ ≤ ‖w.2.1 i‖ * 1 := mul_le_mul_of_nonneg_left (hright i) (norm_nonneg _)
      _ = ‖w.2.1 i‖ := mul_one _
      _ ≤ ‖w.2.1‖ := norm_le_pi_norm _ _
      _ < A := h2

end Hilbert16.OneRateLayers
