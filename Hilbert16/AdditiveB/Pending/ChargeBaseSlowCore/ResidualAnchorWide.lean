import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.Pending.AnchorComparison
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualCongr
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Neighbouring outer moduli of the residual coefficients at complex inner points -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Outer moduli `R₁ ≤ R₂` change the residual coefficients of one tail request by `M ν e^{-c R₁}` at every point of the polygon of
`R₁` of modulus at most `R₁`, with majorants summable on the fixed side of the request (no joint fast-series convergence is
asserted, `AdditiveLibraries.lean`). This is `residual_anchor_comparison` (Pending/AnchorComparison.lean): such points lie in the low
region `2 |im w| < factor R₁ - |re w|`, at vertex depth `factor R₁ - |re w| ≥ R₁`.
Source: `06-additive.tex:247–281,594–604,696–726`. -/
theorem residual_anchor_wide {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (kind : Bool)
    (r : AdditiveBTailRequest S) :
    ∃ (c : ℝ) (M : (Fin r.dimension → ℕ) → ℝ), 0 < c ∧ (∀ ν, 0 ≤ M ν) ∧
      Summable (fun ν => M ν * (T.fastRadius / 2) ^ additiveFastDegree ν) ∧
      ∀ (upper : Bool) (q₀ R₁ R₂ : ℝ) (z w : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ)
        (ν : Fin r.dimension → ℕ),
      T.geometry.threshold < q₀ → 4 * q₀ < R₁ → R₁ ≤ R₂ →
      z ∈ T.geometry.innerRoom upper q₀ R₁ →
      w ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle T.geometry.tilt q₀ R₁ upper →
      ‖w‖ ≤ R₁ →
      a ∈ radialProfileBox S.slow (complexify S.parameterCenter) T.profileRadius T.parameterRadius R₂ →
      ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius / 4 →
        ‖residualCoefficientOf T kind upper q₀ R₁ (r.index ν) ((z, w, a), u) -
            residualCoefficientOf T kind upper q₀ R₂ (r.index ν) ((z, w, a), u)‖ ≤
          M ν * Real.exp (-(c * R₁)) := by
  obtain ⟨c, M, hc, hM, hsum, hcmp⟩ := residual_anchor_comparison T kind r
  refine ⟨c, M, hc, hM, hsum, ?_⟩
  intro upper q₀ R₁ R₂ z w a u ν hq h4 hRR hz hw hwR ha hu
  have hq0 : 0 < q₀ := by linarith [T.geometry.threshold_large]
  have hR₁ : 0 < R₁ := by linarith
  have hf := T.geometry.factor_large
  have hre : |w.re| ≤ R₁ := (Complex.abs_re_le_norm w).trans hwR
  have him : |w.im| ≤ R₁ := (Complex.abs_im_le_norm w).trans hwR
  have hdepth : R₁ ≤ T.geometry.factor * R₁ - |w.re| := by nlinarith
  have hlow : w ∈ residualLowRegion T.geometry upper q₀ R₁ := ⟨hw, by nlinarith⟩
  have h := hcmp upper q₀ R₁ R₂ hq h4 hRR z hz w hlow a ha u hu ν
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hM ν))
  unfold residualVertexDepth
  nlinarith

end Hilbert16.AdditiveB
