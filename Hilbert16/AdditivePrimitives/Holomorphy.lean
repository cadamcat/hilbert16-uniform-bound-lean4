import Hilbert16.AdditivePrimitives.PolydiscCauchy
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
/-!
# Holomorphic orbit averages are analytic

A complex-differentiable function on an open subset of `ℂ^m` is analytic
(Cauchy's formula on polydiscs). Orbit averages of analytic functions are
therefore analytic.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Hilbert16.Blueprint

variable {m : ℕ}

theorem analyticOnNhd_of_differentiableOn_complexSpace {U : Set (ComplexSpace m)}
    (hU : IsOpen U) {f : ComplexSpace m → ℂ} (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U :=
  PolydiscCauchy.analyticOnNhd_of_differentiableOn_finite hU hf

theorem analyticOnNhd_torusIntegral {U : Set (ComplexSpace m)} {W : Fin m → ℤ}
    (hU : IsOpen U) (hinv : TorusInvariant W U) {κ : ℝ → ℂ} (hκ : Continuous κ)
    {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (torusIntegral W κ f) U :=
  analyticOnNhd_of_differentiableOn_complexSpace hU (differentiableOn_torusIntegral hU hinv hκ hf)

end Hilbert16.AdditivePrimitives
