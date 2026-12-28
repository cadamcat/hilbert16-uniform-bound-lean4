import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-! # Chart backgrounds along holomorphic ordinary functions are holomorphic -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/- Sketch. `g := fun w => E.background (f w) l` is ℂ-differentiable at `z`:
`E.background_analytic l (f z) hz` composed with `hf` (`AnalyticAt.comp`). For a
ℂ-differentiable `g`, `fderiv ℝ g z v = deriv g z * v` (`HasDerivAt.hasFDerivAt` and
`restrictScalars`), so `fderiv ℝ g z 1 + I * fderiv ℝ g z I = g' + I * (g' * I) = 0`,
and `‖0‖ = 0 ≤ 0 * |z.im|`. -/
/-- A chart background along a holomorphic ordinary function has zero antiholomorphic
defect where the function stays in the chart domain. Source: 02-flags.tex:352–364,540–553. -/
theorem chartBackground_defect {n : ℕ} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (f : ℂ → ComplexSpace n) (l : Fin m) (z : ℂ)
    (hz : f z ∈ E.domain) (hf : AnalyticAt ℂ f z) :
    ‖fderiv ℝ (fun w => E.background (f w) l) z 1 +
      Complex.I * fderiv ℝ (fun w => E.background (f w) l) z Complex.I‖ ≤ 0 * |z.im| := by
  let g : ℂ → ℂ := fun w => E.background (f w) l
  have hanalytic : AnalyticAt ℂ g z := by
    exact (E.background_analytic l (f z) hz).comp hf
  have hreal := hanalytic.differentiableAt.hasFDerivAt.restrictScalars ℝ
  change ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ 0 * |z.im|
  rw [hreal.fderiv]
  change ‖(fderiv ℂ g z) 1 + Complex.I * (fderiv ℂ g z) Complex.I‖ ≤ 0 * |z.im|
  have hI : (fderiv ℂ g z) Complex.I = Complex.I * (fderiv ℂ g z) 1 := by
    simpa only [smul_eq_mul, mul_one] using (fderiv ℂ g z).map_smul Complex.I (1 : ℂ)
  rw [hI]
  have hzero : (fderiv ℂ g z) 1 + Complex.I * (Complex.I * (fderiv ℂ g z) 1) = 0 := by
    simp [← mul_assoc, Complex.I_mul_I]
  rw [hzero]
  simp

end Hilbert16.OneRateLayers.PathSupply
