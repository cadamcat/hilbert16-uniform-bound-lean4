import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
/-!
# The germ of a holomorphic chart background
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/- Proof sketch. `t ↦ (C.background t l : ℂ)` is real analytic at `b` (`C.background_analytic b C.ordinary_contains`, evaluation and `Complex.ofRealCLM`), so `ordinaryGermAt` is `ComplexOrdinaryGerm.ofFun` (`dif_pos`). The two functions agree on `Metric.ball b E.radius` (`E.real_agreement`), a neighborhood of `b`; conclude with `Germ.coe_eq` / `Filter.eventuallyEq_of_mem`. -/
/-- Restricted to real ordinary points, a holomorphic chart background has the germ of the chart background. -/
theorem flagBackground_germ (E : FlagChartExtension C) (l : Fin m) :
    ((fun t : Space n => E.background (complexify t) l : Space n → ℂ) : Germ (𝓝 b) ℂ) =
      ((ordinaryGermAt b (fun t => (C.background t l : ℂ)) : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) := by
  have hanalytic : AnalyticAt ℝ (fun t : Space n => (C.background t l : ℂ)) b := by
    exact ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt _).comp
      (((ContinuousLinearMap.proj l : Space m →L[ℝ] ℝ).analyticAt _).comp
        (C.background_analytic b C.ordinary_contains))
  have hordinary : ordinaryGermAt b (fun t => (C.background t l : ℂ)) =
      ComplexOrdinaryGerm.ofFun (fun t => (C.background t l : ℂ)) hanalytic := by
    simp [ordinaryGermAt, hanalytic]
  rw [hordinary]
  apply Germ.coe_eq.mpr
  exact Filter.eventuallyEq_of_mem
    (Metric.ball_mem_nhds b E.radius_positive)
    (fun t ht => E.real_agreement t ht l)

end Hilbert16.OneRateLayers
