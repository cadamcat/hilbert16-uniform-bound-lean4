import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-!
# Real analyticity of the chart backgrounds on the packet domain
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/- Proof sketch. `C.background_analytic` on `C.ordinaryDomain` composed with the continuous linear ordinary projection; points of the real domain have ordinary part in `ball b E.radius ⊆ closedBall ⊆ C.ordinaryDomain` (`E.ball_inside`). -/
/-- The chart backgrounds are real analytic on the real packet domain. -/
theorem analyticOnNhd_flagRealBackground (E : FlagChartExtension C) (V : Set (Space k)) :
    AnalyticOnNhd ℝ (fun x : Space (n + k) => C.background (fun j => x (Fin.castAdd k j)))
      (flagRealDomain E V) := by
  apply AnalyticOnNhd.pi
  intro i x hx
  let ordinary : Space (n + k) → Space n := fun y j => y (Fin.castAdd k j)
  have hordinary : AnalyticAt ℝ ordinary x := by
    apply analyticAt_pi_iff.mpr
    intro j
    exact (ContinuousLinearMap.proj (Fin.castAdd k j) :
      Space (n + k) →L[ℝ] ℝ).analyticAt x
  have hxordinary : ordinary x ∈ C.ordinaryDomain :=
    E.ball_inside (Metric.ball_subset_closedBall hx.1)
  have hbackground : AnalyticAt ℝ C.background (ordinary x) :=
    C.background_analytic (ordinary x) hxordinary
  have hcomp : AnalyticAt ℝ (C.background ∘ ordinary) x := hbackground.comp hordinary
  have hcomponent := (analyticAt_pi_iff.mp hcomp) i
  simpa [ordinary, Function.comp_apply] using hcomponent

end Hilbert16.OneRateLayers
