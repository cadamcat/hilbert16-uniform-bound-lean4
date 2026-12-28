import Mathlib.Analysis.Analytic.Constructions
/-!
# Analytic coordinates for transverse return maps

An analytic flow, section, return time, and section coordinate compose to an analytic return
coordinate. The return-time regularity is supplied separately by an implicit-function argument.
-/

noncomputable section

namespace Hilbert16.Flows

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The state reached by an analytic flow at an analytic time from an analytic section is analytic
in the section parameter. -/
theorem analyticAt_flowAlongAnalyticSection
    (flow : ℝ × E → E) (sec : ℝ → E) (returnTime : ℝ → ℝ) (r₀ : ℝ)
    (hflow : AnalyticAt ℝ flow (returnTime r₀, sec r₀))
    (hsection : AnalyticAt ℝ sec r₀) (hreturnTime : AnalyticAt ℝ returnTime r₀) :
    AnalyticAt ℝ (fun r => flow (returnTime r, sec r)) r₀ := by
  exact AnalyticAt.comp₂ hflow hreturnTime hsection

/-- An analytic coordinate of the state returned to an analytic section is analytic. -/
theorem analyticAt_poincareReturnCoordinate
    (flow : ℝ × E → E) (sec : ℝ → E) (coordinate : E → ℝ)
    (returnTime : ℝ → ℝ) (r₀ : ℝ)
    (hflow : AnalyticAt ℝ flow (returnTime r₀, sec r₀))
    (hsection : AnalyticAt ℝ sec r₀) (hcoordinate :
      AnalyticAt ℝ coordinate (flow (returnTime r₀, sec r₀)))
    (hreturnTime : AnalyticAt ℝ returnTime r₀) :
    AnalyticAt ℝ (fun r => coordinate (flow (returnTime r, sec r))) r₀ := by
  exact AnalyticAt.comp (g := coordinate) (f := fun r => flow (returnTime r, sec r))
    (x := r₀) hcoordinate
    (analyticAt_flowAlongAnalyticSection flow sec returnTime r₀ hflow hsection hreturnTime)

end Hilbert16.Flows
