import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Hilbert16.Preparation.Statements
/-!
# Analytic parameter slices

Fixing the initial coordinates gives an analytic map from the remaining
coordinate space into the full parameter space.
-/

namespace Hilbert16.Preparation

/-- The affine map adjoining fixed initial parameters is analytic everywhere. -/
theorem analyticAt_fixedParameters {k n : ℕ}
    (p : Space k) (y : Space n) :
    AnalyticAt ℝ (fun z : Space n => Fin.append p z) y := by
  apply analyticAt_pi_iff.mpr
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left] using
      (analyticAt_const (𝕜 := ℝ) (v := p i) (x := y))
  · simp only [Fin.append_right]
    exact (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ).analyticAt y

/-- An analytic function remains analytic on each fixed-parameter fiber domain. -/
theorem AnalyticOn.fixedParameters {k n : ℕ}
    {B : Set (Space (k + n))} {f : Space (k + n) → ℝ}
    (hf : AnalyticOn ℝ f B) (p : Space k) :
    AnalyticOn ℝ (fun y : Space n => f (Fin.append p y))
      {y : Space n | Fin.append p y ∈ B} := by
  exact hf.comp (fun y _ => (analyticAt_fixedParameters p y).analyticWithinAt)
    (fun _ hy => hy)

end Hilbert16.Preparation
