import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Hilbert16.Preparation.Statements
/-!
# Analyticity on the real slice

The real part of a complex analytic function restricts to a real analytic
function on the real coordinate subspace.
-/

namespace Hilbert16.Preparation

/-- Restricting the real part of a holomorphic function gives a real analytic function. -/
theorem analyticAt_realPart_realSlice {n : ℕ}
    {F : (Fin n → ℂ) → ℂ} {a : Space n}
    (hF : AnalyticAt ℂ F (fun j => (a j : ℂ))) :
    AnalyticAt ℝ (fun x : Space n => (F (fun j => (x j : ℂ))).re) a := by
  let J : Space n →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi (fun j => Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ))
  have hJ (x : Space n) : J x = fun j => (x j : ℂ) := by
    ext j
    rfl
  have hFr : AnalyticAt ℝ F (J a) := by
    simpa only [hJ] using hF.restrictScalars (𝕜 := ℝ)
  have hcomp : AnalyticAt ℝ (fun x => F (J x)) a :=
    hFr.comp (J.analyticAt a)
  have hreal : AnalyticAt ℝ (fun x : Space n => (F (J x)).re) a :=
    (Complex.reCLM.analyticAt (F (J a))).comp
      (f := fun x : Space n => F (J x)) (x := a) hcomp
  simpa only [hJ] using hreal

end Hilbert16.Preparation
