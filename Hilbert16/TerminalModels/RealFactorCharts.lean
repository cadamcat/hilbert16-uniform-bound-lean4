import Mathlib.Analysis.Analytic.OfScalars
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.TerminalModels.AnalyticRootChart
/-! # Joint real analytic root charts of the actual prepared complex factor -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Filter
open scoped Topology

def complexifyLinear (n : ℕ) : Space n →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

@[simp] theorem complexifyLinear_apply {n : ℕ} (x : Space n) :
    complexifyLinear n x = complexify x := by
  ext i
  simp [complexifyLinear, complexify]

/-- The scalar factor's actual real restriction is jointly analytic in every
independent argument, including ordinary and state arguments. -/
theorem bounded_field_real_analytic {n : ℕ} (f : BoundedAnalyticField n)
    (c : Space n) (hc : complexify c ∈ f.domain) : AnalyticAt ℝ f.realValue c := by
  have hfc : AnalyticAt ℝ f.value (complexifyLinear n c) := by
    simpa only [complexifyLinear_apply] using (f.analytic _ hc).restrictScalars (𝕜 := ℝ)
  have hcomp : AnalyticAt ℝ (fun x => f.value (complexifyLinear n x)) c :=
    hfc.comp ((complexifyLinear n).analyticAt c)
  have hreal : AnalyticAt ℝ (fun x => Complex.reCLM (f.value (complexifyLinear n x))) c :=
    (Complex.reCLM.analyticAt _).comp hcomp
  have heq : (fun x => Complex.reCLM (f.value (complexifyLinear n x))) = f.realValue := by
    funext x
    simp [BoundedAnalyticField.realValue, complexify]
    rfl
  rwa [heq] at hreal

end Hilbert16.TerminalModels
