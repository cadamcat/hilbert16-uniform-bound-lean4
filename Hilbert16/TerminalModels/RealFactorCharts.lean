import Mathlib.Analysis.Analytic.OfScalars
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnalyticRootChart
import Hilbert16.TerminalModels.StateEuler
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

/-- A simple root in the actual larger factor domain has a regular analytic
moving-root chart in all its original independent argument slots.
Source: 10-terminal.tex:199–211. -/
theorem bounded_field_moving_root {n : ℕ} (f : BoundedAnalyticField n)
    (j : Fin n) (c : Space n) (hc : complexify c ∈ f.domain)
    (hfc : f.realValue c = 0) (hsimple : fderiv ℝ f.realValue c (Pi.single j 1) ≠ 0) :
    ∃ root : Space n → ℝ, AnalyticAt ℝ root c ∧ root c = c j ∧
      (∀ x, root (zeroState j x) = root x) ∧
      ∀ᶠ x in 𝓝 c,
        f.realValue (Function.update x j (root x)) = 0 ∧
        fderiv ℝ f.realValue (Function.update x j (root x)) (Pi.single j 1) ≠ 0 ∧
        (f.realValue x = 0 ↔ x j = root x) :=
  analytic_moving_root f.realValue j c (bounded_field_real_analytic f c hc) hfc hsimple

#print axioms bounded_field_real_analytic
#print axioms bounded_field_moving_root

end Hilbert16.TerminalModels
