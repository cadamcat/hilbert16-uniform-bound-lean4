import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagSum
/-! # Restriction of joint coefficient functions to a flag -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

/-- Joint analytic coefficients restrict to analytic ordinary functions along a flag substitution.
Source: `08-mixed.tex:1377–1400`; `04-calculus.tex:1089–1144`. -/
theorem recipeCoefficient_analytic_comp (R : MixedTerminalRecipe a)
    (A : PrimitiveFlagMap (.mixed S C) D) (U : Set (Space a))
    (hR : ∀ sign p, AnalyticOnNhd ℝ (recipeCoefficientMap R sign p)
      {x : Space a × ℝ × ℝ | x.1 ∈ U}) (hb : A.boundedArguments b ∈ U) :
    ∀ sign p, AnalyticAt ℝ (mixedTermFunction R A sign p) b := by
  intro sign p
  have hbounded : AnalyticAt ℝ A.boundedArguments b :=
    A.bounded_analytic b D.ordinary_contains
  have hclock (i : Fin 2) :
      AnalyticAt ℝ (clockOrdinary (A.clockExpression i)) b := by
    cases hc : A.clockExpression i with
    | primary j =>
        simpa [clockOrdinary, hc] using
          (A.primary j).ordinary.analytic b D.ordinary_contains
    | ordinary v =>
        simpa [clockOrdinary, hc] using v.analytic b D.ordinary_contains
  let f : Space n → Space a × ℝ × ℝ := fun t =>
    (A.boundedArguments t,
      (clockOrdinary (A.clockExpression 0) t, clockOrdinary (A.clockExpression 1) t))
  have hf : AnalyticAt ℝ f b := by
    exact hbounded.prod ((hclock 0).prod (hclock 1))
  have hcoeff : AnalyticAt ℝ (recipeCoefficientMap R sign p) (f b) :=
    hR sign p (f b) hb
  have hcomp := AnalyticAt.comp (𝕜 := ℝ)
    (g := recipeCoefficientMap R sign p) (f := f) hcoeff hf
  change AnalyticAt ℝ
    (fun t => R.coefficient sign p (A.boundedArguments t)
      (clockOrdinary (A.clockExpression 0) t) (clockOrdinary (A.clockExpression 1) t)) b
  simpa [Function.comp_def, recipeCoefficientMap, f] using hcomp

end Hilbert16.MixedLayers
