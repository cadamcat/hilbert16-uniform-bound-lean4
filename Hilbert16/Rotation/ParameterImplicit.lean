import Hilbert16.Flows.AnalyticImplicit
/-! # Analytic scalar implicit functions with several parameters -/

noncomputable section

open Filter
open scoped Topology

universe u

namespace Hilbert16.Rotation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A real analytic scalar equation with nonzero derivative in its second variable has a local
analytic root function in the first variable. -/
theorem exists_analytic_parameter_root
    {f : E × ℝ → ℝ} {u : E × ℝ}
    (hf : AnalyticAt ℝ f u)
    (hinv : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible)
    (hzero : f u = 0) :
    ∃ τ : E → ℝ, AnalyticAt ℝ τ u.1 ∧ τ u.1 = u.2 ∧
      ∀ᶠ s in 𝓝 u.1, f (s, τ s) = 0 := by
  let df := hf.hasStrictFDerivAt
  let φ := df.implicitFunctionDataOfProdDomain hinv
  let τ := df.implicitFunctionOfProdDomain hinv
  have hprod : AnalyticAt ℝ φ.prodFun φ.pt := by
    change AnalyticAt ℝ (fun z : E × ℝ => (f z, z.1)) u
    exact hf.prod analyticAt_fst
  have huncurry :=
    Hilbert16.Flows.ImplicitFunctionData.analyticAt_implicitFunction_uncurry φ hprod
  have hproject : AnalyticAt ℝ
      (fun z : ℝ × E => (φ.implicitFunction.uncurry z).2) (f u, u.1) := by
    exact AnalyticAt.comp (g := fun z : E × ℝ => z.2)
      (f := φ.implicitFunction.uncurry) (x := (f u, u.1))
      (analyticAt_snd (𝕜 := ℝ) (p := φ.implicitFunction.uncurry (f u, u.1))) huncurry
  have hparam : AnalyticAt ℝ (fun s : E => (f u, s)) u.1 :=
    analyticAt_const.prod analyticAt_id
  have hτ' : AnalyticAt ℝ (fun s => (φ.implicitFunction (f u) s).2) u.1 := by
    change AnalyticAt ℝ
      ((fun z : ℝ × E => (φ.implicitFunction.uncurry z).2) ∘
        fun s : E => (f u, s)) u.1
    exact AnalyticAt.comp (g := fun z : ℝ × E => (φ.implicitFunction.uncurry z).2)
      (f := fun s : E => (f u, s)) (x := u.1) hproject hparam
  have hτ : AnalyticAt ℝ τ u.1 := by
    change AnalyticAt ℝ (fun s => (φ.implicitFunction (f u) s).2) u.1
    exact hτ'
  have hbase : φ.implicitFunction (f u) u.1 = u := by
    simpa [φ, df] using φ.implicitFunction_apply_image.self_of_nhds
  have hτbase : τ u.1 = u.2 := by
    change (φ.implicitFunction (f u) u.1).2 = u.2
    rw [hbase]
  have hroot : ∀ᶠ s in 𝓝 u.1, f (s, τ s) = f u := by
    simpa [τ] using df.eventually_apply_implicitFunctionOfProdDomain hinv
  refine ⟨τ, hτ, hτbase, ?_⟩
  filter_upwards [hroot] with s hs
  simpa [hzero] using hs


end Hilbert16.Rotation
