import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
/-!
# Analytic implicit functions

The local inverse from the implicit function theorem is analytic when its defining map is
analytic. This gives analytic hitting times for analytic section-crossing equations with an
invertible derivative in the time variable.
-/

noncomputable section

open Filter
open scoped Topology

universe u v w

namespace Hilbert16.Flows

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The implicit inverse of an analytic map is analytic near the base value. -/
theorem ImplicitFunctionData.analyticAt_implicitFunction_uncurry
    (φ : ImplicitFunctionData ℝ E F G)
    (hφ : AnalyticAt ℝ φ.prodFun φ.pt) :
    AnalyticAt ℝ φ.implicitFunction.uncurry (φ.prodFun φ.pt) := by
  obtain ⟨p, hpat⟩ := hφ
  obtain ⟨r, hpball⟩ := hpat
  let hp : HasFPowerSeriesAt φ.prodFun p φ.pt := hpball.hasFPowerSeriesAt
  let e : E ≃L[ℝ] F × G :=
    φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv
      φ.range_leftDeriv φ.range_rightDeriv φ.isCompl_ker
  have hderiv : fderiv ℝ φ.prodFun φ.pt = (e : E →L[ℝ] F × G) :=
    φ.hasStrictFDerivAt.hasFDerivAt.fderiv
  have hp1 : p 1 = (continuousMultilinearCurryFin1 ℝ E (F × G)).symm e := by
    apply (continuousMultilinearCurryFin1 ℝ E (F × G)).injective
    calc
      continuousMultilinearCurryFin1 ℝ E (F × G) (p 1) =
          fderiv ℝ φ.prodFun φ.pt := (HasFPowerSeriesAt.fderiv_eq hp).symm
      _ = (e : E →L[ℝ] F × G) := hderiv
      _ = continuousMultilinearCurryFin1 ℝ E (F × G)
          ((continuousMultilinearCurryFin1 ℝ E (F × G)).symm e) := by simp
  have hR : AnalyticAt ℝ φ.toOpenPartialHomeomorph.symm (φ.prodFun φ.pt) := by
    have hseries := φ.toOpenPartialHomeomorph.hasFPowerSeriesAt_symm
      φ.pt_mem_toOpenPartialHomeomorph_source hp hp1
    simpa using hseries.analyticAt
  rw [φ.implicitFunction_def, Function.uncurry_curry]
  exact hR

/-- A real analytic scalar equation with nonzero derivative in its second variable has a local
analytic root function in the first variable. -/
theorem exists_analytic_implicit_root
    {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ}
    (hf : AnalyticAt ℝ f u)
    (hinv : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible)
    (hzero : f u = 0) :
    ∃ τ : ℝ → ℝ, AnalyticAt ℝ τ u.1 ∧ τ u.1 = u.2 ∧
      ∀ᶠ s in 𝓝 u.1, f (s, τ s) = 0 := by
  let df := hf.hasStrictFDerivAt
  let φ := df.implicitFunctionDataOfProdDomain hinv
  let τ := df.implicitFunctionOfProdDomain hinv
  have hprod : AnalyticAt ℝ φ.prodFun φ.pt := by
    change AnalyticAt ℝ (fun z : ℝ × ℝ => (f z, z.1)) u
    exact hf.prod analyticAt_fst
  have huncurry :=
    Hilbert16.Flows.ImplicitFunctionData.analyticAt_implicitFunction_uncurry φ hprod
  have hproject : AnalyticAt ℝ
      (fun z : ℝ × ℝ => (φ.implicitFunction.uncurry z).2) (f u, u.1) := by
    exact AnalyticAt.comp (g := fun z : ℝ × ℝ => z.2)
      (f := φ.implicitFunction.uncurry) (x := (f u, u.1))
      (analyticAt_snd (𝕜 := ℝ) (p := φ.implicitFunction.uncurry (f u, u.1))) huncurry
  have hparam : AnalyticAt ℝ (fun s : ℝ => (f u, s)) u.1 :=
    analyticAt_const.prod analyticAt_id
  have hτ' : AnalyticAt ℝ (fun s => (φ.implicitFunction (f u) s).2) u.1 := by
    change AnalyticAt ℝ
      ((fun z : ℝ × ℝ => (φ.implicitFunction.uncurry z).2) ∘
        fun s : ℝ => (f u, s)) u.1
    exact AnalyticAt.comp (g := fun z : ℝ × ℝ => (φ.implicitFunction.uncurry z).2)
      (f := fun s : ℝ => (f u, s)) (x := u.1) hproject hparam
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

end Hilbert16.Flows
