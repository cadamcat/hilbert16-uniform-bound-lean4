import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.FastRecipe
/-! # Analytic recipe coefficients from analytic endpoint coefficients -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

private def fastRecipeComplexify (d : ℕ) : Space d →L[ℝ] ComplexSpace d :=
  ContinuousLinearMap.pi fun i =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)

private def fastRecipeKernelPointMap (S : MixedSpec) :
    MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      MixedCoefficientPoint S := by
  let E := Space S.left.count
  let H := Space S.right.count
  let P := Space S.ordinaryDimension
  let Tail := E × H × ℝ × P
  let TailH := H × ℝ × P
  let TailP := ℝ × P
  let tailClock : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      (ℝ × Tail) := ContinuousLinearMap.snd ℝ ℝ (ℝ × Tail)
  let tail : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] Tail :=
    (ContinuousLinearMap.snd ℝ ℝ Tail).comp tailClock
  let left : _ →L[ℝ] E := (ContinuousLinearMap.fst ℝ E (H × ℝ × P)).comp tail
  let tailH : _ →L[ℝ] TailH := (ContinuousLinearMap.snd ℝ E TailH).comp tail
  let right : _ →L[ℝ] H := (ContinuousLinearMap.fst ℝ H TailP).comp tailH
  let tailP : _ →L[ℝ] TailP := (ContinuousLinearMap.snd ℝ H TailP).comp tailH
  let state : _ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ P).comp tailP
  let parameters : _ →L[ℝ] P := (ContinuousLinearMap.snd ℝ ℝ P).comp tailP
  exact ContinuousLinearMap.prod (fastRecipeComplexify S.left.count |>.comp left)
    (ContinuousLinearMap.prod (fastRecipeComplexify S.right.count |>.comp right)
      (ContinuousLinearMap.prod (Complex.ofRealCLM.comp state)
        (fastRecipeComplexify S.ordinaryDimension |>.comp parameters)))

private theorem fastRecipeKernelPointMap_apply (x : Space a)
    (C : MixedCertificate K S) :
    fastRecipeKernelPointMap S (C.layout x) = mixedKernelPoint C x := by
  rcases h : C.layout x with ⟨L, W, e, d, z, η⟩
  simp [fastRecipeKernelPointMap, fastRecipeComplexify, mixedKernelPoint,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, h]
  exact ⟨rfl, ⟨rfl, rfl⟩⟩

private def fastRecipeKernelPointCLM (C : MixedCertificate K S) :
    Space a →L[ℝ] MixedCoefficientPoint S :=
  (fastRecipeKernelPointMap S).comp C.layout.toContinuousLinearMap

private theorem fastRecipeKernelPointCLM_apply (C : MixedCertificate K S) (x : Space a) :
    fastRecipeKernelPointCLM C x = mixedKernelPoint C x := by
  simp [fastRecipeKernelPointCLM, fastRecipeKernelPointMap_apply]

/-- Local endpoint analyticity gives joint ordinary analyticity of the fast recipe.
Source: `08-mixed.tex:1130–1135,1377–1400`. -/
theorem fastRecipe_coefficient_analytic (C : MixedCertificate K S) (rE rv reta : ℝ)
    (hcoeff : ∀ degree tau ell q, AnalyticOnNhd ℂ (fastTerminalCoefficient S degree tau ell q)
      (mixedCoefficientBox S (2 * rE) (2 * rv) (2 * reta))) :
    ∀ sign p, AnalyticOnNhd ℝ (recipeCoefficientMap (mixedFastRecipe C) sign p)
      {x : Space a × ℝ × ℝ | x.1 ∈ fastRecipeRoom C rE rv reta} := by
  classical
  intro sign p
  let U : Set (Space a × ℝ × ℝ) :=
    {x | x.1 ∈ fastRecipeRoom C rE rv reta}
  let pointMap : Space a × ℝ × ℝ →L[ℝ] MixedCoefficientPoint S :=
    (fastRecipeKernelPointCLM C).comp (ContinuousLinearMap.fst ℝ (Space a) (ℝ × ℝ))
  have hpoint : AnalyticOnNhd ℝ (fun x : Space a × ℝ × ℝ => mixedKernelPoint C x.1) U := by
    have h := pointMap.analyticOnNhd U
    have heq : (fun x : Space a × ℝ × ℝ => pointMap x) =
        fun x => mixedKernelPoint C x.1 := by
      funext x
      simp [pointMap, fastRecipeKernelPointCLM_apply]
    change AnalyticOnNhd ℝ (fun x : Space a × ℝ × ℝ => pointMap x) U at h
    rw [heq] at h
    exact h
  change AnalyticOnNhd ℝ
    (fun x : Space a × ℝ × ℝ =>
      if ht : ∃ t : MixedFastRecipeIndex, mixedFastRecipeNumbering t = p then
        fastTerminalCoefficient S ht.choose.1 ht.choose.2.1 ht.choose.2.2.1 ht.choose.2.2.2
          (mixedKernelPoint C x.1)
      else 0) U
  by_cases ht : ∃ t : MixedFastRecipeIndex, mixedFastRecipeNumbering t = p
  · let t := ht.choose
    have hcoeff' : AnalyticOnNhd ℂ
        (fastTerminalCoefficient S t.1 t.2.1 t.2.2.1 t.2.2.2)
        (mixedCoefficientBox S (2 * rE) (2 * rv) (2 * reta)) :=
      hcoeff t.1 t.2.1 t.2.2.1 t.2.2.2
    have hcoeffR : AnalyticOnNhd ℝ
        (fastTerminalCoefficient S t.1 t.2.1 t.2.2.1 t.2.2.2)
        (mixedCoefficientBox S (2 * rE) (2 * rv) (2 * reta)) :=
      hcoeff'.restrictScalars (𝕜 := ℝ)
    have hcomp : AnalyticOnNhd ℝ
        (fun x : Space a × ℝ × ℝ =>
          fastTerminalCoefficient S t.1 t.2.1 t.2.2.1 t.2.2.2
            (mixedKernelPoint C x.1)) U := by
      apply hcoeffR.comp hpoint
      intro x hx
      exact hx
    simpa [ht, t] using hcomp
  · have hzero : AnalyticOnNhd ℝ (fun _ : Space a × ℝ × ℝ => (0 : ℂ)) U :=
      analyticOnNhd_const
    simpa [ht] using hzero

end Hilbert16.MixedLayers
