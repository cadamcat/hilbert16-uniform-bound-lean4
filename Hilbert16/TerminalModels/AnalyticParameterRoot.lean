import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Hilbert16.TerminalModels.AnalyticInverse
/-! # Analytic parameter roots over real and complex scalars -/

noncomputable section

namespace Hilbert16.TerminalModels

open Filter
open scoped Topology

universe u v w

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- The inverse of the full parameter-equation map gives an analytic root
with every parameter retained independently. -/
theorem analytic_parameter_root {f : E × F → F} {c : E × F}
    (hf : AnalyticAt 𝕜 f c)
    (hinv : (fderiv 𝕜 f c ∘L ContinuousLinearMap.inr 𝕜 E F).IsInvertible)
    (hzero : f c = 0) :
    ∃ τ : E → F, AnalyticAt 𝕜 τ c.1 ∧ τ c.1 = c.2 ∧
      ∀ᶠ p in 𝓝 c.1, f (p, τ p) = 0 := by
  let φ := hf.hasStrictFDerivAt.implicitFunctionDataOfProdDomain hinv
  let e : (E × F) ≃L[𝕜] (F × E) :=
    φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv
      φ.range_leftDeriv φ.range_rightDeriv φ.isCompl_ker
  have hprod : AnalyticAt 𝕜 φ.prodFun φ.pt := hf.prod analyticAt_fst
  have hd : fderiv 𝕜 φ.prodFun φ.pt = e.toContinuousLinearMap :=
    φ.hasStrictFDerivAt.hasFDerivAt.fderiv
  obtain ⟨g, hg, hgc, _, hright⟩ := analytic_inverse_at φ.prodFun φ.pt hprod e hd
  have hp : AnalyticAt 𝕜 (fun p : E => (f c, p)) c.1 :=
    analyticAt_const.prod analyticAt_id
  have hnear : ∀ᶠ p in 𝓝 c.1, φ.prodFun (g (f c, p)) = (f c, p) :=
    hp.continuousAt.tendsto.eventually hright
  have hg' : AnalyticAt 𝕜 g (f c, c.1) := hg
  have hcomp : AnalyticAt 𝕜 (fun p : E => g (f c, p)) c.1 := hg'.comp hp
  refine ⟨fun p => (g (f c, p)).2, analyticAt_snd.comp hcomp, ?_, ?_⟩
  · exact congrArg Prod.snd hgc
  · filter_upwards [hnear] with p hp
    have hfirst : (g (f c, p)).1 = p := congrArg Prod.snd hp
    have heq : f (g (f c, p)) = f c := congrArg Prod.fst hp
    have hpair : g (f c, p) = (p, (g (f c, p)).2) := Prod.ext hfirst rfl
    rw [hpair, hzero] at heq
    simpa only [hzero] using heq

omit [CompleteSpace 𝕜] [CharZero 𝕜] in
theorem scalar_map_invertible {L : 𝕜 →L[𝕜] 𝕜} (hL : L 1 ≠ 0) : L.IsInvertible := by
  rw [← ContinuousLinearMap.toSpanSingleton_apply_map_one (R₁ := 𝕜) L]
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton 𝕜 (L 1)⁻¹) ?_ ?_
  · rw [ContinuousLinearMap.toSpanSingleton_comp_toSpanSingleton]
    ext
    simp [smul_eq_mul, hL]
  · rw [ContinuousLinearMap.toSpanSingleton_comp_toSpanSingleton]
    ext
    simp [smul_eq_mul, hL]

#print axioms analytic_parameter_root
#print axioms scalar_map_invertible

end Hilbert16.TerminalModels
