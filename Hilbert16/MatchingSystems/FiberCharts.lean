import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.AnalyticImplicit
/-!
# Analytic charts of regular level sets

Near a point where an analytic map has surjective differential, its level set is the image
of an analytic map from a ball in the kernel of the differential. The inverse chart is the
kernel projection of the displacement.
-/

noncomputable section

namespace Hilbert16.MatchingSystems

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- An analytic chart of a regular level set. -/
theorem analytic_level_chart {n m : ℕ} {f : Space n → Space m} {O : Set (Space n)}
    (hO : IsOpen O) (hf : AnalyticOnNhd ℝ f O) {a : Space n} (ha : a ∈ O)
    (f' : Space n →L[ℝ] Space m) (hf' : fderiv ℝ f a = f')
    (hsurj : Function.Surjective f') :
    ∃ (π : Space n →L[ℝ] f'.ker) (ψ : f'.ker → Space n) (r : ℝ),
      0 < r ∧ (∀ v : f'.ker, π v = v) ∧ ψ 0 = a ∧
      AnalyticOnNhd ℝ ψ (Metric.ball 0 r) ∧
      (∀ s ∈ Metric.ball (0 : f'.ker) r, ψ s ∈ O ∧ f (ψ s) = f a) ∧
      ∀ ρ, 0 < ρ → ∃ N : Set (Space n), IsOpen N ∧ a ∈ N ∧
        ∀ y ∈ N, y ∈ O → f y = f a → π (y - a) ∈ Metric.ball 0 ρ ∧ ψ (π (y - a)) = y := by
  have hfa : AnalyticAt ℝ f a := hf a ha
  have hs : HasStrictFDerivAt f f' a := hf' ▸ hfa.hasStrictFDerivAt
  have hr : f'.range = ⊤ := (LinearMap.range_eq_top (f := (f' : Space n →ₗ[ℝ] Space m))).mpr hsurj
  have hker : f'.ker.ClosedComplemented :=
    f'.ker_closedComplemented_of_finiteDimensional_range
  let φ := hs.implicitFunctionDataOfComplemented f f' hr hker
  let π : Space n →L[ℝ] f'.ker := Classical.choose hker
  have hπ : ∀ v : f'.ker, π v = v := Classical.choose_spec hker
  have hright : ∀ y, φ.rightFun y = π (y - a) := fun y => rfl
  have hleft : ∀ y, φ.leftFun y = f y := fun y => rfl
  have hpt : φ.pt = a := rfl
  have hprodpt : φ.prodFun φ.pt = (f a, 0) := by
    simp [ImplicitFunctionData.prodFun_apply, hright, hleft, hpt]
  let ψ : f'.ker → Space n := fun s => φ.implicitFunction (f a) s
  -- analyticity of the chart at the base point
  have hprod : AnalyticAt ℝ φ.prodFun φ.pt := by
    change AnalyticAt ℝ (fun y => (f y, π (y - a))) a
    exact hfa.prod ((π.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  have hunc := Hilbert16.Flows.ImplicitFunctionData.analyticAt_implicitFunction_uncurry φ hprod
  have hψan : AnalyticAt ℝ ψ 0 := by
    have hin : AnalyticAt ℝ (fun s : f'.ker => (f a, s)) 0 :=
      analyticAt_const.prod analyticAt_id
    have h := AnalyticAt.comp_of_eq (g := Function.uncurry φ.implicitFunction) hunc hin
      hprodpt.symm
    exact h
  obtain ⟨r₁, hr₁, hψball⟩ := hψan.exists_ball_analyticOnNhd
  have hψ0 : ψ 0 = a := by
    have h := φ.implicitFunction_apply_image.self_of_nhds
    simpa [hright, hleft, hpt] using h
  -- the chart lies in the level set
  have htend : Tendsto (fun s : f'.ker => (f a, s)) (𝓝 0) (𝓝 (φ.prodFun φ.pt)) := by
    rw [hprodpt]
    exact tendsto_const_nhds.prodMk_nhds tendsto_id
  have hlevel : ∀ᶠ s in 𝓝 (0 : f'.ker), f (ψ s) = f a :=
    htend.eventually φ.leftFun_implicitFunction
  have hmem : ∀ᶠ s in 𝓝 (0 : f'.ker), ψ s ∈ O :=
    hψan.continuousAt.eventually_mem (by rw [hψ0]; exact hO.mem_nhds ha)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp (hlevel.and hmem)
  refine ⟨π, ψ, min r₁ r₂, lt_min hr₁ hr₂, hπ, hψ0, ?_, ?_, ?_⟩
  · exact fun s hs => hψball s (Metric.ball_subset_ball (min_le_left _ _) hs)
  · intro s hs
    have := hball₂ s (Metric.ball_subset_ball (min_le_right _ _) hs)
    exact ⟨this.2, this.1⟩
  · intro ρ hρ
    have hiff := φ.leftFun_eq_iff_implicitFunction
    have hsmall : ∀ᶠ y in 𝓝 a, π (y - a) ∈ Metric.ball (0 : f'.ker) ρ := by
      have hc : ContinuousAt (fun y : Space n => π (y - a)) a :=
        (π.continuous.comp (continuous_id.sub continuous_const)).continuousAt
      have h0 : π (a - a) = 0 := by simp
      exact hc.eventually_mem (by rw [h0]; exact Metric.ball_mem_nhds 0 hρ)
    obtain ⟨N, hNsub, hNopen, haN⟩ := mem_nhds_iff.mp (hiff.and hsmall)
    refine ⟨N, hNopen, haN, ?_⟩
    intro y hy _ hfy
    obtain ⟨h1, h2⟩ := hNsub hy
    refine ⟨h2, ?_⟩
    have := (h1.mp (by simpa [hleft, hpt] using hfy))
    simpa [hright, hleft, hpt] using this

end Hilbert16.MatchingSystems
