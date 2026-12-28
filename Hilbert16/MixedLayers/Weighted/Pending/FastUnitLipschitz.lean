import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fastRatioUnit_analytic {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) :
    AnalyticOnNhd ℂ (g.ratioUnit (fastExtension D)) (fastExtension D).domain := by
  intro w hw
  unfold MixedUnbalancedGeometry.ratioUnit
  have hLead : AnalyticAt ℂ (fun z => (fastExtension D).background z (g.leadingNode 1)) w :=
    (fastExtension D).background_analytic (g.leadingNode 1) w hw
  have hOther : AnalyticAt ℂ
      (fun z => (fastExtension D).background z (g.leadingNode (otherMixedClock 1))) w :=
    (fastExtension D).background_analytic (g.leadingNode (otherMixedClock 1)) w hw
  have hRatio : AnalyticAt ℂ
      (fun z => (fastExtension D).background z g.ratioNode) w :=
    (fastExtension D).background_analytic g.ratioNode w hw
  exact analyticAt_const.mul (analyticAt_cexp.comp ((hLead.sub hOther).sub hRatio))

/- Proof sketch. The ratio unit is analytic on `(fastExtension D).domain`, since it is a constant times the exponential
of a linear combination of analytic backgrounds. The `3/2` closed ball lies in that domain by `κ.ball_inside` and
`κ.radius_pos`. On this compact ball, continuity bounds the function, and real `C¹` regularity on the domain gives a
Lipschitz constant by `ContDiffOn.exists_lipschitzOnWith`. -/
/-- The ratio unit is bounded and Lipschitz on the `3/2` closed chart ball. Source: `08-mixed.tex:120–126`. -/
theorem fastRatioUnit_lipschitz {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) :
    ∃ L U : ℝ, 0 ≤ L ∧ 1 ≤ U ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius),
        ‖g.ratioUnit (fastExtension D) w‖ ≤ U ∧
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius),
          ‖g.ratioUnit (fastExtension D) w - g.ratioUnit (fastExtension D) w'‖ ≤ L * ‖w - w'‖ := by
  let f : ComplexSpace n → ℂ := g.ratioUnit (fastExtension D)
  let B : Set (ComplexSpace n) :=
    Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius)
  have hBsub : B ⊆ (fastExtension D).domain := by
    intro w hw
    have hdist : dist w (fun i => (b i : ℂ)) ≤ 3 / 2 * κ.radius := by
      simpa [B, Metric.mem_closedBall] using hw
    have hball : w ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) := by
      rw [Metric.mem_ball]
      exact hdist.trans_lt (by nlinarith [κ.radius_pos])
    exact (κ.ball_inside hball).1.1.1
  have hAna : AnalyticOnNhd ℂ f (fastExtension D).domain := by
    simpa [f] using fastRatioUnit_analytic g
  have hBoundCont : ContinuousOn f B := hAna.continuousOn.mono hBsub
  have hBcompact : IsCompact B := by
    simpa [B] using isCompact_closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius)
  obtain ⟨M, hM⟩ := hBcompact.exists_bound_of_continuousOn hBoundCont
  have hAnaR : AnalyticOnNhd ℝ f (fastExtension D).domain := fun w hw =>
    (hAna w hw).restrictScalars (𝕜 := ℝ)
  have hCD : ContDiffOn ℝ (1 : WithTop ℕ∞) f (fastExtension D).domain :=
    hAnaR.contDiffOn_of_completeSpace (n := 1)
  have hSmooth : ContDiffOn ℝ (1 : WithTop ℕ∞) f B := hCD.mono hBsub
  have hBconvex : Convex ℝ B := by
    simpa [B] using convex_closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius)
  obtain ⟨K₁, hLip⟩ := hSmooth.exists_lipschitzOnWith (by norm_num) hBconvex hBcompact
  refine ⟨(K₁ : ℝ), max 1 M, by exact_mod_cast K₁.2, le_max_left _ _, ?_⟩
  intro w hw
  have hwB : w ∈ B := by simpa [B] using hw
  refine ⟨(hM w hwB).trans (le_max_right _ _), ?_⟩
  intro w' hw'
  have hw'B : w' ∈ B := by simpa [B] using hw'
  have hdist := hLip.dist_le_mul w hwB w' hw'B
  simpa [f, dist_eq_norm] using hdist

end Hilbert16.MixedLayers
