import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Lipschitz bounds on the doubled chart ball

Background functions and clock remainders of `(fastChartData A)` are Lipschitz on the closed ball
of radius `2 κ.radius` about the ordinary germ.
Source: `08-mixed.tex:100–127,1140–1151`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem lipschitz_on_closedBall {c : ComplexSpace n} {R : ℝ} {U : Set (ComplexSpace n)}
    {f : ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f U) (hsub : Metric.closedBall c R ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall c R, ∀ w' ∈ Metric.closedBall c R,
        ‖f w - f w'‖ ≤ L * ‖w - w'‖ := by
  let s := Metric.closedBall c R
  have hs : IsCompact s := isCompact_closedBall _ _
  have hderivCont : ContinuousOn (fderiv ℂ f) s := hf.fderiv.continuousOn.mono hsub
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hderivCont
  let L : ℝ := max M 0 + 1
  have hML : M ≤ L := by dsimp [L]; linarith [le_max_left M 0]
  have hLpos : 0 < L := by dsimp [L]; linarith [le_max_right M 0]
  have hderivBound : ∀ w ∈ s, ‖fderiv ℂ f w‖ ≤ L := fun w hw => (hM w hw).trans hML
  refine ⟨L, hLpos.le, fun w hw w' hw' => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := f) (s := s) (𝕜 := ℂ)
    (fun z hz => (hf z (hsub hz)).differentiableAt) hderivBound (convex_closedBall _ _) hw' hw

theorem smallCentral_background_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (l : Fin m) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
            L * ‖w - w'‖ := by
  apply lipschitz_on_closedBall ((fastExtension D).background_analytic l)
  intro w hw
  have hw4 : w ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
    Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hw
  have h := κ.ball_inside hw4
  simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at h
  exact h.1.1.1

theorem smallCentral_clock_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (i : Fin 2) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius),
          ‖((fastChartData A).clock i).value w - ((fastChartData A).clock i).value w'‖ ≤
            L * ‖w - w'‖ := by
  apply lipschitz_on_closedBall ((fastChartData A).clock i).analytic
  intro w hw
  have hw4 : w ∈ Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) :=
    Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hw
  have h := κ.ball_inside hw4
  simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at h
  fin_cases i
  · exact h.1.1.2
  · exact h.1.2

end Hilbert16.MixedLayers
