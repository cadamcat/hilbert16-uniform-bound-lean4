import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.BackgroundJetsBounded
import Hilbert16.OneRateLayers.PlanRoom
/-!
# Chart background jets on the rooms of additive plans
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/- Proof sketch (port of `layerRequestPlan_background_bounded`, `OneRateLayers/LayerPlan.lean:187`). `exists_background_jets_bound
(additiveBaseExtension D) (additiveChartRadius_pos G) hball words` with `words := (additivePrefixPlan … R').working.derivatives` and
`hball : ball (complexify b) (2ρ) ⊆ (additiveBaseExtension D).domain`: from `ball_additiveChartRadius G` (radius `4ρ`, into
`(additiveBaseChartData G).ordinaryDomain`) and that domain's first component (`AdditiveChartData.ordinaryDomain`, the
`E.domain` conjunct, as in `isOpen_additiveChartData_ordinaryDomain`). The background of `additiveChartExtension G =
restrictChartExtension …` is the base background (definitional). Room: `fitPlanRoom_inside _ _
(isOpen_additivePlanRoom …) (germ_mem_additivePlanRoom …) hx` puts `complexOrdinaryPart x` in `additiveBoxRoom X
(additiveChartData G)`, so in `(additiveChartData G).ordinaryDomain ⊆ … ∩ ball (complexify b) ρ`
(`restrictAdditiveChartData_ordinaryDomain`). -/
/-- The jets of the chart backgrounds are bounded on the working ordinary rooms of the additive
plans. Source: `04-calculus.tex:90–158`. -/
theorem additivePrefixPlan_background_bounded (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (pd : AdditivePrefixData F n b) (R' : PacketRequest m n k b) :
    ∃ M : ℝ, ∀ l, ∀ w ∈ (additivePrefixPlan hmodel X G word pd R').working.derivatives,
      ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ (additivePrefixPlan hmodel X G word pd R').working.ordinary.larger →
        ‖complexIndependentJet w
          (fun y => (additiveChartExtension G).background (complexOrdinaryPart y) l) x‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_background_jets_bound (additiveBaseExtension D)
    (additiveChartRadius_pos G)
    (fun z hz => by
      have hz' : z ∈ Metric.ball (complexify b) (4 * additiveChartRadius G) :=
        Metric.ball_subset_ball (by nlinarith [additiveChartRadius_pos G]) hz
      exact (ball_additiveChartRadius G hz').1.1.1)
    (additivePrefixPlan hmodel X G word pd R').working.derivatives
  refine ⟨M, fun l w hw x hx => hM l w hw x ?_⟩
  have hroom := (fitPlanRoom_inside _ _
    (isOpen_additivePlanRoom hmodel X G word (additiveChartData G) pd _)
    (germ_mem_additivePlanRoom hmodel X G word (additiveChartData G) pd _) hx).1
  have hordinary := (restrictAdditiveChartData_ordinaryDomain
    (additiveBaseChartData G) (additiveChartRadius G) (additiveChartRadius_pos G)
    hroom.1).2
  change complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ))
    (additiveChartRadius G) at hordinary
  simpa only [additiveChartExtension, restrictChartExtension] using hordinary

end Hilbert16.AdditiveA
