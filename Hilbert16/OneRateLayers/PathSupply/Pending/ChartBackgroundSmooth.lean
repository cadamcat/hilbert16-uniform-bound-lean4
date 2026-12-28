import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/- Proof sketch. Componentwise (`contDiffOn_pi`): for each `l`, `fun z => E.background (f z) l`
is complex analytic at every `z` of the domain, as the composition of
`E.background_analytic l (f z) hz.2.2` with `hf z hz.2.1` (`AnalyticAt.comp`); analytic at every
point gives `ContDiffOn ℂ ⊤` (`AnalyticOnNhd.contDiffOn`), then restrict scalars to `ℝ`
(`ContDiffOn.restrict_scalars`). -/
/-- The chart backgrounds along a path are smooth on the domain of the chart
determination. -/
theorem chartBackground_contDiffOn (E : FlagChartExtension C) (P : FreePath F)
    {f : ℂ → ComplexSpace n} {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) :
    ContDiffOn ℝ ⊤ (fun z => E.background (f z)) (chartDomain E P f U) := by
  apply contDiffOn_pi.2
  intro l
  have han : AnalyticOnNhd ℂ (fun z => E.background (f z) l) (chartDomain E P f U) := by
    intro z hz
    exact AnalyticAt.comp
      (E.background_analytic l (f z) hz.2.2)
      (hf z hz.2.1)
  exact (han.contDiffOn_of_completeSpace).restrict_scalars ℝ

end Hilbert16.OneRateLayers.PathSupply
