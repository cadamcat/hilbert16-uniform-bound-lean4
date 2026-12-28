import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundReal
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/- Proof sketch. `contDiff_iff_contDiffAt.2`: at `u`, `chartBackground_re_contDiffOn E (c := u - 1)
(fun v _ => hf v) l` (Pending/ChartBackgroundReal.lean:16) is `ContDiffOn ℝ ⊤` on `Ioi (u - 1)`, a
neighbourhood of `u` (`Ioi_mem_nhds`, `u - 1 < u`), so `ContDiffOn.contDiffAt` gives `ContDiffAt`. Here `⊤ = ω`
(analytic); the hypothesis is analytic on the whole line, so no cutoff is involved. -/
/-- Along an ordinary function analytic with values in the chart domain on the whole real line, the
real parts of the chart backgrounds are analytic on the whole line. -/
theorem chartBackground_re_contDiff {n m k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C) {f : ℂ → ComplexSpace n}
    (hf : ∀ u : ℝ, f u ∈ E.domain ∧ AnalyticAt ℂ f u) (l : Fin m) :
    ContDiff ℝ ⊤ (fun u : ℝ => (E.background (f u) l).re) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hu : u - 1 < u := by norm_num
  have hmem : Ioi (u - 1) ∈ 𝓝 u := Ioi_mem_nhds hu
  exact (chartBackground_re_contDiffOn E (c := u - 1) (fun v _ => hf v) l).contDiffAt hmem

end Hilbert16.OneRateLayers.PathSupply
