import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ChartDataRoomGerm
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
/-!
# The germ point lies in the ordinary domain of stable chart data

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}
  {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}

/- Proof sketch. `b ∈ Metric.ball b E.radius` (`Metric.mem_ball_self E.radius_positive`); apply `E.ball_domain`, `Y.clock.ball_domain`, `(Y.bounded j).ball_domain` (`complexify b = fun j => (b j : ℂ)` by definition), `Set.mem_iInter`. -/
/-- The complexified germ point lies in the common ordinary domain of stable chart data. -/
theorem germ_mem_stableChartData_ordinaryDomain (Y : StableChartData A E) :
    (fun j => (b j : ℂ)) ∈ Y.ordinaryDomain := by
  have hb : b ∈ Metric.ball b E.radius := Metric.mem_ball_self E.radius_positive
  rw [StableChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_inter_iff]
  refine ⟨⟨E.ball_domain b hb, Y.clock.ball_domain b hb⟩, ?_⟩
  rw [Set.mem_iInter]
  intro j
  exact (Y.bounded j).ball_domain b hb

end Hilbert16.OneRateLayers
