import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorDisks
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.DeterminationSampleValues
import Hilbert16.Blueprint.Pending.CompleteInterpolationAllScales
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.PreparedNativeFamilyEstimates
import Hilbert16.CleanRoom.Calculus.PreparedNativeContourThresholds
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftStrip
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
/-! # Native angular controls for an exact ordinary family -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {R₁ : PacketRequest m n₁ k b₁}
  {ι : Type}

/-- The gap lower bound pays every fixed speed-gap threshold on the
same actual contour. Source: `02-flags.tex:366–387,581–619`. -/
theorem angularGeometry_speedGap_diverges {P : FreePath F} (G : AngularGeometry P) {i j : Fin m}
    (ordered : i < j) : Tendsto (fun u => P.rate i u - P.rate j u) atTop atTop := by
  refine tendsto_atTop.2 fun level => ?_
  filter_upwards [tendsto_atTop.1 (G.gap_diverges i j ordered) (level * G.constant),
    eventually_gt_atTop G.commonStart] with u gap past
  have atRoom : (G.room true i).start < u := (G.common_start true i).trans_lt past
  exact ((le_div_iff₀ G.constant_positive).mpr gap).trans (G.real_gap_bounds true i i j u atRoom ordered).1

end Hilbert16.CleanRoom
