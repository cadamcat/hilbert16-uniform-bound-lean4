import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.Sources.RuleJet
import Hilbert16.MixedLayers.Weighted.Pending.Sources.Supported
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
/-! # Fixed numerical cutoff-rule losses -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart.SourceFactory

theorem rule_loss_bound (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (seed E : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E i))
    (c : Fin (n + k)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i sign (j : Fin m) z,
      z ∈ ((T.test i).geometry.room sign j).domain →
      ∀ wd ∈ (X.plan array R).working.derivatives,
        logPlusNorm (((E i).cutoff c).jet wd z) ≤ B := by
  obtain ⟨B₀, hB₀, hbound⟩ := coordinateRule_jet_bound c
    ((X.plan array R).working.derivatives.sup List.length)
  refine ⟨Real.log (max 1 B₀), Real.log_nonneg (le_max_left _ _), ?_⟩
  intro i sign j z hz wd hwd
  have hpre := planned_room_preimage X array R (T.test i) sign j hz
  have hjet := (hE i).cutoff_jet c (none : FlagLift F) wd z hpre
  have hb : ‖((E i).cutoff c).jet wd z‖ ≤ B₀ := by
    rw [hjet]
    exact hbound wd (Finset.le_sup hwd) ((T.test i).input z)
  unfold logPlusNorm
  exact Real.log_le_log (by positivity)
    (max_le (le_max_left 1 B₀) (hb.trans (le_max_right 1 B₀)))

end MixedWeightedChart.SourceFactory

end Hilbert16.MixedLayers
