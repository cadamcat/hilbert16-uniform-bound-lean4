import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CurrentCost
import Hilbert16.MixedLayers.Weighted.Pending.Sources.RetainedScales
import Hilbert16.OneRateLayers.ChartResponse
/-! # Numerical lower bounds for cutoff costs -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Every valid dependent cutoff cost exceeds a fixed positive numerical level uniformly. -/
theorem cost_large (E : FlagChartExtension D)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ i, ChartTestRooms E (T.test i))
    (r : Fin m) (hr : r ∉ Set.range F.freeNode) (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun _K H => ∀ i sign (j : Fin m) z,
      r < j → (∀ l, l < j → F.coefficient r l = 0) →
      z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
      ∀ cos : Option (Fin m), (∀ l, cos = some l → j ≤ l) →
        1 ≤ δ * mechanismCost E r cos ((T.test i).input z) := by
  obtain ⟨K₀, H₀, hH₀, hcost⟩ := current_cost_small E T hrooms r hr δ hδ
  obtain ⟨Hr, hHr, hret⟩ := retained_scale_bounds E T hrooms
  refine ⟨K₀, ⟨H₀.comparisons ++ Hr.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · exact hHr e he
  · intro K H hK hH i sign j z hrj hbefore hz hready cos hc
    have hone := (hret H (fun e he => hH e (List.mem_append_right _ he))
      i sign j j le_rfl z hz hready).1
    exact hone.trans (hcost K H hK (fun e he => hH e (List.mem_append_left _ he))
      i sign j z hrj hbefore hz hready cos hc)

end Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory
