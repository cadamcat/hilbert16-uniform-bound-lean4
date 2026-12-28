import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.Sources.AllRoomScales
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CostLarge
import Hilbert16.MixedLayers.Weighted.Pending.Sources.NormalizationLoss
import Hilbert16.MixedLayers.Weighted.Pending.Sources.RawLoss
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyForallList
import Hilbert16.OneRateLayers.Pending.EventuallyMap
/-! # Common numerical loss events for all admissible cutoff nodes -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart.SourceFactory

theorem point_loss_event (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array) (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E i))
    (ε : ℝ) (hε : 0 < ε) :
    EventuallyInThreshold T fun K H => 0 ≤ K ∧ ∀ (r : Fin m), r ∉ Set.range F.freeNode →
      ∀ i sign (j : Fin m) z, r < j → (∀ l, l < j → F.coefficient r l = 0) →
      z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
      ∀ cos : Option (Fin m), (∀ l, cos = some l → j ≤ l) →
      (1 ≤ ε * mechanismCost X.extension r cos ((T.test i).input z)) ∧
      (∀ sign' α', (X.plan array R).working.RequestedMainLabel sign' α' →
        ∀ wd ∈ (X.plan array R).working.derivatives, z ∈ (E i).lossDomain sign' α' →
          logPlusNorm (((E i).raw sign' α').jet wd z) ≤
            ε * mechanismCost X.extension r cos ((T.test i).input z) + K) ∧
      (∀ q (hq : q ∈ (X.plan array R).working.normalizations), q.band = j →
        ∀ wd ∈ (X.plan array R).working.derivatives,
          logPlusNorm ((chartNormalization (E i) sign q).jet wd z) ≤
            ε * mechanismCost X.extension r cos ((T.test i).input z) + K) ∧
      (∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((T.test i).geometry.room sign' j').domain →
        |(((T.test i).geometry.determination sign' j').scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
            ε * mechanismCost X.extension r cos ((T.test i).input z) + K) := by
  let P : Fin m → ℝ → RateThreshold m → Prop := fun r K H =>
    r ∉ Set.range F.freeNode → ∀ i sign (j : Fin m) z,
      r < j → (∀ l, l < j → F.coefficient r l = 0) →
      z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
      ∀ cos : Option (Fin m), (∀ l, cos = some l → j ≤ l) →
      (1 ≤ ε * mechanismCost X.extension r cos ((T.test i).input z)) ∧
      (∀ sign' α', (X.plan array R).working.RequestedMainLabel sign' α' →
        ∀ wd ∈ (X.plan array R).working.derivatives, z ∈ (E i).lossDomain sign' α' →
          logPlusNorm (((E i).raw sign' α').jet wd z) ≤
            ε * mechanismCost X.extension r cos ((T.test i).input z) + K) ∧
      (∀ q (hq : q ∈ (X.plan array R).working.normalizations), q.band = j →
        ∀ wd ∈ (X.plan array R).working.derivatives,
          logPlusNorm ((chartNormalization (E i) sign q).jet wd z) ≤
            ε * mechanismCost X.extension r cos ((T.test i).input z) + K) ∧
      (∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((T.test i).geometry.room sign' j').domain →
        |(((T.test i).geometry.determination sign' j').scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
            ε * mechanismCost X.extension r cos ((T.test i).input z) + K)
  have heach : ∀ r ∈ List.finRange m, EventuallyInThreshold T (P r) := by
    intro r _
    by_cases hr : r ∈ Set.range F.freeNode
    · refine ⟨0, ⟨[]⟩, by simp, ?_⟩
      intro K H _ _ hnot
      exact (hnot hr).elim
    · have he := eventuallyInThreshold_and T (cost_large X.extension T hrooms r hr ε hε)
        (eventuallyInThreshold_and T (raw_loss_at_cost X array harray R T hrooms seed E hE r hr ε hε)
          (eventuallyInThreshold_and T (normalization_loss_at_cost X array R T hrooms E r hr ε hε)
            (all_room_scale_loss X.extension T hrooms r hr ε hε)))
      exact eventuallyInThreshold_mono he (fun K H h => by
        intro _ i sign j z hrj hbefore hz hready cos hc
        exact ⟨h.1 i sign j z hrj hbefore hz hready cos hc,
          h.2.1 i sign j z hrj hbefore hz hready cos hc,
          h.2.2.1 i sign j z hrj hbefore hz hready cos hc,
          h.2.2.2 i sign j z hrj hbefore hz hready cos hc⟩)
  obtain ⟨K₀, H₀, hH₀, htail⟩ := eventuallyInThreshold_forall_mem T (List.finRange m)
    (fun r _ => P r) heach
  refine ⟨max 0 K₀, H₀, hH₀, ?_⟩
  intro K H hK hH
  refine ⟨(le_max_left _ _).trans hK, ?_⟩
  intro r
  exact htail K H ((le_max_right _ _).trans hK) hH r (List.mem_finRange r)

end MixedWeightedChart.SourceFactory

end Hilbert16.MixedLayers
