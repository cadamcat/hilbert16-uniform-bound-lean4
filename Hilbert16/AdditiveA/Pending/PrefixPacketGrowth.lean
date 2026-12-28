import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixPacketGrowthHolo
import Hilbert16.AdditiveA.Pending.PrefixPacketGrowthWeighted
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
/-!
# A remaining estimate of the additive prefix data
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/- Proof sketch (combination, no new estimate). Take `K₁, K₂` from
`additivePrefix_holomorphic_packetGrowth` (`Pending/PrefixPacketGrowthHolo.lean`) and
`additivePrefix_weighted_packetGrowth` (`Pending/PrefixPacketGrowthWeighted.lean`); `K_pref L :=
max (K₁ L) (K₂ L)`. For given `R Tf Ev L` take `H₁, H₂` and `H := ⟨H₁.comparisons ++ H₂.comparisons⟩`
(its comparisons come from `Tf.threshold` by either; `Ready` of the append gives both). For a
label case on `additiveWeightedBand hmodel G j.val`; the scale is nonnegative below the side
(`belowSide_scale_re_lower_local`, `PrefixValues.lean`), so the bound with `K₁ L` or `K₂ L` gives
the one with the max. As `rawRoomGrowthOn_of_cover_local` (`PrefixValues.lean:3302`). -/
/-- Post-lead family label growth (`j > additiveOuterLeadNode hmodel G`): bounds the
weighted finite-anchor and retired Taylor extractions `additivePrefixValue` on
arbitrary controlled families. On bands `i < j ≤ min (l, r)` where outer-anchor
bins overlap, neighboring finite anchors require the adjacent-anchor stability
estimate of `06-additive.tex:780–781, 970–976, 1449–1450` on `X.fringe`. -/
theorem additivePrefix_afterLead_packetGrowth (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) :
    ∃ K_pref : PacketRequest m n k b → ℝ,
      (∀ L, 0 ≤ K_pref L) ∧
      ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation
          ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
            (additiveMap_nodes_pos hmodel G))
          (Tf.test i))
        (L : PacketRequest m n k b),
        (∀ i, ChartBackgroundEvaluation
          (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
          (additiveMap_nodes_pos hmodel G) (Ev i)) →
        L.GrowthDemandRefines R →
        ∃ H : RateThreshold m,
          (∀ e ∈ H.comparisons, ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1) ∧
          ∀ idx sign (j : Fin m) (α : Space j.val),
            L.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
            additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α →
            ∀ w ∈ L.derivatives, ∀ z,
              z ∈ ((Tf.test idx).geometry.room sign j).belowSide →
              z ∈ (Ev idx).domain sign ⟨j.castSucc, α⟩ →
              H.Ready (Tf.test idx).path z.re →
              logPlusNorm (((Ev idx).raw sign ⟨j.castSucc, α⟩).jet w z) ≤
                K_pref L * (((Tf.test idx).geometry.determination sign j).scale j z).re := by
  obtain ⟨K₁, hK₁, h₁⟩ := additivePrefix_holomorphic_packetGrowth hmodel X G word
  obtain ⟨K₂, hK₂, h₂⟩ := additivePrefix_weighted_packetGrowth hmodel X G word
  refine ⟨fun L => max (K₁ L) (K₂ L), fun L => (hK₁ L).trans (le_max_left _ _), ?_⟩
  intro R ι Tf Ev L hbg hL
  obtain ⟨H₁, hH₁c, hH₁⟩ := h₁ R ι Tf Ev L hbg hL
  obtain ⟨H₂, hH₂c, hH₂⟩ := h₂ R ι Tf Ev L hbg hL
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he1 | he2
    · exact hH₁c e he1
    · exact hH₂c e he2
  · intro idx sign j α hlab hP w hw z hz admitted hr
    have hr1 : H₁.Ready (Tf.test idx).path z.re :=
      fun e he => hr e (List.mem_append_left _ he)
    have hr2 : H₂.Ready (Tf.test idx).path z.re :=
      fun e he => hr e (List.mem_append_right _ he)
    obtain ⟨hLj1, hbuf_re⟩ := belowSide_scale_re_lower_local (Tf.test idx) (Tf.geometry_bound idx) hz
    have hre_nn : 0 ≤ (((Tf.test idx).geometry.determination sign j).scale j z).re := by
      have hrp : 0 < Real.rpow ((Tf.test idx).path.referenceLog j z.re)
          ((Tf.test idx).geometry.sidePower + 1) := Real.rpow_pos_of_pos (by linarith) _
      exact (div_pos (Real.exp_pos _) (mul_pos Tf.commonBound_positive hrp)).le.trans hbuf_re
    by_cases hwb : additiveWeightedBand hmodel G j.val
    · exact (hH₂ idx sign j α hlab hP hwb w hw z hz admitted hr2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hre_nn)
    · exact (hH₁ idx sign j α hlab hP hwb w hw z hz admitted hr1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hre_nn)

end Hilbert16.AdditiveA
