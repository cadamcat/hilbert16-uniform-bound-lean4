import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FringeScaleBounds
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalGain
/-! # A common lower threshold for real fringe scales -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- The real owning scale exceeds any fixed constant uniformly on the family's complete
fringes, using only the named logarithm comparisons and the fifth-degree side buffer. -/
theorem eventually_fringe_scale_ge {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι) (B : ℝ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).fringe →
        H.Ready (T.test i).path z.re →
          B ≤ (((T.test i).geometry.determination sign j).scale j z).re := by
  obtain ⟨L₀, hL₀, hlarge⟩ := exists_polynomial_gain_threshold 1 T.commonBound zero_lt_one
    T.commonBound_positive 5 B
  let H : RateThreshold m := ⟨T.threshold.comparisons.map (fun q => (q.1, max q.2 L₀))⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact ⟨q, hq, rfl⟩
  intro i sign j z hz hready
  obtain ⟨q, hq, hqe⟩ := T.logarithm_comparisons j
  have hr := hready (q.1, max q.2 L₀) (List.mem_map.mpr ⟨q, hq, rfl⟩)
  change max q.2 L₀ ≤ q.1.eval (T.test i).path z.re at hr
  rw [hqe] at hr
  change max q.2 L₀ ≤ (T.test i).path.referenceLog j z.re at hr
  have hB := hlarge _ ((le_max_right _ _).trans hr)
  simp only [one_mul] at hB
  exact hB.trans (fringe_scale_lower (T.test i).geometry hz T.commonBound_positive (T.geometry_bound i))

end Hilbert16.MixedLayers.ChargeLeadTransition
