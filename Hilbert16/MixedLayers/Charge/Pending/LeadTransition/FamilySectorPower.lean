import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FamilyScaleBounds
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FringeScaleBounds
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.SectorPowerThreshold
/-! # Common sector and power-clock thresholds on complete fringes -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- The common fifth-degree real buffer turns a fixed leading real-clock bound and an
exponential modulus bound into uniform inner-sector and power-clock estimates. -/
theorem eventually_family_sector_power {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (a K slope : ℝ) (ha : 0 < a) (hK : 1 ≤ K) (hslope : 0 ≤ slope) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).fringe →
        H.Ready (T.test i).path z.re → ∀ L : ℂ,
        a * (((T.test i).geometry.determination sign j).scale j z).re ≤ L.re →
        ‖L‖ ≤ K * Real.exp ((T.test i).path.referenceLog j z.re + 1) →
        slope * Real.log ‖L‖ < L.re ∧ ‖L‖ ≤ L.re ^ 2 := by
  obtain ⟨f₀, _, hlarge⟩ := exists_sector_power_threshold a T.commonBound K slope ha
    T.commonBound_positive hK hslope
  let H : RateThreshold m := ⟨T.threshold.comparisons.map (fun q => (q.1, max q.2 f₀))⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact ⟨q, hq, rfl⟩
  intro i sign j z hz hready L hreal hnorm
  obtain ⟨q, hq, hqe⟩ := T.logarithm_comparisons j
  have hr := hready (q.1, max q.2 f₀) (List.mem_map.mpr ⟨q, hq, rfl⟩)
  change max q.2 f₀ ≤ q.1.eval (T.test i).path z.re at hr
  rw [hqe] at hr
  change max q.2 f₀ ≤ (T.test i).path.referenceLog j z.re at hr
  apply hlarge _ ((le_max_right _ _).trans hr) L _ hnorm
  have hscale := mul_le_mul_of_nonneg_left
    (fringe_scale_lower (T.test i).geometry hz T.commonBound_positive (T.geometry_bound i)) ha.le
  simpa only [mul_div_assoc] using hscale.trans hreal

end Hilbert16.MixedLayers.ChargeLeadTransition
