import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.CauchyCost
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FringeScaleBounds
/-! # A common half-buffer bound for the Cauchy factors of a family -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- One common threshold absorbs every Cauchy factor of the explicit motion balls up to
the maximum requested derivative order into half of the owning real scale. -/
theorem eventually_family_cauchy_cost {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (N : ℕ) (ε C : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 1 ≤ C) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).fringe →
        H.Ready (T.test i).path z.re → ∀ q : ℕ, q ≤ N →
        1 / ((ε / (C * Real.exp ((T.test i).path.referenceLog j z.re + 1)) ^ (m + 1)) /
            ((q : ℝ) + 1)) ^ q ≤
          Real.exp ((((T.test i).geometry.determination sign j).scale j z).re / 2) := by
  let A := (N : ℝ) * Real.log ((N : ℝ) + 1) - (N : ℝ) * Real.log ε +
    (N : ℝ) * ((m : ℝ) + 1) * (Real.log C + 1)
  let c := (N : ℝ) * ((m : ℝ) + 1)
  obtain ⟨f₀, hf₀, hlarge⟩ := exists_affine_half_buffer A c T.commonBound T.commonBound_positive
  let H : RateThreshold m := ⟨T.threshold.comparisons.map (fun q => (q.1, max q.2 f₀))⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact ⟨q, hq, rfl⟩
  intro i sign j z hz hready q hq
  obtain ⟨e, he, heq⟩ := T.logarithm_comparisons j
  have hr := hready (e.1, max e.2 f₀) (List.mem_map.mpr ⟨e, he, rfl⟩)
  change max e.2 f₀ ≤ e.1.eval (T.test i).path z.re at hr
  rw [heq] at hr
  change max e.2 f₀ ≤ (T.test i).path.referenceLog j z.re at hr
  have hf : f₀ ≤ (T.test i).path.referenceLog j z.re := (le_max_right _ _).trans hr
  apply cauchy_cost_le_half_buffer m N q ε C _ _ hε hε1 hC (hf₀.trans hf) hq
  exact hlarge _ hf _
    (fringe_scale_lower (T.test i).geometry hz T.commonBound_positive (T.geometry_bound i))

end Hilbert16.MixedLayers.ChargeLeadTransition
