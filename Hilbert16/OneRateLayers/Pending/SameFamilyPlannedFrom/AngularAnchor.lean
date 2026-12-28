import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
noncomputable section

namespace Hilbert16.OneRateLayers.PlannedFrom

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Use the left cut of the covered tail as the beginning of the new
working window. Continuity of the comparisons retains the first seed time
even when it coincides with the original endpoint.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77. -/
theorem coverage_anchor {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (j : Fin m)
    (H : RateThreshold m) (hH : ∀ e ∈ H.comparisons, ChartComparison e)
    (s : ℝ) (hs : T.geometry.commonStart ≤ s)
    (cut : ∀ u, T.geometry.commonStart < u → (margin H).Ready T.path u → s < u) :
    ∃ a : ℝ, T.workingAnchor ≤ a ∧ s = a - R.backstep ∧
      ∀ u, T.InWindow (margin H) u → a - R.backstep ≤ u := by
  refine ⟨s + R.backstep, sub_le_iff_le_add.mp (T.geometry_backstep ▸ hs),
    (add_sub_cancel_right s R.backstep).symm, ?_⟩
  intro u hu
  rw [add_sub_cancel_right]
  have hstart : T.geometry.commonStart ≤ u := T.geometry_backstep.trans_le hu.1
  by_contra! h
  obtain ⟨v, huv, hvs⟩ := exists_between h
  apply hvs.not_ge
  refine (cut v (hstart.trans_lt huv) ?_).le
  intro e he
  refine (hu.2 e he).trans ?_
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  have reg := comparison_regular T d (hH d hd)
  apply le_of_tendsto (reg.1.continuousAt.continuousWithinAt :
    Tendsto (d.1.eval T.path) (𝓝[>] u) (𝓝 (d.1.eval T.path u)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds huv)]
    with x hx hxv
  exact reg.2.1 (hstart.trans_lt hx) (hstart.trans_lt huv) (le_of_lt hxv)

end Hilbert16.OneRateLayers.PlannedFrom
