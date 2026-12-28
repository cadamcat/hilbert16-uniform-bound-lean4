import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.RegionCalculus
/-! # Exact readings of the current width on a tail -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {N order power target : ℕ} {a : ℕ → Space N} {ρ σ : ℕ → ℝ} {slice : ℕ → Set (Space N)}
  {f g : ℕ → Space N → ℝ}

theorem NearIn.same_width (h : NearIn a ρ power slice order target f g) (eq : ρ =ᶠ[atTop] σ) :
    NearIn a σ power slice order target f g := by
  obtain ⟨c, K, hc, hK, bound⟩ := h
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [bound, eq] with i hi same
  simpa only [region, same] using hi

theorem GrowIn.same_width (h : GrowIn a ρ power slice order target f) (eq : ρ =ᶠ[atTop] σ) :
    GrowIn a σ power slice order target f := by
  obtain ⟨c, K, hc, hK, bound⟩ := h
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [bound, eq] with i hi same
  simpa only [region, same] using hi

#print axioms NearIn.same_width
#print axioms GrowIn.same_width

end Hilbert16.CleanRoom
