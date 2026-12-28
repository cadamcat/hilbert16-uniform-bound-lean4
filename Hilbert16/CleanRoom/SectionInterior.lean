import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.SectionValues
/-! # The projected section lies in an open room

Each coordinate of a compared lower map is smooth near every
independent test point. An identity valid on the real section
can therefore be differentiated after this projection.
Source: `05-elimination.tex:264–281,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N M o pw acc : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {slice : ℕ → Set (Space N)}
  {g q : Space N → Space M} {U : Set (Space M)}

theorem RoomIn.interior_of_near (room : RoomIn a ρ pw slice (g ⁻¹' U)) (op : IsOpen U)
    (close : ∀ l, NearIn a ρ pw slice o acc (fun _ x => g x l) (fun _ x => q x l))
    (units : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    RoomIn a ρ pw slice (interior (g ⁻¹' U)) := by
  obtain ⟨c, hc, ev⟩ := room
  obtain ⟨d, _, hd, _, near⟩ := NearIn.uniform close units
  refine ⟨min c d, lt_min hc hd, ?_⟩
  filter_upwards [ev, near, units] with i hi hn hu x hx
  have scale := pow_nonneg hu pw
  have here := hi (mem_region_of_le scale (min_le_left _ _) hx)
  have hg : ContinuousAt g x := continuousAt_pi.mpr fun l =>
    (hn _ (mem_region_of_le scale (min_le_right _ _) hx) l).1.continuousAt
  exact mem_interior_iff_mem_nhds.mpr (hg.preimage_mem_nhds (op.mem_nhds here))

#print axioms RoomIn.interior_of_near

end Hilbert16.CleanRoom
