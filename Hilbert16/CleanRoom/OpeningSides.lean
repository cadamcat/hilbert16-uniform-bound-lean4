import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.OpeningGrowth
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
/-! # Comparisons inside an open room

Comparisons on the cut balls pass to families that agree on an open room
containing the cut balls. Source: `05-elimination.tex:264–293,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}

theorem NearIn.of_room {order A : ℕ} {U : Set (Space N)} {f g f' g' : ℕ → Space N → ℝ}
    (h : NearIn a ρ power slice order A f g) (room : RoomIn a ρ power slice U) (hU : IsOpen U)
    (ef : ∀ i, EqOn (f i) (f' i) U) (eg : ∀ i, EqOn (g i) (g' i) U)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) : NearIn a ρ power slice order A f' g' := by
  obtain ⟨c, hc, ev⟩ := room
  refine h.congr ⟨c, hc, ev.mono fun i hi x hx => ⟨?_, ?_⟩⟩ nonneg
  · filter_upwards [hU.mem_nhds (hi hx)] with y hy
    exact ef i hy
  · filter_upwards [hU.mem_nhds (hi hx)] with y hy
    exact eg i hy

#print axioms NearIn.of_room

end Hilbert16.CleanRoom
