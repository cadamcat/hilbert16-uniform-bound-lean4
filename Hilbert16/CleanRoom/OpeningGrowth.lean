import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCoord
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionRoom
/-! # Growth on cut balls inside an open room

Families agreeing on an open room that contains the cut balls have the
same derivative growth there. An ordinary coordinate grows with no loss,
since its anchor values converge. A power of a growing family times an
ordinary coordinate grows with no loss, so a coordinate equal on the room
to such a product has derivatives of bounded growth.
Source: `05-elimination.tex:254–262,295–308,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}

/-- Families equal on an open room agree near every point of the cut
balls it contains. -/
theorem RoomIn.eventuallyEq {U : Set (Space N)} (room : RoomIn a ρ power slice U)
    (hU : IsOpen U) {f g : ℕ → Space N → ℝ} (eq : ∀ i, EqOn (f i) (g i) U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i, f i =ᶠ[𝓝 x] g i := by
  obtain ⟨c, hc, ev⟩ := room
  refine ⟨c, hc, ev.mono fun i hi x hx => ?_⟩
  filter_upwards [hU.mem_nhds (hi hx)] with y hy
  exact eq i hy

/-- Derivative growth passes to a family equal on an open room that
contains the cut balls. -/
theorem GrowDIn.of_room {order B : ℕ} {U : Set (Space N)} {f g : ℕ → Space N → ℝ}
    (h : GrowDIn a ρ power slice order B g) (room : RoomIn a ρ power slice U) (hU : IsOpen U)
    (eq : ∀ i, EqOn (f i) (g i) U) (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    GrowDIn a ρ power slice order B f := by
  obtain ⟨c, hc, ev⟩ := room.eventuallyEq hU (f := g) (g := f) fun i x hx => (eq i hx).symm
  exact h.congr ⟨c, hc, ev⟩ nonneg

/-- A coordinate whose anchor values converge grows with no loss. -/
theorem GrowIn.coord_of_tendsto {order : ℕ} (j : Fin N) {t : ℝ}
    (conv : Tendsto (fun i => a i j) atTop (𝓝 t)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power slice order 0 (fun _ x => x j) := by
  have bounded : ∀ᶠ i in atTop, |ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j
      (a i)| ≤ |t| + 1 := by
    filter_upwards [conv.eventually (Metric.ball_mem_nhds t one_pos)] with i hi
    have hd : |a i j - t| < 1 := by simpa [Real.dist_eq] using hi
    show |a i j| ≤ |t| + 1
    have := abs_sub_abs_le_abs_sub (a i j) t
    linarith
  exact GrowIn.of_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j) bounded unit

/-- A coordinate equal on an open room to a power of a growing family
times a coordinate with convergent anchor values has derivatives of
bounded growth. -/
theorem GrowDIn.of_power_mul {order : ℕ} {U : Set (Space N)} (room : RoomIn a ρ power slice U)
    (hU : IsOpen U) {v φ : ℕ → Space N → ℝ} (hv : GrowIn a ρ power slice order 0 v) (p : ℕ)
    (j : Fin N) {t : ℝ} (conv : Tendsto (fun i => a i j) atTop (𝓝 t))
    (eq : ∀ i, ∀ x ∈ U, φ i x = v i x ^ p * x j) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    GrowDIn a ρ power slice order 0 φ := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  have prod := (hv.pow unit p).mul (GrowIn.coord_of_tendsto j conv unit) nonneg
  rw [Nat.add_zero] at prod
  exact prod.growDIn.of_room room hU (fun i x hx => eq i x hx) nonneg

#print axioms RoomIn.eventuallyEq
#print axioms GrowDIn.of_room
#print axioms GrowIn.coord_of_tendsto
#print axioms GrowDIn.of_power_mul

end Hilbert16.CleanRoom
