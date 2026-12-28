import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.RoomSlices
/-! # Moving the center inside a power neighborhood

A correction smaller than the power radius preserves estimates on
the same power of the width, with a smaller constant. Fix the original
free inputs when using this on independent slices.
Source: `05-elimination.tex:184–220,383–400,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N n k k₀ : ℕ} {a b d : ℕ → Space N} {ρ : ℕ → ℝ} {pw : ℕ}

def PowerMove (a b : ℕ → Space N) (ρ : ℕ → ℝ) (pw : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ i in atTop, dist (b i) (a i) < c * ρ i ^ pw

namespace PowerMove

theorem reindex (h : PowerMove a b ρ pw) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    PowerMove (a ∘ s) (b ∘ s) (ρ ∘ s) pw :=
  fun c hc => hs.eventually (h c hc)

theorem symm (h : PowerMove a b ρ pw) : PowerMove b a ρ pw := by
  intro c hc
  filter_upwards [h c hc] with i hi
  rwa [dist_comm]

theorem trans (h : PowerMove a b ρ pw) (g : PowerMove b d ρ pw) : PowerMove a d ρ pw := by
  intro c hc
  filter_upwards [h _ (half_pos hc), g _ (half_pos hc)] with i hi gi
  refine (dist_triangle _ (b i) _).trans_lt ((add_lt_add gi hi).trans_eq ?_)
  rw [← add_mul, add_halves]

theorem of_power {p : ℕ} (lt : pw < p) (lim : Tendsto ρ atTop (𝓝 0))
    (pos : ∀ᶠ i in atTop, 0 < ρ i) {K : ℝ} (close : ∀ᶠ i in atTop,
      dist (b i) (a i) ≤ K * ρ i ^ p) : PowerMove a b ρ pw := by
  have vanish : Tendsto (fun i => K * ρ i ^ (p - pw)) atTop (𝓝 0) := by
    simpa only [zero_pow (show p - pw ≠ 0 by omega), mul_zero] using (lim.pow (p - pw)).const_mul K
  intro c hc
  filter_upwards [close, pos, vanish.eventually (gt_mem_nhds hc)] with i hi hp hs
  have split : ρ i ^ p = ρ i ^ (p - pw) * ρ i ^ pw := by
    rw [← pow_add, Nat.sub_add_cancel lt.le]
  rw [split, ← mul_assoc] at hi
  exact hi.trans_lt (mul_lt_mul_of_pos_right hs (pow_pos hp _))

theorem balls (h : PowerMove a b ρ pw) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in atTop, ball (b i) (c / 2 * ρ i ^ pw) ⊆ ball (a i) (c * ρ i ^ pw) := by
  filter_upwards [h _ (half_pos hc)] with i hi x hx
  refine mem_ball.mpr ((dist_triangle _ (b i) _).trans_lt
    ((add_lt_add (mem_ball.mp hx) hi).trans_eq ?_))
  rw [← add_mul, add_halves]

variable {u v : ℕ → Space (n + k)} {free : Fin k₀ → Fin k}

theorem slices (h : PowerMove u v ρ pw)
    (fixed : ∀ᶠ i in atTop, v i ∈ frozenSlice free u i) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in atTop, region v ρ pw (frozenSlice free v) (c / 2) i ⊆
      region u ρ pw (frozenSlice free u) c i := by
  filter_upwards [h.balls hc, fixed] with i hi hf x hx
  exact ⟨hi hx.1, fun j => (hx.2 j).trans (hf j)⟩

theorem room (h : PowerMove u v ρ pw)
    (fixed : ∀ᶠ i in atTop, v i ∈ frozenSlice free u i) {U : Set (Space (n + k))}
    (old : RoomIn u ρ pw (frozenSlice free u) U) : RoomIn v ρ pw (frozenSlice free v) U := by
  obtain ⟨c, hc, ev⟩ := old
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [h.slices fixed hc, ev] with i hi ho
  exact hi.trans ho

theorem near (h : PowerMove u v ρ pw)
    (fixed : ∀ᶠ i in atTop, v i ∈ frozenSlice free u i)
    {order accuracy : ℕ} {f g : ℕ → Space (n + k) → ℝ}
    (old : NearIn u ρ pw (frozenSlice free u) order accuracy f g) :
    NearIn v ρ pw (frozenSlice free v) order accuracy f g := by
  obtain ⟨c, K, hc, hK, ev⟩ := old
  refine ⟨c / 2, K, half_pos hc, hK, ?_⟩
  filter_upwards [h.slices fixed hc, ev] with i hi ho x hx
  exact ho x (hi hx)

end PowerMove

#print axioms PowerMove.of_power
#print axioms PowerMove.trans
#print axioms PowerMove.room
#print axioms PowerMove.near

end Hilbert16.CleanRoom
