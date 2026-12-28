import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.JetsAlong
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
/-! # From derivative bounds on tracking sequences to a common neighborhood

If no fixed bound held near the anchors, one could select a sequence
approaching them with a failed derivative test or arbitrarily large
derivative norms. The sequence would itself track the anchors.
Source: `05-elimination.tex:120–131,264–269,452–474,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n k : ℕ} {a : ℕ → Space (n + k)} {b : Space n}
  {U : Set (Space (n + k))} {f : Space (n + k) → ℝ} {order : ℕ}

/-- A uniform derivative bound on a fixed neighborhood within the domain. -/
theorem jets_near_of_tracking
    (conv : Tendsto (fun i j => a i (Fin.castAdd k j)) atTop (𝓝 b))
    (along : ∀ (x : ℕ → Space (n + k)) (s : ℕ → ℕ), Tracks a b x s →
      (∀ᶠ i in atTop, x i ∈ U) → JetsAlong x order f) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ i in atTop, ∀ x ∈ U, dist x (a i) < c →
      ContDiffAt ℝ order f x ∧ ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j f x‖ ≤ D := by
  by_contra absent
  have bad (p : ℕ) : ∃ᶠ i in atTop, ∃ x ∈ U, dist x (a i) < 1 / ((p : ℝ) + 1) ∧
      ¬ (ContDiffAt ℝ order f x ∧
        ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j f x‖ ≤ (p : ℝ) + 1) := by
    by_contra no
    apply absent
    refine ⟨1 / ((p : ℝ) + 1), (p : ℝ) + 1, by positivity, by positivity, ?_⟩
    rw [Filter.not_frequently] at no
    filter_upwards [no] with i hi x hx d
    exact of_not_not fun h => hi ⟨x, hx, d, h⟩
  obtain ⟨s, hs, select⟩ := Filter.extraction_forall_of_frequently bad
  choose x inside near fail using select
  have hsub : Tendsto (fun i => x i - a (s i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← dist_eq_norm]
    exact (near i).le
  have tr : Tracks a b x s :=
    Tracks.of_subsequence hs.tendsto_atTop (Tracks.of_sub (conv.comp hs.tendsto_atTop) hsub)
  obtain ⟨D, _, ev⟩ := along x s tr (Eventually.of_forall inside)
  obtain ⟨i, hi, hD⟩ := (ev.and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop D))).exists
  exact fail i ⟨hi.1, fun j hj1 hj => (hi.2 j hj1 hj).trans (hD.trans (le_add_of_nonneg_right one_pos.le))⟩

/-- Apply the uniform bound to cut power balls inside the room. -/
theorem growDIn_of_tracking
    (conv : Tendsto (fun i j => a i (Fin.castAdd k j)) atTop (𝓝 b))
    (along : ∀ (x : ℕ → Space (n + k)) (s : ℕ → ℕ), Tracks a b x s →
      (∀ᶠ i in atTop, x i ∈ U) → JetsAlong x order f)
    {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space (n + k))}
    (room : RoomIn a ρ power slice U) (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    GrowDIn a ρ power slice order 0 (fun _ => f) := by
  obtain ⟨c, D, hc, hD, ev⟩ := jets_near_of_tracking conv along
  obtain ⟨d, hd, domain⟩ := room
  refine ⟨min c d, D, lt_min hc hd, hD, ?_⟩
  filter_upwards [unit, ev, domain] with i hu hi hm x hx
  have mem := hm (mem_region_of_le (pow_nonneg hu.1 _) (min_le_right _ _) hx)
  have near : dist x (a i) < c :=
    calc dist x (a i) < min c d * ρ i ^ power := hx.1
      _ ≤ min c d := mul_le_of_le_one_right (lt_min hc hd).le (pow_le_one₀ hu.1 hu.2)
      _ ≤ c := min_le_left _ _
  simpa only [pow_zero, mul_one] using hi x mem near

#print axioms jets_near_of_tracking
#print axioms growDIn_of_tracking

end Hilbert16.CleanRoom
