import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
/-! # Two argument maps on one independent domain

If the error has strictly higher order than the target radius,
both maps take smaller cut balls into that domain. Only the
frozen slice is needed for the argument values.
Source: `05-elimination.tex:319–332,425–435,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N M order power pw A : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ}
  {slice : ℕ → Set (Space N)} {b : ℕ → Space M} {cut : ℕ → Set (Space M)}
  {f g : ℕ → Space N → Space M}

theorem MapsRegions.of_near (maps : MapsRegions a ρ power slice b pw cut g)
    (close : ∀ l, NearIn a ρ power slice order A (fun i x => f i x l) (fun i x => g i x l))
    (into : ∀ᶠ i in atTop, ∀ x ∈ slice i, f i x ∈ cut i)
    (paid : pw < A) (lim : Tendsto ρ atTop (𝓝 0)) (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    MapsRegions a ρ power slice b pw cut f := by
  intro c hc
  obtain ⟨d, hd, ev⟩ := maps (c / 2) (half_pos hc)
  obtain ⟨e, K, he, hK, near⟩ := NearIn.uniform close (units.mono fun _ h => h.1.le)
  have small := lim.const_mul K
  rw [mul_zero] at small
  refine ⟨min d e, lt_min hd he, ?_⟩
  filter_upwards [ev, near, units, into, small.eventually (gt_mem_nhds (half_pos hc))]
    with i hi hn hu hs hk x hx
  have scale := pow_nonneg hu.1.le power
  have mem := hi x (mem_region_of_le scale (min_le_left _ _) hx)
  have dx : dist (f i x) (g i x) ≤ c / 2 * ρ i ^ pw := by
    refine (dist_pi_le_iff (mul_nonneg (half_pos hc).le (pow_nonneg hu.1.le _))).mpr fun l => ?_
    have h := (hn x (mem_region_of_le scale (min_le_right _ _) hx) l).2.2 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, ← dist_eq_norm] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 paid) hK.le).trans ?_)
    rw [pow_succ, mul_comm (ρ i ^ pw), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk.le (pow_nonneg hu.1.le _)
  refine ⟨mem_ball.mpr ((dist_triangle _ (g i x) _).trans_lt ?_), hs x hx.2⟩
  exact (add_lt_add_of_le_of_lt dx (mem_ball.mp mem.1)).trans_eq (by rw [← add_mul, add_halves])

#print axioms MapsRegions.of_near

end Hilbert16.CleanRoom
