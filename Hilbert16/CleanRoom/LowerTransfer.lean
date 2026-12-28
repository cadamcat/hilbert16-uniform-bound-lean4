import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.ReciprocalNear
import Hilbert16.CleanRoom.RegionCalculus
/-! # Retaining a lower bound through a Taylor comparison

An absolute error of strictly higher order than a lower bound
costs at most one further width power. In particular the loss
for comparing reciprocals is fixed before the Taylor depth.
Source: `05-elimination.tex:264–281,283–317`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N order power A B : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {slice : ℕ → Set (Space N)}
  {f g : ℕ → Space N → ℝ}

theorem LowerIn.succ (low : LowerIn a ρ power slice B f)
    (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) : LowerIn a ρ power slice (B + 1) f := by
  obtain ⟨c, hc, bound⟩ := low
  refine ⟨c, hc, ?_⟩
  filter_upwards [bound, units] with i hi hu x hx
  exact (pow_le_pow_of_le_one hu.1.le hu.2 (Nat.le_succ B)).trans (hi _ hx)

theorem LowerIn.transfer (low : LowerIn a ρ power slice B g)
    (near : NearIn a ρ power slice order A f g) (paid : B < A)
    (lim : Tendsto ρ atTop (𝓝 0)) (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    LowerIn a ρ power slice (B + 1) f := by
  obtain ⟨c, hc, bound⟩ := low
  obtain ⟨d, K, hd, hK, cmp⟩ := near
  have small := lim.const_mul (K + 1)
  rw [mul_zero] at small
  refine ⟨min c d, lt_min hc hd, ?_⟩
  filter_upwards [bound, cmp, units, small.eventually (gt_mem_nhds one_pos)] with i hi h hu hs x hx
  have scale := pow_nonneg hu.1.le power
  have h₁ := hi x (mem_region_of_le scale (min_le_left _ _) hx)
  have h₂ := (h x (mem_region_of_le scale (min_le_right _ _) hx)).2.2 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_sub_comm] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 paid) hK.le)
  have h₄ := mul_le_mul_of_nonneg_right hs.le (pow_nonneg hu.1.le B)
  rw [pow_succ] at h₃ ⊢
  linarith [abs_sub_abs_le_abs_sub (g i x) (f i x)]

def reciprocalLoss (B order : ℕ) := (B + 1) * (order + 1) + (B + 1) * (order + 1)

theorem LowerIn.reciprocal_near (low : LowerIn a ρ power slice B g)
    (near : NearIn a ρ power slice order (A + reciprocalLoss B order) f g)
    (bound : GrowIn a ρ power slice order 0 g)
    (lim : Tendsto ρ atTop (𝓝 0)) (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    NearIn a ρ power slice order A (fun i y => (f i y)⁻¹) (fun i y => (g i y)⁻¹) := by
  have paid : B < A + reciprocalLoss B order := by
    have : B + 1 ≤ (B + 1) * (order + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos order)
    unfold reciprocalLoss
    omega
  have result := near.reciprocal bound (low.transfer near paid lim units) (low.succ units)
    (Nat.le_add_left _ _) units
  simpa only [reciprocalLoss, Nat.add_sub_cancel] using result

#print axioms LowerIn.succ
#print axioms LowerIn.transfer
#print axioms LowerIn.reciprocal_near

end Hilbert16.CleanRoom
