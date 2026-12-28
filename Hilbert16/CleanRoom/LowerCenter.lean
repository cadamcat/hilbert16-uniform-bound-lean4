import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.LowerTransfer
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.ReciprocalNear
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
/-! # A power lower bound from a value and a first derivative estimate

A radius of strictly higher power than the center bound keeps
a positive fraction of that bound. The radius is chosen from
the original divisor powers before the Taylor depth.
Source: `05-elimination.tex:264–281,439–461,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N pw B : ℕ} {a : ℕ → Space N} {w : ℕ → ℝ} {S : ℕ → Set (Space N)}
  {f : ℕ → Space N → ℝ}

theorem GrowIn.lower_of_center (grow : GrowIn a w pw S 1 0 f)
    (convex : ∀ i, Convex ℝ (S i)) (center : ∀ i, a i ∈ S i)
    (lim : Tendsto w atTop (𝓝 0)) (units : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1)
    (smaller : B < pw) (low : ∀ᶠ i in atTop, w i ^ B ≤ |f i (a i)|) :
    LowerIn a w pw S (B + 1) f := by
  obtain ⟨c, K, hc, hK, ev⟩ := grow
  have small := lim.const_mul (K * c + 1)
  rw [mul_zero] at small
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev, units, low, small.eventually (ge_mem_nhds one_pos)] with i hi hu hl hs x hx
  have cvx : Convex ℝ (region a w pw S c i) := (convex_ball _ _).inter (convex i)
  have here : a i ∈ region a w pw S c i :=
    ⟨mem_ball_self (mul_pos hc (pow_pos hu.1 _)), center i⟩
  have lip : ‖f i x - f i (a i)‖ ≤ K * ‖x - a i‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hi z hz).1.differentiableAt (by norm_num)) ?_ cvx here hx
    intro z hz
    have e := (hi z hz).2 1 le_rfl
    rwa [pow_zero, mul_one, norm_iteratedFDeriv_one] at e
  rw [Real.norm_eq_abs, ← dist_eq_norm, abs_sub_comm] at lip
  have dist : dist x (a i) ≤ c * w i ^ (B + 1) :=
    (mem_ball.mp hx.1).le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 smaller) hc.le)
  have gap := (abs_sub_abs_le_abs_sub _ _).trans (lip.trans (mul_le_mul_of_nonneg_left dist hK.le))
  have small' := mul_le_mul_of_nonneg_right hs (pow_nonneg hu.1.le B)
  rw [pow_succ] at gap ⊢
  linarith

theorem NearIn.inverse_from_center {g : ℕ → Space N → ℝ} {order accuracy : ℕ}
    (near : NearIn a w pw S order (accuracy + reciprocalLoss (B + 2) order) f g)
    (grow : GrowIn a w pw S order 0 g)
    (convex : ∀ i, Convex ℝ (S i)) (center : ∀ i, a i ∈ S i)
    (lim : Tendsto w atTop (𝓝 0)) (units : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1)
    (one : 1 ≤ order) (smaller : B < pw) (low : ∀ᶠ i in atTop, w i ^ B ≤ |f i (a i)|) :
    NearIn a w pw S order accuracy (fun i y => (f i y)⁻¹) (fun i y => (g i y)⁻¹) ∧
    GrowIn a w pw S order ((B + 2) * (order + 1)) (fun i y => (g i y)⁻¹) := by
  have gf := (near.growIn grow (units.mono fun _ hi => ⟨hi.1.le, hi.2⟩)).of_le one le_rfl units
  have lower := gf.lower_of_center convex center lim units smaller low
  have paid : B + 1 < accuracy + reciprocalLoss (B + 2) order := by
    have step : B + 2 + 1 ≤ (B + 2 + 1) * (order + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos order)
    unfold reciprocalLoss
    omega
  have old := lower.transfer near.symm paid lim units
  exact ⟨old.reciprocal_near near grow lim units, grow.reciprocal old units⟩

#print axioms GrowIn.lower_of_center
#print axioms NearIn.inverse_from_center

end Hilbert16.CleanRoom
