import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.Tools.PowerRecordTransfer
import Hilbert16.EliminationNumerics.Basic
/-! # Power-small changes inside the retained free slice

The common room need only be convex and contain the prescribed
reference and hit records. The logarithmic jet loss is integrated
along the segment holding the original free entries fixed.
Source: `05-elimination.tex:120–131,388–401,508–526,649–651`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Real Hilbert16.Blueprint Hilbert16.EliminationNumerics
open scoped Topology

/-- The record displacement estimate uses only points of the common
convex room, so it also applies when that room is a free slice. -/
theorem LogJetBound.power_record_error_on_room {n : ℕ} {S : ℕ → Set (Space n)}
    {r : ℕ → ℝ} {x y : ℕ → Space n} {f : Space n → ℝ} {C : ℝ} {A q : ℕ}
    (hC : 0 ≤ C) (accuracy : q < A) (pos : ∀ a, 0 < r a) (lim : Tendsto r atTop (𝓝 0))
    (jets : LogJetBound S r 1 f)
    (diff : ∀ᶠ a in atTop, ∀ z ∈ S a, DifferentiableAt ℝ f z)
    (room : ∀ᶠ a in atTop, Convex ℝ (S a) ∧ x a ∈ S a ∧ y a ∈ S a)
    (shift : ∀ᶠ a in atTop, dist (y a) (x a) ≤ C * r a ^ A) :
    ∀ᶠ a in atTop, |f (y a) - f (x a)| ≤ r a ^ q := by
  obtain ⟨K,hK,N,bound⟩ := jets
  have small := eventually_logLoss_mul_pow_le lim pos N (A-q) (by omega) (K*C) 1 one_pos
  filter_upwards [bound,diff,room,shift,small] with a hb hd hr hs hm
  have accurate : r a ^ A = r a ^ (A-q) * r a ^ q := by rw [← pow_add]; congr 1; omega
  have der : ∀ z ∈ S a, ‖fderiv ℝ f z‖ ≤ K * (1 + |log (r a)|)^N := by
    intro z hz
    simpa only [norm_iteratedFDeriv_one] using hb z hz 1 le_rfl le_rfl
  have step := Convex.norm_image_sub_le_of_norm_fderiv_le hd der hr.1 hr.2.1 hr.2.2
  rw [Real.norm_eq_abs, ← dist_eq_norm] at step
  calc |f (y a) - f (x a)| ≤ K * (1 + |log (r a)|)^N * dist (y a) (x a) := step
    _ ≤ K * (1 + |log (r a)|)^N * (C * r a ^ A) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (K*C * ((1+|log (r a)|)^N * r a^(A-q))) * r a^q := by rw [accurate]; ring
    _ ≤ r a ^ q := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (pow_pos (pos a) q).le

/-- Finite logarithmic combinations remain power accurate on a common
convex slice, with one constant and one requested accuracy. -/
theorem power_record_logarithms_on_room {n m : ℕ} {S : ℕ → Set (Space n)}
    {r : ℕ → ℝ} {x y : ℕ → Space n} {C : ℝ} {A q : ℕ}
    (a : Space m) (u : Fin m → Space n → ℝ)
    (hC : 0 ≤ C) (accuracy : q < A) (pos : ∀ i, 0 < r i) (lim : Tendsto r atTop (𝓝 0))
    (jets : ∀ j, a j ≠ 0 → LogJetBound S r 1 (u j))
    (smooth : ∀ᶠ i in atTop, ∀ z ∈ S i, ∀ j, ContDiffAt ℝ 1 (u j) z)
    (room : ∀ᶠ i in atTop, Convex ℝ (S i) ∧ x i ∈ S i ∧ y i ∈ S i)
    (shift : ∀ᶠ i in atTop, dist (y i) (x i) ≤ C * r i ^ A) :
    ∀ᶠ i in atTop, |(∑ j, a j * u j (y i)) - ∑ j, a j * u j (x i)| ≤ r i ^ q := by
  apply LogJetBound.power_record_error_on_room hC accuracy pos lim (LogJetBound.linear a u smooth jets) _ room shift
  filter_upwards [smooth] with i hi z hz
  exact DifferentiableAt.fun_sum fun j _ => (hi z hz j).differentiableAt one_ne_zero |>.const_mul (a j)

#print axioms LogJetBound.power_record_error_on_room
#print axioms power_record_logarithms_on_room

end Hilbert16.CleanRoom
