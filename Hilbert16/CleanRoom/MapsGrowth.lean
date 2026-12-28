import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionTools
/-! # Maps of cut balls from bounded first derivatives

A family of maps with bounded first derivatives on convex cut balls,
sending each anchor to the target anchor and each slice into the
target slice, maps small cut balls into small cut balls, by the mean
value theorem. Source: `05-elimination.tex:264–293,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N M : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}
  {a' : ℕ → Space M} {power' : ℕ} {slice' : ℕ → Set (Space M)} {Φ : ℕ → Space N → Space M}

theorem MapsRegions.of_growIn {order : ℕ} (one : 1 ≤ order)
    (grow : ∀ l, GrowIn a ρ power slice order 0 (fun i x => Φ i x l))
    (convex : ∀ i, Convex ℝ (slice i))
    (center : ∀ᶠ i in atTop, a i ∈ slice i ∧ Φ i (a i) = a' i)
    (into : ∀ᶠ i in atTop, ∀ x ∈ slice i, Φ i x ∈ slice' i)
    (le : power' ≤ power) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    MapsRegions a ρ power slice a' power' slice' Φ := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c₀, G, hc₀, hG, ev⟩ := GrowIn.uniform grow nonneg
  intro c' hc'
  have hcG : 0 < c' / (G + 1) := div_pos hc' (by linarith)
  refine ⟨min c₀ (c' / (G + 1)), lt_min hc₀ hcG, ?_⟩
  filter_upwards [ev, center, into, unit] with i hi hcen hin hu x hx
  have hρ := hu.1
  have scale : 0 < ρ i ^ power := pow_pos hρ power
  have convR : Convex ℝ (region a ρ power slice c₀ i) := (convex_ball _ _).inter (convex i)
  have aR : a i ∈ region a ρ power slice c₀ i := ⟨mem_ball_self (mul_pos hc₀ scale), hcen.1⟩
  have xR : x ∈ region a ρ power slice c₀ i := mem_region_of_le scale.le (min_le_left _ _) hx
  have lip : ∀ l, |Φ i x l - Φ i (a i) l| ≤ G * ‖x - a i‖ := by
    intro l
    have diff : ∀ z ∈ region a ρ power slice c₀ i, DifferentiableAt ℝ (fun y => Φ i y l) z :=
      fun z hz => (hi z hz l).1.differentiableAt (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp one))
    have bound : ∀ z ∈ region a ρ power slice c₀ i, ‖fderiv ℝ (fun y => Φ i y l) z‖ ≤ G := by
      intro z hz
      have e := (hi z hz l).2 1 one
      rw [pow_zero, mul_one, norm_iteratedFDeriv_one] at e
      exact e
    have e := Convex.norm_image_sub_le_of_norm_fderiv_le diff bound convR aR xR
    simpa only [Real.norm_eq_abs] using e
  refine ⟨?_, hin x hx.2⟩
  rw [mem_ball, ← hcen.2]
  have hdist : ‖x - a i‖ < min c₀ (c' / (G + 1)) * ρ i ^ power := by
    rw [← dist_eq_norm]
    exact hx.1
  have step : dist (Φ i x) (Φ i (a i)) ≤ G * ‖x - a i‖ := by
    refine (dist_pi_le_iff (mul_nonneg hG.le (norm_nonneg _))).2 fun l => ?_
    rw [Real.dist_eq]
    exact lip l
  have small : G * (c' / (G + 1)) < c' := by
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith
  calc dist (Φ i x) (Φ i (a i)) ≤ G * ‖x - a i‖ := step
    _ ≤ G * (c' / (G + 1) * ρ i ^ power) :=
        mul_le_mul_of_nonneg_left
          (hdist.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) scale.le)) hG.le
    _ = (G * (c' / (G + 1))) * ρ i ^ power := by ring
    _ < c' * ρ i ^ power := mul_lt_mul_of_pos_right small scale
    _ ≤ c' * ρ i ^ power' :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hu.2 le) hc'.le

#print axioms MapsRegions.of_growIn

end Hilbert16.CleanRoom
