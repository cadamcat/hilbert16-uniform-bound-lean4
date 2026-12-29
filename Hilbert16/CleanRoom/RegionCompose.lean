import Hilbert16.CleanRoom.RegionCalculus
/-! # Comparisons pulled back along growing maps -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology Nat ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Faà di Bruno's bound at a point where both maps are smooth. -/
theorem norm_iteratedFDeriv_comp_le_at {N M : ℕ} {Z : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {G : Space M → Z} {Φ : Space N → Space M} {x : Space N} {n : ℕ}
    (hG : ContDiffAt ℝ n G (Φ x)) (hΦ : ContDiffAt ℝ n Φ x) {C D : ℝ}
    (hC : ∀ k ≤ n, ‖iteratedFDeriv ℝ k G (Φ x)‖ ≤ C)
    (hD : ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k Φ x‖ ≤ D ^ k) :
    ‖iteratedFDeriv ℝ n (G ∘ Φ) x‖ ≤ n ! * C * D ^ n := by
  obtain ⟨t, ht, topen, hxt⟩ := _root_.mem_nhds_iff.1 (hG.eventually (natCast_ne_infty n))
  have near : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n Φ y ∧ Φ y ∈ t :=
    (hΦ.eventually (natCast_ne_infty n)).and (hΦ.continuousAt.eventually_mem (topen.mem_nhds hxt))
  obtain ⟨s, hs, sopen, hxs⟩ := _root_.mem_nhds_iff.1 near
  have Gon : ContDiffOn ℝ n G t := fun y hy =>
    (show ContDiffAt ℝ n G y from ht hy).contDiffWithinAt
  have Φon : ContDiffOn ℝ n Φ s := fun y hy => (hs hy).1.contDiffWithinAt
  have maps : MapsTo Φ s t := fun y hy => (hs hy).2
  have fdb := norm_iteratedFDerivWithin_comp_le (g := G) (f := Φ) (n := n)
    (N := ((n : ℕ) : WithTop ℕ∞)) Gon Φon le_rfl topen.uniqueDiffOn sopen.uniqueDiffOn maps hxs
    (C := C) (D := D)
    (fun k hk => by
      rw [iteratedFDerivWithin_of_isOpen k topen (maps hxs)]
      exact hC k hk)
    (fun k hk1 hk => by
      rw [iteratedFDerivWithin_of_isOpen k sopen hxs]
      exact hD k hk1 hk)
  rwa [iteratedFDerivWithin_of_isOpen n sopen hxs] at fdb

variable {N M : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}
  {a' : ℕ → Space M} {power' : ℕ} {slice' : ℕ → Set (Space M)}

/-- A family of maps takes small cut balls into small cut balls. -/
def MapsRegions (a : ℕ → Space N) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space N))
    (a' : ℕ → Space M) (power' : ℕ) (slice' : ℕ → Set (Space M))
    (Φ : ℕ → Space N → Space M) : Prop :=
  ∀ c' : ℝ, 0 < c' → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
    ∀ x ∈ region a ρ power slice c i, Φ i x ∈ region a' ρ power' slice' c' i

/-- The scaling of the Faà di Bruno bound. -/
theorem faa_scale {r G : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hG : 0 ≤ G) {B j order : ℕ}
    (hj : j ≤ order) : ((1 + G) / r ^ B) ^ j * r ^ (order * B) ≤ (1 + G) ^ order := by
  have e : ((1 + G) / r ^ B) ^ j = (1 + G) ^ j / r ^ (B * j) := by
    rw [div_pow, ← pow_mul]
  rw [e, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hr _)]
  calc (1 + G) ^ j * r ^ (order * B) ≤ (1 + G) ^ order * r ^ (B * j) := by
        refine mul_le_mul (pow_le_pow_right₀ (by linarith) hj)
          (pow_le_pow_of_le_one hr.le hr1 ?_) (by positivity) (by positivity)
        rw [Nat.mul_comm order B]
        exact Nat.mul_le_mul_left B hj
    _ = (1 + G) ^ order * r ^ (B * j) := rfl

namespace NearIn

end NearIn

namespace GrowIn

end GrowIn

end Hilbert16.CleanRoom
