import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
/-! # Linear coordinates on cut balls

Derivative growth passes to families agreeing near every point of the
cut balls. A continuous linear functional whose values at the anchors
stay bounded grows with no loss, values included; this applies to the
ordinary coordinates, whose anchor values converge.
Source: `05-elimination.tex:264–293,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}

theorem GrowDIn.congr {order B : ℕ} {f f' : ℕ → Space N → ℝ}
    (h : GrowDIn a ρ power slice order B f)
    (same : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i, f i =ᶠ[𝓝 x] f' i)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) : GrowDIn a ρ power slice order B f' := by
  obtain ⟨c₁, K, hc₁, hK, ev⟩ := h
  obtain ⟨c₂, hc₂, ev₂⟩ := same
  refine ⟨min c₁ c₂, K, lt_min hc₁ hc₂, hK, ?_⟩
  filter_upwards [ev, ev₂, nonneg] with i e e₂ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  obtain ⟨sf, d⟩ := e x (mem_region_of_le scale (min_le_left _ _) hx)
  have ef := e₂ x (mem_region_of_le scale (min_le_right _ _) hx)
  refine ⟨sf.congr_of_eventuallyEq ef.symm, fun j hj1 hj => ?_⟩
  rw [← (ef.iteratedFDeriv ℝ j).self_of_nhds]
  exact d j hj1 hj

/-- A continuous linear functional bounded at the anchors grows with no
loss. -/
theorem GrowIn.of_clm {order : ℕ} (L : Space N →L[ℝ] ℝ) {C : ℝ}
    (bounded : ∀ᶠ i in atTop, |L (a i)| ≤ C) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power slice order 0 (fun _ x => L x) := by
  obtain ⟨c, K, hc, hK, ev⟩ :=
    GrowDIn.of_clm (a := a) (ρ := ρ) (power := power) (slice := slice) (order := order) L
  refine ⟨min 1 c, max K (|C| + ‖L‖ + 1), lt_min one_pos hc, lt_max_of_lt_left hK, ?_⟩
  filter_upwards [ev, bounded, unit] with i hi hb hu x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hu.1.le power
  have hx₂ := mem_region_of_le scale (min_le_right _ _) hx
  refine ⟨(hi x hx₂).1, fun j hj => ?_⟩
  rw [pow_zero, mul_one]
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have hdist : ‖x - a i‖ ≤ 1 := by
      rw [← dist_eq_norm]
      have h1 : dist x (a i) < min 1 c * ρ i ^ power := hx.1
      have h2 : min 1 c * ρ i ^ power ≤ 1 :=
        mul_le_one₀ (min_le_left _ _) scale (pow_le_one₀ hu.1.le hu.2)
      linarith
    have lip : |L x| ≤ |L (a i)| + ‖L‖ * ‖x - a i‖ := by
      have e := L.le_opNorm (x - a i)
      rw [map_sub, Real.norm_eq_abs] at e
      have := abs_sub_abs_le_abs_sub (L x) (L (a i))
      linarith
    calc |L x| ≤ |L (a i)| + ‖L‖ * ‖x - a i‖ := lip
      _ ≤ C + ‖L‖ * 1 := add_le_add hb (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
      _ ≤ max K (|C| + ‖L‖ + 1) := le_max_of_le_right (by linarith [le_abs_self C])
  · have e := (hi x hx₂).2 j pos hj
    rw [pow_zero, mul_one] at e
    exact e.trans (le_max_left _ _)

#print axioms GrowDIn.congr
#print axioms GrowIn.of_clm

end Hilbert16.CleanRoom
