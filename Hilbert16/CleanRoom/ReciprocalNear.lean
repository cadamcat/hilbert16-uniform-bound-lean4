import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
/-! # Differentiated comparison of two reciprocal factors

On neighborhoods of the trial points the error is the difference
of the divisors times the product of their reciprocals. The finite
loss is the sum of the two reciprocal losses.
Source: `05-elimination.tex:264–281,283–317`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N order power A B : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {slice : ℕ → Set (Space N)}
  {f g : ℕ → Space N → ℝ}

theorem NearIn.symm (h : NearIn a ρ power slice order A f g) :
    NearIn a ρ power slice order A g f := by
  obtain ⟨c, K, hc, hK, near⟩ := h
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [near] with i hi x hx
  obtain ⟨sf, sg, d⟩ := hi x hx
  refine ⟨sg, sf, fun j hj => ?_⟩
  have eq : (fun y => g i y - f i y) = -(fun y => f i y - g i y) := by
    funext y
    exact (neg_sub _ _).symm
  rw [eq, iteratedFDeriv_neg_apply, norm_neg]
  exact d j hj

theorem NearIn.reciprocal (h : NearIn a ρ power slice order A f g)
    (bound : GrowIn a ρ power slice order 0 g)
    (left : LowerIn a ρ power slice B f) (right : LowerIn a ρ power slice B g)
    (paid : B * (order + 1) + B * (order + 1) ≤ A)
    (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    NearIn a ρ power slice order (A - (B * (order + 1) + B * (order + 1)))
      (fun i y => (f i y)⁻¹) (fun i y => (g i y)⁻¹) := by
  have nonneg := units.mono fun _ hi => hi.1.le
  have gf := h.growIn bound (units.mono fun _ hi => ⟨hi.1.le, hi.2⟩)
  have both := (gf.reciprocal left units).mul (bound.reciprocal right units) nonneg
  let prod := fun i y => (f i y)⁻¹ * (g i y)⁻¹
  have same : NearIn a ρ power slice order A prod prod := by
    obtain ⟨c, _, hc, _, ev⟩ := both
    exact NearIn.of_eventuallyEq ⟨c, hc, ev.mono fun i hi x hx => ⟨(hi x hx).1, .rfl⟩⟩ nonneg
  have cmp := h.mul same both (bound.of_le le_rfl (Nat.zero_le _) units)
    paid (units.mono fun _ hi => hi.1)
  apply cmp.symm.congr _ nonneg
  obtain ⟨c, _, hc, _, near⟩ := h
  obtain ⟨d, hd, evd⟩ := left
  obtain ⟨e, he, eve⟩ := right
  refine ⟨min c (min d e), lt_min hc (lt_min hd he), ?_⟩
  filter_upwards [near, evd, eve, units] with i hi hl hr hp x hx
  have scale := pow_nonneg hp.1.le power
  obtain ⟨sf, sg, _⟩ := hi x (mem_region_of_le scale (min_le_left _ _) hx)
  have hx' := mem_region_of_le scale (min_le_right _ _) hx
  have nf := abs_pos.mp ((pow_pos hp.1 B).trans_le (hl x (mem_region_of_le scale (min_le_left _ _) hx')))
  have ng := abs_pos.mp ((pow_pos hp.1 B).trans_le (hr x (mem_region_of_le scale (min_le_right _ _) hx')))
  constructor
  · filter_upwards [sg.continuousAt.eventually_ne ng] with y hy
    change g i y * ((f i y)⁻¹ * (g i y)⁻¹) = _
    rw [mul_left_comm, mul_inv_cancel₀ hy, mul_one]
  · filter_upwards [sf.continuousAt.eventually_ne nf] with y hy
    exact mul_inv_cancel_left₀ hy _

#print axioms NearIn.symm
#print axioms NearIn.reciprocal

end Hilbert16.CleanRoom
