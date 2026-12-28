import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PowerBalls
import Hilbert16.CleanRoom.RegionCalculus
/-! # Multiplying both sides by the same current factor

The differentiated error is a product of the original error
and the multiplier. Only the derivatives of the multiplier
enter the loss estimate.
Source: `05-elimination.tex:264–281,295–317,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.NearIn

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N order power A B : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {slice : ℕ → Set (Space N)}
  {f g h : ℕ → Space N → ℝ}

theorem mul_shared (near : NearIn a ρ power slice order A f g)
    (bound : GrowIn a ρ power slice order B h) (le : B ≤ A) (pos : ∀ᶠ i in atTop, 0 < ρ i) :
    NearIn a ρ power slice order (A - B) (fun i z => f i z * h i z) (fun i z => g i z * h i z) := by
  obtain ⟨c, K, hc, hK, close⟩ := near
  obtain ⟨d, D, hd, hD, grow⟩ := bound
  refine ⟨min c d, 2 ^ order * (K * D), lt_min hc hd, by positivity, ?_⟩
  filter_upwards [close, grow, pos] with i hi hg hp x hx
  have scale := pow_nonneg hp.le power
  obtain ⟨sf, sg, e⟩ := hi x (mem_region_of_le scale (min_le_left _ _) hx)
  obtain ⟨sh, b⟩ := hg x (mem_region_of_le scale (min_le_right _ _) hx)
  refine ⟨sf.mul sh, sg.mul sh, fun j hj => ?_⟩
  have diff : (fun y => f i y * h i y - g i y * h i y) = fun y => (f i y - g i y) * h i y :=
    funext fun _ => (sub_mul _ _ _).symm
  rw [diff]
  have first := norm_iteratedFDeriv_mul_le_at (n := j)
    ((sf.sub sg).of_le (by exact_mod_cast hj)) (sh.of_le (by exact_mod_cast hj))
  have second := leibniz_small_grow (n := j) hp le (fun u hu => e u (hu.trans hj))
    (fun u hu => b u (hu.trans hj)) hK.le
  refine (first.trans second).trans ?_
  have two : (2 : ℝ) ^ j ≤ 2 ^ order := pow_le_pow_right₀ (by norm_num) hj
  gcongr

#print axioms mul_shared

end Hilbert16.CleanRoom.NearIn
