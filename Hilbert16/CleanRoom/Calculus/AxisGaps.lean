import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.AxisJets
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
/-! # Gaps of a determination at the real ray, from one side

A smooth function whose derivative of some order is bounded by a positive power of the distance to a point, on one
side of it, has that derivative zero at the point. So the vertical gap of a determination whose gap jets above the
real ray of one sign are bounded by a power of the height has zero jets at the real ray, and agrees with the second
determination there to first order.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,675–687,927–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- A derivative of a smooth function which is bounded by a positive power of the distance to a point along a
filter converging to the point is zero at the point. -/
theorem iteratedDeriv_zero_of_small_along {f : ℝ → ℂ} {U : Set ℝ} (openU : IsOpen U) (zero : (0 : ℝ) ∈ U)
    (smooth : ContDiffOn ℝ (⊤ : ℕ∞) f U) (r : ℕ) {C : ℝ} {e : ℕ} (e0 : 0 < e) {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝 0) (bound : ∀ᶠ t in l, ‖iteratedDeriv r f t‖ ≤ C * |t| ^ e) : iteratedDeriv r f 0 = 0 := by
  have cont : ContinuousOn (iteratedDeriv r f) U := by
    have h := smooth.continuousOn_iteratedDerivWithin (m := r) (by exact_mod_cast le_top) openU.uniqueDiffOn
    exact h.congr fun x hx => (iteratedDerivWithin_of_isOpen openU hx).symm
  have at0 : ContinuousAt (iteratedDeriv r f) 0 := cont.continuousAt (openU.mem_nhds zero)
  have lim1 : Tendsto (iteratedDeriv r f) l (𝓝 (iteratedDeriv r f 0)) := at0.tendsto.mono_left hl
  have small : Tendsto (fun t : ℝ => C * |t| ^ e) l (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => C * |t| ^ e) (𝓝 0) (𝓝 (C * |(0 : ℝ)| ^ e)) :=
      (continuous_const.mul (continuous_abs.pow e)).tendsto 0
    rw [abs_zero, zero_pow e0.ne', mul_zero] at h
    exact h.mono_left hl
  have lim2 : Tendsto (iteratedDeriv r f) l (𝓝 0) := squeeze_zero_norm' bound small
  exact tendsto_nhds_unique lim1 lim2

theorem lateralSign_abs (sign : Bool) : |lateralSign sign| = 1 := by
  cases sign <;> simp [lateralSign]

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- At a real point of the domain of a determination whose vertical gap jets to a second, entire determination are
bounded above the real ray of one sign by a positive power of the height, these gap jets vanish. -/
theorem backgroundGap_axis_zero (S D₀ : BandDetermination P) (whole : D₀.domain = univ) {u : ℝ}
    (hS : (u : ℂ) ∈ S.domain) (sign : Bool) (i : Fin m) (r : ℕ) {C : ℝ} {e : ℕ} (e0 : 0 < e)
    (bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖iteratedDeriv r (backgroundGap S D₀ u i) (lateralSign sign * t)‖ ≤ C * t ^ e) :
    iteratedDeriv r (backgroundGap S D₀ u i) 0 = 0 := by
  have zero : (0 : ℝ) ∈ {w : ℝ | (u : ℂ) + Complex.I * (w : ℂ) ∈ S.domain} := by
    simpa using hS
  let l : Filter ℝ := Filter.map (fun t => lateralSign sign * t) (𝓝[>] (0 : ℝ))
  have hl : l ≤ 𝓝 0 := by
    have h : Tendsto (fun t : ℝ => lateralSign sign * t) (𝓝 0) (𝓝 (lateralSign sign * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h
    exact (h.mono_left nhdsWithin_le_nhds)
  have bound' : ∀ᶠ w in l, ‖iteratedDeriv r (backgroundGap S D₀ u i) w‖ ≤ C * |w| ^ e := by
    refine Filter.eventually_map.mpr ?_
    filter_upwards [bound, self_mem_nhdsWithin] with t ht pos
    have pos' : 0 < t := pos
    rw [abs_mul, lateralSign_abs, one_mul, abs_of_pos pos']
    exact ht
  exact iteratedDeriv_zero_of_small_along (backgroundGap_openHeights S u) zero
    (backgroundGap_contDiffOn S D₀ whole u i) r e0 hl bound'

/-- The value of the vertical gap at height zero is the gap of the backgrounds at the real point. -/
theorem backgroundGap_zero (S D₀ : BandDetermination P) (u : ℝ) (i : Fin m) :
    backgroundGap S D₀ u i 0 = S.background (u : ℂ) i - D₀.background (u : ℂ) i := by
  simp [backgroundGap]

end Hilbert16.CleanRoom
