import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.TerminalCauchyWindows.CoordinateData
/-!
# Escaping end distances in the last logarithm

A common vanishing error in the exponential reference real part makes both
end distances tend to infinity, without assuming that the coordinate is injective.
Source: 03-separation.tex:1168–1171; 02-flags.tex:288–364.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalCauchyWindows

open Set Filter Hilbert16.Blueprint
open scoped Topology

private lemma error_eventually_on_windows (anchor : ℕ → ℝ) (error : VanishingModulus)
    (hfar : Tendsto anchor atTop atTop) :
    ∀ᶠ q in atTop, ∀ u : ℝ, |u - anchor q| ≤ 1 → error.value u ≤ 1 := by
  have h_ev : ∀ᶠ x in atTop, error.value x < 1 :=
    error.tends_zero (Iio_mem_nhds zero_lt_one)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp h_ev
  have h_far : ∀ᶠ q in atTop, U + 1 ≤ anchor q :=
    Filter.tendsto_atTop.mp hfar (U + 1)
  filter_upwards [h_far] with q hq u hu
  have hu_ge : U ≤ u := by
    have : anchor q - 1 ≤ u := by
      have := (abs_le.mp hu).1
      linarith
    linarith
  exact (hU u hu_ge).le


/-- Diverging logarithmic distances from the anchor's vertical to both ends of the closed
window. Source: 03-separation.tex:1168–1171; 02-flags.tex:288–364. -/
theorem coordinate_end_distances (coordinate : ℕ → ℂ → ℂ) (window : ℕ → Set ℂ)
    (anchor : ℕ → ℝ) (error : VanishingModulus) (hfar : Tendsto anchor atTop atTop)
    (hcomparison : ∀ q z, z ∈ closure (window q) →
      |(coordinate q z).re - Real.exp z.re| ≤ error.value z.re) :
    ∃ endDistance : ℕ → ℝ, Tendsto endDistance atTop atTop ∧
      (∀ᶠ q in atTop, ∀ z ∈ closure (window q), z.re = anchor q - 1 →
        ∀ w ∈ closure (window q), w.re = anchor q →
          endDistance q ≤ (coordinate q w).re - (coordinate q z).re) ∧
      (∀ᶠ q in atTop, ∀ z ∈ closure (window q), z.re = anchor q + 1 →
        ∀ w ∈ closure (window q), w.re = anchor q →
          endDistance q ≤ (coordinate q z).re - (coordinate q w).re) := by
  let endDistance : ℕ → ℝ := fun q => Real.exp (anchor q) * (1 - Real.exp (-1)) - 2
  refine ⟨endDistance, ?_, ?_, ?_⟩
  · have h1 : Tendsto (fun q => Real.exp (anchor q)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hfar
    have h_exp_neg : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr h_exp_neg
    have h2 := h1.atTop_mul_const h_pos
    have h3 := tendsto_atTop_add_const_right atTop (-2) h2
    have h4 : endDistance = fun q => Real.exp (anchor q) * (1 - Real.exp (-1)) + (-2) := by
      ext q; ring
    rw [h4]
    exact h3
  · filter_upwards [error_eventually_on_windows anchor error hfar] with q h_err_q z hz hz_re w hw hw_re
    have hz_dist : |(coordinate q z).re - Real.exp z.re| ≤ error.value z.re :=
      hcomparison q z hz
    have hw_dist : |(coordinate q w).re - Real.exp w.re| ≤ error.value w.re :=
      hcomparison q w hw
    have hz_u : |z.re - anchor q| ≤ 1 := by
      rw [hz_re]
      have : (anchor q - 1) - anchor q = -1 := by ring
      rw [this, abs_neg, abs_one]
    have hw_u : |w.re - anchor q| ≤ 1 := by
      rw [hw_re]
      have : anchor q - anchor q = 0 := by ring
      rw [this, abs_zero]
      exact zero_le_one
    have hz_err : error.value z.re ≤ 1 := h_err_q z.re hz_u
    have hw_err : error.value w.re ≤ 1 := h_err_q w.re hw_u
    have hz_bound : |(coordinate q z).re - Real.exp z.re| ≤ 1 := hz_dist.trans hz_err
    have hw_bound : |(coordinate q w).re - Real.exp w.re| ≤ 1 := hw_dist.trans hw_err
    rw [hz_re] at hz_bound
    rw [hw_re] at hw_bound
    have hz_le : (coordinate q z).re ≤ Real.exp (anchor q - 1) + 1 := by
      have := (abs_le.mp hz_bound).2
      linarith
    have hw_ge : Real.exp (anchor q) - 1 ≤ (coordinate q w).re := by
      have := (abs_le.mp hw_bound).1
      linarith
    have h_sub_exp : Real.exp (anchor q - 1) = Real.exp (anchor q) * Real.exp (-1) := by
      have : anchor q - 1 = anchor q + (-1) := sub_eq_add_neg _ _
      rw [this, Real.exp_add]
    have h_alg : Real.exp (anchor q) * (1 - Real.exp (-1)) - 2 =
        Real.exp (anchor q) - Real.exp (anchor q) * Real.exp (-1) - 2 := by ring
    dsimp [endDistance]
    rw [h_alg, ← h_sub_exp]
    linarith
  · filter_upwards [error_eventually_on_windows anchor error hfar] with q h_err_q z hz hz_re w hw hw_re
    have hz_dist : |(coordinate q z).re - Real.exp z.re| ≤ error.value z.re :=
      hcomparison q z hz
    have hw_dist : |(coordinate q w).re - Real.exp w.re| ≤ error.value w.re :=
      hcomparison q w hw
    have hz_u : |z.re - anchor q| ≤ 1 := by
      rw [hz_re]
      have : (anchor q + 1) - anchor q = 1 := by ring
      rw [this, abs_one]
    have hw_u : |w.re - anchor q| ≤ 1 := by
      rw [hw_re]
      have : anchor q - anchor q = 0 := by ring
      rw [this, abs_zero]
      exact zero_le_one
    have hz_err : error.value z.re ≤ 1 := h_err_q z.re hz_u
    have hw_err : error.value w.re ≤ 1 := h_err_q w.re hw_u
    have hz_bound : |(coordinate q z).re - Real.exp z.re| ≤ 1 := hz_dist.trans hz_err
    have hw_bound : |(coordinate q w).re - Real.exp w.re| ≤ 1 := hw_dist.trans hw_err
    rw [hz_re] at hz_bound
    rw [hw_re] at hw_bound
    have hz_ge : Real.exp (anchor q + 1) - 1 ≤ (coordinate q z).re := by
      have := (abs_le.mp hz_bound).1
      linarith
    have hw_le : (coordinate q w).re ≤ Real.exp (anchor q) + 1 := by
      have := (abs_le.mp hw_bound).2
      linarith
    have h_diff_ge : Real.exp (anchor q + 1) - Real.exp (anchor q) - 2 ≤
        (coordinate q z).re - (coordinate q w).re := by linarith
    have h_exp_add : Real.exp (anchor q + 1) = Real.exp (anchor q) * Real.exp 1 :=
      Real.exp_add _ _
    have h_alg2 : Real.exp (anchor q + 1) - Real.exp (anchor q) - 2 =
        Real.exp (anchor q) * (Real.exp 1 - 1) - 2 := by
      rw [h_exp_add]; ring
    rw [h_alg2] at h_diff_ge
    have h_exp_ineq : 1 - Real.exp (-1) ≤ Real.exp 1 - 1 := by
      have h1 : 1 - Real.exp (-1) ≤ 1 := by
        linarith [Real.exp_pos (-1)]
      have h2 : 1 ≤ Real.exp 1 - 1 := by
        linarith [Real.add_one_le_exp (1 : ℝ)]
      exact h1.trans h2
    have h_end_le : endDistance q ≤ Real.exp (anchor q) * (Real.exp 1 - 1) - 2 := by
      dsimp [endDistance]
      have h_mul := mul_le_mul_of_nonneg_left h_exp_ineq (Real.exp_pos (anchor q)).le
      linarith
    exact h_end_le.trans h_diff_ge

end Hilbert16.PackageProofs.TerminalCauchyWindows
