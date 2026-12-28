import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.StateForcing
/-! # Oscillation bounded by two additive action tails

The primitive of the two half-rate tails bounds every pair of states in
the retained middle interval, independently of its total length.
Source: 10-terminal.tex:973–1004.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Two decaying action tails bound the oscillation on every fixed-cut middle.
Source: 10-terminal.tex:973–1004. -/
theorem half_rate_oscillation (f f' : ℝ → ℝ) (L T A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ u ∈ Icc T (L - T), HasDerivAt f (f' u) u)
    (hb : ∀ u ∈ Icc T (L - T),
      |f' u| ≤ A * (Real.exp (-u / 2) + Real.exp (-(L - u) / 2))) :
    ∀ u ∈ Icc T (L - T), ∀ v ∈ Icc T (L - T),
      |f u - f v| ≤ 8 * A * Real.exp (-T / 2) := by
  let g : ℝ → ℝ := fun u => 2 * A * (Real.exp ((u - L) / 2) - Real.exp (-u / 2))
  let g' : ℝ → ℝ := fun u => A * (Real.exp (-u / 2) + Real.exp (-(L - u) / 2))
  have hg (u : ℝ) : HasDerivAt g (g' u) u := by
    have hd := (((((hasDerivAt_id u).sub_const L).div_const 2).exp).sub
      (((hasDerivAt_id u).neg.div_const 2).exp)).const_mul (2 * A)
    convert hd using 1
    · rfl
    · dsimp only [g', id_eq, Pi.neg_apply]
      rw [show -(L - u) / 2 = (u - L) / 2 by ring]
      ring
  have hminus : MonotoneOn (fun u => g u - f u) (Icc T (L - T)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro u hu
      exact ((hg u).sub (hf u hu)).continuousAt.continuousWithinAt
    · intro u hu
      exact ((hg u).sub (hf u (interior_subset hu))).differentiableAt.differentiableWithinAt
    · intro u hu
      change 0 ≤ deriv (g - f) u
      rw [((hg u).sub (hf u (interior_subset hu))).deriv]
      exact sub_nonneg.mpr ((le_abs_self _).trans (hb u (interior_subset hu)))
  have hplus : MonotoneOn (fun u => g u + f u) (Icc T (L - T)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro u hu
      exact ((hg u).add (hf u hu)).continuousAt.continuousWithinAt
    · intro u hu
      exact ((hg u).add (hf u (interior_subset hu))).differentiableAt.differentiableWithinAt
    · intro u hu
      change 0 ≤ deriv (g + f) u
      rw [((hg u).add (hf u (interior_subset hu))).deriv]
      have hh := (neg_abs_le (f' u)).trans' (neg_le_neg (hb u (interior_subset hu)))
      change 0 ≤ g' u + f' u
      linarith only [hh]
  have hgBound (u : ℝ) (hu : u ∈ Icc T (L - T)) : |g u| ≤ 4 * A * Real.exp (-T / 2) := by
    have h1 : Real.exp ((u - L) / 2) ≤ Real.exp (-T / 2) := Real.exp_le_exp.mpr (by linarith only [hu.2])
    have h2 : Real.exp (-u / 2) ≤ Real.exp (-T / 2) := Real.exp_le_exp.mpr (by linarith only [hu.1])
    calc
      |g u| = (2 * A) * |Real.exp ((u - L) / 2) - Real.exp (-u / 2)| := by
        dsimp only [g]
        rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hA)]
      _ ≤ (2 * A) * (Real.exp ((u - L) / 2) + Real.exp (-u / 2)) :=
        mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs, Real.abs_exp] using (norm_sub_le (Real.exp ((u - L) / 2)) (Real.exp (-u / 2)))) (mul_nonneg (by norm_num) hA)
      _ ≤ 4 * A * Real.exp (-T / 2) := by nlinarith only [h1, h2, hA]
  have hordered (u : ℝ) (hu : u ∈ Icc T (L - T)) (v : ℝ)
      (hv : v ∈ Icc T (L - T)) (huv : u ≤ v) : |f u - f v| ≤ 8 * A * Real.exp (-T / 2) := by
    have hm := hminus hu hv huv
    have hp := hplus hu hv huv
    have hab : |f u - f v| ≤ g v - g u := abs_le.mpr ⟨by linarith only [hm], by linarith only [hp]⟩
    calc
      |f u - f v| ≤ g v - g u := hab
      _ ≤ |g v - g u| := le_abs_self _
      _ ≤ |g v| + |g u| := by simpa only [Real.norm_eq_abs] using norm_sub_le (g v) (g u)
      _ ≤ 8 * A * Real.exp (-T / 2) := by linarith only [hgBound u hu, hgBound v hv]
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · exact hordered u hu v hv huv
  · rw [abs_sub_comm]
    exact hordered v hv u hu hvu

end Hilbert16.RawPackets.AdditiveBActionNormalization
