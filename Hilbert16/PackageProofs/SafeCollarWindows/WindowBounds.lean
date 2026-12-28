import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Hilbert16.PackageProofs.CommonSafeColumns.Lattice
/-!
# Sweep stability on an exceptional collar window

A large exceptional constant `D` gives the preceding logarithm the speed
`≳ e^D`. Its collar window `|f_p(u) - f_p(u_*)| ≤ C log(2 + D)` therefore has
real width `O(e^{-D} log(2 + D))`. On this window the polynomially controlled
speed `Z_j Λ_j` of the sweep changes by a bounded factor, so the sweep moves by
`e^{-D} poly(D) = o(1)`. Source: 02-flags.tex:900–917.
-/

noncomputable section

namespace Hilbert16.PackageProofs.SafeCollarWindows

open Set
open Hilbert16.PackageProofs.CommonSafeColumns

/-- A lower bound for the derivative gives a lower bound for the change. -/
theorem mul_abs_sub_le_of_le_deriv {F : ℝ → ℝ} {s0 m u t : ℝ} (hF : Differentiable ℝ F)
    (hm : ∀ s, s0 ≤ s → m ≤ deriv F s) (hm0 : 0 ≤ m) (hu : s0 ≤ u) (ht : s0 ≤ t) :
    m * |t - u| ≤ |F t - F u| := by
  rcases lt_trichotomy u t with h | h | h
  · obtain ⟨ξ, hξ, heq⟩ := exists_sub_eq_deriv_mul hF h
    have hξm := hm ξ (by linarith [hξ.1])
    have hpos : 0 < t - u := sub_pos.mpr h
    rw [abs_of_pos hpos, heq, abs_of_nonneg (mul_nonneg (hm0.trans hξm) hpos.le)]
    exact mul_le_mul_of_nonneg_right hξm hpos.le
  · subst h; simp
  · obtain ⟨ξ, hξ, heq⟩ := exists_sub_eq_deriv_mul hF h
    have hξm := hm ξ (by linarith [hξ.1])
    have hpos : 0 < u - t := sub_pos.mpr h
    rw [abs_sub_comm t u, abs_sub_comm (F t) (F u), abs_of_pos hpos, heq,
      abs_of_nonneg (mul_nonneg (hm0.trans hξm) hpos.le)]
    exact mul_le_mul_of_nonneg_right hξm hpos.le

/-- Mean value bound on a real segment. -/
theorem abs_sub_le_of_abs_deriv_le_uIcc {f : ℝ → ℝ} {V u t : ℝ} (hf : Differentiable ℝ f)
    (hV : ∀ s ∈ uIcc u t, |deriv f s| ≤ V) : |f t - f u| ≤ V * |t - u| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := deriv f)
    (s := uIcc u t) (fun s _ => (hf s).hasDerivAt.hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hV s hs) (convex_uIcc u t)
    left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using this

/-- The quantitative core of the collar assertion. The window lies where the
preceding logarithm moves by `O(log(2 + D))` at speed `≳ e^D`; there the
owning speed changes by at most a factor two. -/
theorem collar_sweep_change {x Fj Fp : ℝ → ℝ} {s0 G B Cw D u t : ℝ} {P : ℕ}
    (hx : Differentiable ℝ x) (hFj : Differentiable ℝ Fj) (hΛj : Differentiable ℝ (deriv Fj))
    (hFp : Differentiable ℝ Fp) (hG : 0 < G) (hCw : 0 ≤ Cw) (hD1 : 1 ≤ D)
    (hslope : ∀ s, s0 ≤ s → deriv x s ≤ G * Real.exp (Fj s) * deriv Fj s)
    (hxpos : ∀ s, s0 ≤ s → 0 < deriv x s)
    (hΛpos : ∀ s, s0 ≤ s → 0 < deriv Fj s)
    (hsecond : ∀ s, s0 ≤ s → |deriv (deriv Fj) s| ≤ (deriv Fj s) ^ 2)
    (hspeed : ∀ s, s0 ≤ s → Real.exp D * Real.exp (-B) / G ≤ deriv Fp s)
    (hu : s0 ≤ u) (ht : s0 ≤ t)
    (hfu : Real.exp (Fj u) ≤ D ^ 2) (hΛu : deriv Fj u ≤ G * (2 * D) ^ (P + 1))
    (hwin : |Fp t - Fp u| ≤ Cw * Real.log (2 + D))
    (hsmall : 2 * (G * (2 * D) ^ (P + 1)) *
      (2 * Cw * G * Real.exp B * D * Real.exp (-D)) ≤ 1) :
    |x t - x u| ≤ G * (Real.exp 1 * D ^ 2) * (2 * (G * (2 * D) ^ (P + 1))) *
      (2 * Cw * G * Real.exp B * D * Real.exp (-D)) := by
  set W := 2 * Cw * G * Real.exp B * D * Real.exp (-D) with hW
  set L := G * (2 * D) ^ (P + 1) with hL
  have hW0 : 0 ≤ W := by rw [hW]; have : (0 : ℝ) ≤ D := by linarith
                         positivity
  have hseg : ∀ s ∈ uIcc u t, s0 ≤ s := fun s hs => by
    rcases le_total u t with h | h
    · rw [uIcc_of_le h] at hs; linarith [hs.1]
    · rw [uIcc_of_ge h] at hs; linarith [hs.1]
  -- the window is short
  have hc : 0 < Real.exp D * Real.exp (-B) / G := by positivity
  have hlog : Real.log (2 + D) ≤ 2 * D := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + D by linarith)
    linarith
  have htu : |t - u| ≤ W := by
    have h1 := mul_abs_sub_le_of_le_deriv hFp hspeed hc.le hu ht
    have h2 : Real.exp D * Real.exp (-B) / G * |t - u| ≤ Cw * (2 * D) :=
      h1.trans (hwin.trans (mul_le_mul_of_nonneg_left hlog hCw))
    have heq : W = Cw * (2 * D) / (Real.exp D * Real.exp (-B) / G) := by
      rw [hW, Real.exp_neg, Real.exp_neg]
      field_simp
    rw [heq, le_div_iff₀ hc]
    linarith
  -- the owning speed changes by at most a factor two
  have hL0 : 0 < deriv Fj u := hΛpos u hu
  have hWL : 2 * deriv Fj u * W ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hW0) hsmall
  have hΛseg : ∀ s ∈ uIcc u t, deriv Fj s ≤ 2 * deriv Fj u := by
    intro s hs
    have hs0 := hseg s hs
    have hder : ∀ y ∈ Ici s0, HasDerivWithinAt (fun y => (deriv Fj y)⁻¹)
        (-(deriv (deriv Fj) y) / (deriv Fj y) ^ 2) (Ici s0) y :=
      fun y hy => ((hΛj y).hasDerivAt.fun_inv (hΛpos y hy).ne').hasDerivWithinAt
    have hbd : ∀ y ∈ Ici s0, ‖-(deriv (deriv Fj) y) / (deriv Fj y) ^ 2‖ ≤ 1 := by
      intro y hy
      have hp : 0 < (deriv Fj y) ^ 2 := pow_pos (hΛpos y hy) 2
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hp, div_le_one hp]
      exact hsecond y hy
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Ici s0)
      (show u ∈ Ici s0 from hu) (show s ∈ Ici s0 from hs0)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hlip
    have hsu : |s - u| ≤ |t - u| := abs_sub_left_of_mem_uIcc hs
    have hW2 : W ≤ (deriv Fj u)⁻¹ / 2 := by
      rw [show (deriv Fj u)⁻¹ / 2 = 1 / (2 * deriv Fj u) by ring, le_div_iff₀ (by positivity)]
      linarith
    have hinv : (2 * deriv Fj u)⁻¹ ≤ (deriv Fj s)⁻¹ := by
      have e : (2 * deriv Fj u)⁻¹ = (deriv Fj u)⁻¹ / 2 := by ring
      have := (abs_le.mp hlip).1
      rw [e]
      linarith
    exact (inv_le_inv₀ (by positivity) (hΛpos s hs0)).mp hinv
  -- hence the owning logarithm moves by at most one
  have hFseg : ∀ s ∈ uIcc u t, Fj s ≤ Fj u + 1 := by
    intro s hs
    have hsub : uIcc u s ⊆ uIcc u t := uIcc_subset_uIcc left_mem_uIcc hs
    have h1 := abs_sub_le_of_abs_deriv_le_uIcc (f := Fj) (V := 2 * deriv Fj u) (u := u) (t := s)
      hFj (fun y hy => by
        rw [abs_of_pos (hΛpos y (hseg y (hsub hy)))]
        exact hΛseg y (hsub hy))
    have hsu : |s - u| ≤ |t - u| := abs_sub_left_of_mem_uIcc hs
    have h2 : 2 * deriv Fj u * |s - u| ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (hsu.trans htu) (by positivity)) hWL
    have := (abs_le.mp (h1.trans h2)).2
    linarith
  -- the sweep speed is bounded on the window
  have hxseg : ∀ s ∈ uIcc u t, |deriv x s| ≤ G * (Real.exp 1 * D ^ 2) * (2 * L) := by
    intro s hs
    have hs0 := hseg s hs
    rw [abs_of_pos (hxpos s hs0)]
    have e1 : Real.exp (Fj s) ≤ Real.exp 1 * D ^ 2 := by
      calc Real.exp (Fj s) ≤ Real.exp (Fj u + 1) := Real.exp_le_exp.mpr (hFseg s hs)
        _ = Real.exp 1 * Real.exp (Fj u) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp 1 * D ^ 2 := by gcongr
    have e2 : deriv Fj s ≤ 2 * L := (hΛseg s hs).trans (by linarith)
    have hsp := hΛpos s hs0
    calc deriv x s ≤ G * Real.exp (Fj s) * deriv Fj s := hslope s hs0
      _ ≤ G * (Real.exp 1 * D ^ 2) * (2 * L) := by gcongr
  have hfinal := abs_sub_le_of_abs_deriv_le_uIcc hx hxseg
  calc |x t - x u| ≤ G * (Real.exp 1 * D ^ 2) * (2 * L) * |t - u| := hfinal
    _ ≤ G * (Real.exp 1 * D ^ 2) * (2 * L) * W := by
        have : 0 ≤ L := by rw [hL]; have : (0 : ℝ) ≤ D := by linarith
                           positivity
        gcongr

end Hilbert16.PackageProofs.SafeCollarWindows
