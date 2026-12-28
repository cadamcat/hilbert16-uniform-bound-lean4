import Hilbert16.MixedLayers.Weighted.Pending.WindowPeriodCounting
import Hilbert16.SafeColumns.CollarWindow
import Hilbert16.SafeColumns.Collars
import Hilbert16.SafeColumns.Lattice
/-! # Sweep stability on a finite interval -/

noncomputable section

namespace Hilbert16.SafeColumns

open Set

private theorem mul_abs_sub_le_of_le_deriv_on_Icc {F : ℝ → ℝ} {a b M u t : ℝ}
    (hF : Differentiable ℝ F) (hM : ∀ s ∈ Icc a b, M ≤ deriv F s)
    (hM0 : 0 ≤ M) (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) :
    M * |t - u| ≤ |F t - F u| := by
  rcases lt_trichotomy u t with h | h | h
  · obtain ⟨ξ, hξ, heq⟩ := exists_sub_eq_deriv_mul hF h
    have hξm := hM ξ ⟨by linarith [hu.1, hξ.1], by linarith [ht.2, hξ.2]⟩
    have hpos : 0 < t - u := sub_pos.mpr h
    rw [abs_of_pos hpos, heq, abs_of_nonneg (mul_nonneg (hM0.trans hξm) hpos.le)]
    exact mul_le_mul_of_nonneg_right hξm hpos.le
  · subst h; simp
  · obtain ⟨ξ, hξ, heq⟩ := exists_sub_eq_deriv_mul hF h
    have hξm := hM ξ ⟨by linarith [ht.1, hξ.1], by linarith [hu.2, hξ.2]⟩
    have hpos : 0 < u - t := sub_pos.mpr h
    rw [abs_sub_comm t u, abs_sub_comm (F t) (F u), abs_of_pos hpos, heq,
      abs_of_nonneg (mul_nonneg (hM0.trans hξm) hpos.le)]
    exact mul_le_mul_of_nonneg_right hξm hpos.le

theorem collar_sweep_change_on_Icc {x Fj Fp : ℝ → ℝ} {s0 s1 G B Cw D u t : ℝ} {P : ℕ}
    (hx : Differentiable ℝ x) (hFj : Differentiable ℝ Fj) (hΛj : Differentiable ℝ (deriv Fj))
    (hFp : Differentiable ℝ Fp) (hG : 0 < G) (hCw : 0 ≤ Cw) (hD1 : 1 ≤ D)
    (hslope : ∀ s, s ∈ Icc s0 s1 → deriv x s ≤ G * Real.exp (Fj s) * deriv Fj s)
    (hxpos : ∀ s, s ∈ Icc s0 s1 → 0 < deriv x s)
    (hΛpos : ∀ s, s ∈ Icc s0 s1 → 0 < deriv Fj s)
    (hsecond : ∀ s, s ∈ Icc s0 s1 → |deriv (deriv Fj) s| ≤ (deriv Fj s) ^ 2)
    (hspeed : ∀ s, s ∈ Icc s0 s1 → Real.exp D * Real.exp (-B) / G ≤ deriv Fp s)
    (hu : u ∈ Icc s0 s1) (ht : t ∈ Icc s0 s1)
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
  have hseg : uIcc u t ⊆ Icc s0 s1 := uIcc_subset_Icc hu ht
  -- the window is short
  have hc : 0 < Real.exp D * Real.exp (-B) / G := by positivity
  have hlog : Real.log (2 + D) ≤ 2 * D := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + D by linarith)
    linarith
  have htu : |t - u| ≤ W := by
    have h1 := mul_abs_sub_le_of_le_deriv_on_Icc hFp hspeed hc.le hu ht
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
    have hs0 := hseg hs
    have hder : ∀ y ∈ Icc s0 s1, HasDerivWithinAt (fun y => (deriv Fj y)⁻¹)
        (-(deriv (deriv Fj) y) / (deriv Fj y) ^ 2) (Icc s0 s1) y :=
      fun y hy => ((hΛj y).hasDerivAt.fun_inv (hΛpos y hy).ne').hasDerivWithinAt
    have hbd : ∀ y ∈ Icc s0 s1, ‖-(deriv (deriv Fj) y) / (deriv Fj y) ^ 2‖ ≤ 1 := by
      intro y hy
      have hp : 0 < (deriv Fj y) ^ 2 := pow_pos (hΛpos y hy) 2
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hp, div_le_one hp]
      exact hsecond y hy
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Icc s0 s1)
      hu hs0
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
        rw [abs_of_pos (hΛpos y (hseg (hsub hy)))]
        exact hΛseg y (hsub hy))
    have hsu : |s - u| ≤ |t - u| := abs_sub_left_of_mem_uIcc hs
    have h2 : 2 * deriv Fj u * |s - u| ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (hsu.trans htu) (by positivity)) hWL
    have := (abs_le.mp (h1.trans h2)).2
    linarith
  -- the sweep speed is bounded on the window
  have hxseg : ∀ s ∈ uIcc u t, |deriv x s| ≤ G * (Real.exp 1 * D ^ 2) * (2 * L) := by
    intro s hs
    have hs0 := hseg hs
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

end Hilbert16.SafeColumns
