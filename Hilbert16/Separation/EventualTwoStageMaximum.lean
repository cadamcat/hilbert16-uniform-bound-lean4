import Hilbert16.Separation.EventualAngularMaximum
import Hilbert16.Separation.TwoStageMaximum
/-!
The two-stage maximum principle preserves the original domain even
when the upper and lower angular ranges hold only at infinity.
Arbitrary real-ray bounds and growth constants disappear after the
full-domain stage. Source: §3, lines 855–886.
-/

open Set Complex

namespace Hilbert16.Separation

/-- Eventual half-strip bounds suffice for both maximum-principle
stages on the unchanged domain. Neither the real-ray bound nor any
tail start appears in the final boundary estimate. -/
theorem norm_le_of_real_locus_bound_of_eventual_angles
    {U : Set ℂ} {f φ : ℂ → ℂ} {a b δ A B C D : ℝ}
    (hU : IsOpen U) (hf : DiffContOnCl ℂ f U) (hφ : DiffContOnCl ℂ φ U)
    (ha : 1 < a) (hb : 0 < b) (hδ : 0 ≤ δ)
    (hhalf : a * (Real.pi / 4 + δ) < Real.pi / 2)
    (hfull : b * (Real.pi / 2 + δ) < Real.pi / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hangle : ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ →
      (0 ≤ w.im → -δ ≤ (φ w).im ∧ (φ w).im ≤ Real.pi / 2 + δ) ∧
      (w.im ≤ 0 → -(Real.pi / 2 + δ) ≤ (φ w).im ∧ (φ w).im ≤ δ))
    (hproper : ∀ T : ℝ, ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (φ w).re)
    (hgrowth : ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ →
      ‖f w‖ ≤ A * Real.exp (B * Real.exp (φ w).re))
    (hreal : ∀ w ∈ U, w.im = 0 → ‖f w‖ ≤ D)
    (hfront : ∀ w ∈ frontier U, ‖f w‖ ≤ C)
    {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ C := by
  let V := U ∩ Complex.im ⁻¹' Ioi 0
  let W := U ∩ (fun w : ℂ => -w.im) ⁻¹' Ioi 0
  have hVsub : V ⊆ U := inter_subset_left
  have hWsub : W ⊆ U := inter_subset_left
  have hVcl : closure V ⊆ closure U := closure_mono hVsub
  have hWcl : closure W ⊆ closure U := closure_mono hWsub
  have hM : 0 ≤ max C D := hC.trans (le_max_left _ _)
  have ha0 : 0 ≤ a := by linarith
  have hhalf0 : 0 ≤ a * (Real.pi / 4 + δ) := mul_nonneg ha0 (by linarith [Real.pi_pos])
  have hfull0 : 0 ≤ b * (Real.pi / 2 + δ) := mul_nonneg hb.le (by linarith [Real.pi_pos])
  obtain ⟨angleRadius, hangleRadius⟩ := hangle
  obtain ⟨growthRadius, hgrowthRadius⟩ := hgrowth
  have hVsign : ∀ w ∈ closure V, 0 ≤ w.im := by
    intro w hw
    exact (closure_positive_part_subset continuous_im.continuousOn hw).2
  have hWsign : ∀ w ∈ closure W, w.im ≤ 0 := by
    intro w hw
    have h := (closure_positive_part_subset continuous_im.neg.continuousOn hw).2
    simpa using h
  have hVbound : ∀ w ∈ V, ‖f w‖ ≤ max C D := by
    intro w hw
    apply norm_le_of_exp_exp_growth_in_eventual_coordinate (hf.mono hVsub) (hφ.mono hVsub)
      ha hhalf0 hhalf hA hB hM (center := Real.pi / 4) ?_ ?_ ?_ ?_ hw
    · refine ⟨angleRadius, ?_⟩
      intro q hq hnorm
      have hrange := (hangleRadius q (hVcl hq) hnorm).1 (hVsign q hq)
      rw [abs_mul, abs_of_nonneg ha0]
      apply mul_le_mul_of_nonneg_left _ ha0
      exact abs_le.mpr ⟨by linarith [hrange.1], by linarith [hrange.2]⟩
    · intro T
      obtain ⟨R, hR⟩ := hproper T
      exact ⟨R, fun q hq hnorm => hR q (hVcl hq) hnorm⟩
    · exact ⟨growthRadius, fun q hq hnorm => hgrowthRadius q (hVcl hq) hnorm⟩
    · intro q hq
      rcases frontier_positive_part_subset hU continuous_im.continuousOn hq with hq | hq
      · exact (hfront q hq).trans (le_max_left _ _)
      · exact (hreal q hq.1 hq.2).trans (le_max_right _ _)
  have hWbound : ∀ w ∈ W, ‖f w‖ ≤ max C D := by
    intro w hw
    apply norm_le_of_exp_exp_growth_in_eventual_coordinate (hf.mono hWsub) (hφ.mono hWsub)
      ha hhalf0 hhalf hA hB hM (center := -(Real.pi / 4)) ?_ ?_ ?_ ?_ hw
    · refine ⟨angleRadius, ?_⟩
      intro q hq hnorm
      have hrange := (hangleRadius q (hWcl hq) hnorm).2 (hWsign q hq)
      rw [abs_mul, abs_of_nonneg ha0]
      apply mul_le_mul_of_nonneg_left _ ha0
      exact abs_le.mpr ⟨by linarith [hrange.1], by linarith [hrange.2]⟩
    · intro T
      obtain ⟨R, hR⟩ := hproper T
      exact ⟨R, fun q hq hnorm => hR q (hWcl hq) hnorm⟩
    · exact ⟨growthRadius, fun q hq hnorm => hgrowthRadius q (hWcl hq) hnorm⟩
    · intro q hq
      rcases frontier_positive_part_subset hU continuous_im.neg.continuousOn hq with hq | hq
      · exact (hfront q hq).trans (le_max_left _ _)
      · have hzero : -q.im = 0 := hq.2
        exact (hreal q hq.1 (by linarith)).trans (le_max_right _ _)
  have hboundU : MapsTo (fun w => ‖f w‖) U (Iic (max C D)) := by
    intro w hw
    rcases lt_trichotomy 0 w.im with hpos | hzero | hneg
    · exact hVbound w ⟨hw, hpos⟩
    · exact (hreal w hw hzero.symm).trans (le_max_right _ _)
    · exact hWbound w ⟨hw, by change 0 < -w.im; linarith⟩
  have hboundCl : ∀ w ∈ closure U, ‖f w‖ ≤ max C D := by
    intro w hw
    simpa only [closure_Iic, mem_Iic] using
      hboundU.closure_of_continuousOn hf.continuousOn.norm hw
  apply norm_le_of_bounded_in_eventual_coordinate hf hφ hb hfull0 hfull hC hM
    (center := 0) ?_ hproper hboundCl hfront hz
  refine ⟨angleRadius, ?_⟩
  intro w hw hnorm
  have hranges := hangleRadius w hw hnorm
  have hfullangle : |(φ w).im| ≤ Real.pi / 2 + δ := by
    rcases le_total 0 w.im with him | him
    · obtain ⟨hlo, hhi⟩ := hranges.1 him
      exact abs_le.mpr ⟨by linarith [Real.pi_pos], hhi⟩
    · obtain ⟨hlo, hhi⟩ := hranges.2 him
      exact abs_le.mpr ⟨hlo, by linarith [Real.pi_pos]⟩
  rw [sub_zero, abs_mul, abs_of_pos hb]
  exact mul_le_mul_of_nonneg_left hfullangle hb.le

/-- Restoring a uniformly bounded correction costs twice its norm.
Eventual angular and growth bounds leave the original domain and its
fixed left boundary intact; all preliminary constants disappear. -/
theorem norm_le_of_holomorphic_correction_of_eventual_angles
    {U : Set ℂ} {f g φ : ℂ → ℂ} {a b δ A B C D E : ℝ}
    (hU : IsOpen U) (hg : DiffContOnCl ℂ g U) (hφ : DiffContOnCl ℂ φ U)
    (ha : 1 < a) (hb : 0 < b) (hδ : 0 ≤ δ)
    (hhalf : a * (Real.pi / 4 + δ) < Real.pi / 2)
    (hfull : b * (Real.pi / 2 + δ) < Real.pi / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hangle : ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ →
      (0 ≤ w.im → -δ ≤ (φ w).im ∧ (φ w).im ≤ Real.pi / 2 + δ) ∧
      (w.im ≤ 0 → -(Real.pi / 2 + δ) ≤ (φ w).im ∧ (φ w).im ≤ δ))
    (hproper : ∀ T : ℝ, ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (φ w).re)
    (hgrowth : ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ →
      ‖f w‖ ≤ A * Real.exp (B * Real.exp (φ w).re))
    (hreal : ∀ w ∈ U, w.im = 0 → ‖f w‖ ≤ D)
    (hfront : ∀ w ∈ frontier U, ‖f w‖ ≤ C)
    (herror : ∀ w ∈ closure U, ‖f w - g w‖ ≤ E)
    {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ C + 2 * E := by
  have hnorm : ∀ w ∈ closure U, ‖g w‖ ≤ ‖f w‖ + E := by
    intro w hw
    calc
      ‖g w‖ = ‖f w - (f w - g w)‖ := by congr 1; abel
      _ ≤ ‖f w‖ + ‖f w - g w‖ := norm_sub_le _ _
      _ ≤ ‖f w‖ + E := add_le_add le_rfl (herror w hw)
  obtain ⟨growthRadius, hgrowthRadius⟩ := hgrowth
  have hggrowth : ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ →
      ‖g w‖ ≤ (A + E) * Real.exp (B * Real.exp (φ w).re) := by
    refine ⟨growthRadius, ?_⟩
    intro w hw hnormw
    have hexp : 1 ≤ Real.exp (B * Real.exp (φ w).re) :=
      Real.one_le_exp (mul_nonneg hB (Real.exp_pos _).le)
    have hpaid := mul_le_mul_of_nonneg_left hexp hE
    have hbound := (hnorm w hw).trans (add_le_add (hgrowthRadius w hw hnormw) le_rfl)
    nlinarith
  have hgmax : ‖g z‖ ≤ C + E := by
    apply norm_le_of_real_locus_bound_of_eventual_angles hU hg hφ ha hb hδ hhalf hfull
      (add_nonneg hA hE) hB (add_nonneg hC hE) hangle hproper hggrowth (D := D + E)
      ?_ ?_ hz
    · intro w hw him
      exact (hnorm w (subset_closure hw)).trans (add_le_add (hreal w hw him) le_rfl)
    · intro w hw
      exact (hnorm w (frontier_subset_closure hw)).trans (add_le_add (hfront w hw) le_rfl)
  calc
    ‖f z‖ = ‖g z + (f z - g z)‖ := by congr 1; abel
    _ ≤ ‖g z‖ + ‖f z - g z‖ := norm_add_le _ _
    _ ≤ (C + E) + E := add_le_add hgmax (herror z (subset_closure hz))
    _ = C + 2 * E := by ring

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_le_of_real_locus_bound_of_eventual_angles
#print axioms Hilbert16.Separation.norm_le_of_holomorphic_correction_of_eventual_angles
