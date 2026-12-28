import Hilbert16.PackageProofs.WeightedMaximum.EventualAngularMaximum
/-!
# Boundedness from the upper and lower half-domain principles

Source: 03-separation.tex:855–886.
-/

open Set Complex

namespace Hilbert16.PackageProofs.WeightedMaximum

/-- The closure of the positive part of a domain has nonnegative coordinate. -/
theorem closure_positive_part_subset {U : Set ℂ} {y : ℂ → ℝ}
    (hy : ContinuousOn y (closure U)) :
    closure (U ∩ y ⁻¹' Ioi 0) ⊆ closure U ∩ y ⁻¹' Ici 0 := by
  have hsub : closure (U ∩ y ⁻¹' Ioi 0) ⊆ closure U :=
    closure_mono inter_subset_left
  have hmaps : MapsTo y (U ∩ y ⁻¹' Ioi 0) (Ioi 0) := fun _ hw => hw.2
  intro w hw
  refine ⟨hsub hw, ?_⟩
  change 0 ≤ y w
  simpa only [closure_Ioi, mem_Ici] using hmaps.closure_of_continuousOn (hy.mono hsub) hw

/-- The positive part has no new boundary except at zero coordinate inside the
original domain. Global continuity of the coordinate is unnecessary. -/
theorem frontier_positive_part_subset {U : Set ℂ} {y : ℂ → ℝ}
    (hU : IsOpen U) (hy : ContinuousOn y (closure U)) :
    frontier (U ∩ y ⁻¹' Ioi 0) ⊆ frontier U ∪ (U ∩ y ⁻¹' {0}) := by
  have hV : IsOpen (U ∩ y ⁻¹' Ioi 0) :=
    (hy.mono subset_closure).isOpen_inter_preimage hU isOpen_Ioi
  intro w hw
  have hwcl := closure_positive_part_subset hy (frontier_subset_closure hw)
  by_cases hwU : w ∈ U
  · right
    refine ⟨hwU, ?_⟩
    change y w = 0
    by_contra hne
    have hwV : w ∈ U ∩ y ⁻¹' Ioi 0 :=
      ⟨hwU, lt_of_le_of_ne hwcl.2 (Ne.symm hne)⟩
    exact (hV.frontier_eq ▸ hw).2 hwV
  · left
    rw [hU.frontier_eq]
    exact ⟨hwcl.1, hwU⟩


/-- The upper and lower principles bound the whole original closure.
The real-locus bound enters this preliminary estimate; the angular and
growth starts do not appear in it. -/
theorem norm_le_max_on_closure_of_eventual_half_ranges
    {U : Set ℂ} {f φ : ℂ → ℂ} {a δ A B C D : ℝ}
    (hU : IsOpen U) (hf : DiffContOnCl ℂ f U) (hφ : DiffContOnCl ℂ φ U)
    (ha : 1 < a) (hδ : 0 ≤ δ)
    (hhalf : a * (Real.pi / 4 + δ) < Real.pi / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hangle : ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ →
      (0 ≤ w.im → -δ ≤ (φ w).im ∧ (φ w).im ≤ Real.pi / 2 + δ) ∧
      (w.im ≤ 0 → -(Real.pi / 2 + δ) ≤ (φ w).im ∧ (φ w).im ≤ δ))
    (hproper : ∀ T : ℝ, ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (φ w).re)
    (hgrowth : ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ →
      ‖f w‖ ≤ A * Real.exp (B * Real.exp (φ w).re))
    (hreal : ∀ w ∈ U, w.im = 0 → ‖f w‖ ≤ D)
    (hfront : ∀ w ∈ frontier U, ‖f w‖ ≤ C)
    : ∀ z ∈ closure U, ‖f z‖ ≤ max C D := by
  let V := U ∩ Complex.im ⁻¹' Ioi 0
  let W := U ∩ (fun w : ℂ => -w.im) ⁻¹' Ioi 0
  have hVsub : V ⊆ U := inter_subset_left
  have hWsub : W ⊆ U := inter_subset_left
  have hVcl : closure V ⊆ closure U := closure_mono hVsub
  have hWcl : closure W ⊆ closure U := closure_mono hWsub
  have hM : 0 ≤ max C D := hC.trans (le_max_left _ _)
  have ha0 : 0 ≤ a := by linarith
  have hhalf0 : 0 ≤ a * (Real.pi / 4 + δ) := mul_nonneg ha0 (by linarith [Real.pi_pos])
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
  intro w hw
  simpa only [closure_Iic, mem_Iic] using
    hboundU.closure_of_continuousOn hf.continuousOn.norm hw


end Hilbert16.PackageProofs.WeightedMaximum
