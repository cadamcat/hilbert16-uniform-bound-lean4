import Hilbert16.Separation.AngularMaximum
import Hilbert16.Separation.ExponentialBarrier
/-!
Two-stage maximum principle on upper and lower parts of an unbounded domain.
The first stage uses a finite bound on the original real locus; the full-domain
stage removes that bound. The holomorphic coordinate may have a small imaginary
error on the real locus. See §3, the weighted maximum estimate, lines 855–886.
-/

open Set Complex

namespace Hilbert16.Separation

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

private theorem norm_le_on_frontier_positive_part
    {U : Set ℂ} {f : ℂ → ℂ} {y : ℂ → ℝ} {C D : ℝ}
    (hU : IsOpen U) (hy : ContinuousOn y (closure U))
    (hfront : ∀ w ∈ frontier U, ‖f w‖ ≤ C)
    (hzero : ∀ w ∈ U, y w = 0 → ‖f w‖ ≤ D) :
    ∀ w ∈ frontier (U ∩ y ⁻¹' Ioi 0), ‖f w‖ ≤ max C D := by
  intro w hw
  rcases frontier_positive_part_subset hU hy hw with hw | hw
  · exact (hfront w hw).trans (le_max_left _ _)
  · exact (hzero w hw.1 hw.2).trans (le_max_right _ _)

private theorem upper_angle_with_error {a δ Y : ℝ}
    (ha : 0 ≤ a) (hY : -δ ≤ Y ∧ Y ≤ Real.pi / 2 + δ) :
    |a * (Y - Real.pi / 4)| ≤ a * (Real.pi / 4 + δ) := by
  rw [abs_mul, abs_of_nonneg ha]
  gcongr
  exact abs_le.mpr ⟨by linarith [hY.1], by linarith [hY.2]⟩

private theorem lower_angle_with_error {a δ Y : ℝ}
    (ha : 0 ≤ a) (hY : -(Real.pi / 2 + δ) ≤ Y ∧ Y ≤ δ) :
    |a * (Y + Real.pi / 4)| ≤ a * (Real.pi / 4 + δ) := by
  rw [abs_mul, abs_of_nonneg ha]
  gcongr
  exact abs_le.mpr ⟨by linarith [hY.1], by linarith [hY.2]⟩

/-- An arbitrary finite real-locus bound and logarithmic growth constants disappear
after the half-domain and full-domain maximum principles are applied in that order.
The domain is split by the original real ray, allowing imaginary coordinate error. -/
theorem norm_le_of_real_locus_bound
    {U : Set ℂ} {f φ : ℂ → ℂ} {a b δ A B C D : ℝ}
    (hU : IsOpen U) (hf : DiffContOnCl ℂ f U) (hφ : DiffContOnCl ℂ φ U)
    (ha : 1 < a) (hb : 0 < b)
    (hhalf : a * (Real.pi / 4 + δ) < Real.pi / 2)
    (hfull : b * (Real.pi / 2 + δ) < Real.pi / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hupper : ∀ w ∈ closure U, 0 ≤ w.im →
      -δ ≤ (φ w).im ∧ (φ w).im ≤ Real.pi / 2 + δ)
    (hlower : ∀ w ∈ closure U, w.im ≤ 0 →
      -(Real.pi / 2 + δ) ≤ (φ w).im ∧ (φ w).im ≤ δ)
    (hproper : ∀ T : ℝ, ∃ R : ℝ,
      ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (φ w).re)
    (hgrowth : ∀ w ∈ closure U,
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
  have hVsign : ∀ w ∈ closure V, 0 ≤ w.im := by
    intro w hw
    exact (closure_positive_part_subset continuous_im.continuousOn hw).2
  have hWsign : ∀ w ∈ closure W, w.im ≤ 0 := by
    intro w hw
    have h := (closure_positive_part_subset continuous_im.neg.continuousOn hw).2
    simpa using h
  have hVbound : ∀ w ∈ V, ‖f w‖ ≤ max C D := by
    intro w hw
    apply norm_le_of_exp_exp_growth_in_coordinate (hf.mono hVsub) (hφ.mono hVsub)
      ha hhalf hA hB hM (center := Real.pi / 4) ?_ ?_ ?_ ?_ hw
    · intro q hq
      exact upper_angle_with_error (by linarith : 0 ≤ a)
        (hupper q (hVcl hq) (hVsign q hq))
    · intro T
      obtain ⟨R, hR⟩ := hproper T
      exact ⟨R, fun q hq hqR => hR q (hVcl hq) hqR⟩
    · exact fun q hq => hgrowth q (hVcl hq)
    · exact norm_le_on_frontier_positive_part hU continuous_im.continuousOn hfront hreal
  have hWbound : ∀ w ∈ W, ‖f w‖ ≤ max C D := by
    intro w hw
    apply norm_le_of_exp_exp_growth_in_coordinate (hf.mono hWsub) (hφ.mono hWsub)
      ha hhalf hA hB hM (center := -(Real.pi / 4)) ?_ ?_ ?_ ?_ hw
    · intro q hq
      simpa only [sub_neg_eq_add] using lower_angle_with_error (by linarith : 0 ≤ a)
        (hlower q (hWcl hq) (hWsign q hq))
    · intro T
      obtain ⟨R, hR⟩ := hproper T
      exact ⟨R, fun q hq hqR => hR q (hWcl hq) hqR⟩
    · exact fun q hq => hgrowth q (hWcl hq)
    · apply norm_le_on_frontier_positive_part hU continuous_im.neg.continuousOn hfront
      intro q hq hq0
      exact hreal q hq (by simpa using hq0)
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
  have hangle : ∀ w ∈ closure U,
      |b * ((φ w).im - 0)| ≤ b * (Real.pi / 2 + δ) := by
    intro w hw
    have hfullangle : |(φ w).im| ≤ Real.pi / 2 + δ := by
      rcases le_total 0 w.im with hw0 | hw0
      · obtain ⟨hlo, hhi⟩ := hupper w hw hw0
        exact abs_le.mpr ⟨by linarith [Real.pi_pos], hhi⟩
      · obtain ⟨hlo, hhi⟩ := hlower w hw hw0
        exact abs_le.mpr ⟨hlo, by linarith [Real.pi_pos]⟩
    rw [sub_zero, abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left hfullangle hb.le
  exact norm_le_of_bounded_in_coordinate hf hφ hb hfull hC hM hangle hproper
    hboundCl hfront hz

end Hilbert16.Separation

#print axioms Hilbert16.Separation.closure_positive_part_subset
#print axioms Hilbert16.Separation.frontier_positive_part_subset
#print axioms Hilbert16.Separation.norm_le_of_real_locus_bound
