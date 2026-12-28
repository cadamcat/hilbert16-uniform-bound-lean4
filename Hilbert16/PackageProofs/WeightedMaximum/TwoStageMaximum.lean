import Hilbert16.PackageProofs.WeightedMaximum.HalfDomainMaximum
import Hilbert16.Separation.Maximum
/-!
# Removing preliminary bounds on a right strip

Source: 03-separation.tex:855–886.
-/

open Set Complex

namespace Hilbert16.PackageProofs.WeightedMaximum

/-- Half-domain boundedness followed by the full-domain identity barrier
removes the preliminary real-locus bound on the same right-strip domain. -/
theorem norm_le_of_eventual_half_ranges_of_right_strip
    {U : Set ℂ} {f φ : ℂ → ℂ} {a δ A B C D : ℝ}
    (hU : IsOpen U) (hf : DiffContOnCl ℂ f U) (hφ : DiffContOnCl ℂ φ U)
    (ha : 1 < a) (hδ : 0 ≤ δ)
    (hhalf : a * (Real.pi / 4 + δ) < Real.pi / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hangle : ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ →
      (0 ≤ w.im → -δ ≤ (φ w).im ∧ (φ w).im ≤ Real.pi / 2 + δ) ∧
      (w.im ≤ 0 → -(Real.pi / 2 + δ) ≤ (φ w).im ∧ (φ w).im ≤ δ))
    (hproper : ∀ T : ℝ, ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (φ w).re)
    (hre : ∀ w ∈ closure U, 0 ≤ w.re)
    (hreproper : ∀ T : ℝ, ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ w.re)
    (hgrowth : ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ →
      ‖f w‖ ≤ A * Real.exp (B * Real.exp (φ w).re))
    (hreal : ∀ w ∈ U, w.im = 0 → ‖f w‖ ≤ D)
    (hfront : ∀ w ∈ frontier U, ‖f w‖ ≤ C)
    {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ C := by
  have hbound := norm_le_max_on_closure_of_eventual_half_ranges hU hf hφ ha hδ hhalf
    hA hB hC hangle hproper hgrowth hreal hfront
  exact Hilbert16.Separation.norm_le_of_bounded_of_holomorphic_barrier
    hf ⟨differentiableOn_id, continuousOn_id⟩ hC
    (hC.trans (le_max_left C D)) hbound hfront hre hreproper hz

/-- Restoring a uniformly bounded correction costs twice its norm.
Eventual angular and growth bounds leave the original domain and its
fixed left boundary intact; all preliminary constants disappear. -/
theorem norm_le_of_holomorphic_correction_of_right_strip
    {U : Set ℂ} {f g φ : ℂ → ℂ} {a δ A B C D E : ℝ}
    (hU : IsOpen U) (hg : DiffContOnCl ℂ g U) (hφ : DiffContOnCl ℂ φ U)
    (ha : 1 < a) (hδ : 0 ≤ δ)
    (hhalf : a * (Real.pi / 4 + δ) < Real.pi / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hangle : ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ →
      (0 ≤ w.im → -δ ≤ (φ w).im ∧ (φ w).im ≤ Real.pi / 2 + δ) ∧
      (w.im ≤ 0 → -(Real.pi / 2 + δ) ≤ (φ w).im ∧ (φ w).im ≤ δ))
    (hproper : ∀ T : ℝ, ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (φ w).re)
    (hre : ∀ w ∈ closure U, 0 ≤ w.re)
    (hreproper : ∀ T : ℝ, ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ w.re)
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
    apply norm_le_of_eventual_half_ranges_of_right_strip hU hg hφ ha hδ hhalf
      (add_nonneg hA hE) hB (add_nonneg hC hE) hangle hproper hre hreproper hggrowth (D := D + E)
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


end Hilbert16.PackageProofs.WeightedMaximum
