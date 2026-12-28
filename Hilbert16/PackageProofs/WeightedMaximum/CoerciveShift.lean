import Mathlib.Topology.Order.Compact
import Hilbert16.PackageProofs.WeightedMaximum.GrowthMaximum
/-!
# Nonnegative shifts and compact extension of tail bounds

Source: 03-separation.tex:855–886.
-/

open Set Filter
open scoped Topology

namespace Hilbert16.PackageProofs.WeightedMaximum

/-- A continuous coercive real part admits a nonnegative shift on its
entire closed set. No earlier boundary or left column is removed. -/
theorem exists_nonnegative_shift_of_coercive_re {S : Set ℂ} {p : ℂ → ℂ}
    (hS : IsClosed S) (hp : ContinuousOn p S)
    (hproper : ∀ T : ℝ, ∃ R : ℝ, ∀ z ∈ S, R ≤ ‖z‖ → T ≤ (p z).re) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ S, 0 ≤ (p z + (D : ℂ)).re := by
  obtain ⟨R, hR⟩ := hproper 0
  let K := S ∩ Metric.closedBall (0 : ℂ) R
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) R).inter_left hS
  obtain ⟨lower, hlower⟩ := hK.bddBelow_image
    ((Complex.continuous_re.comp_continuousOn hp).mono inter_subset_left)
  refine ⟨max 0 (-lower), le_max_left _ _, ?_⟩
  intro z hz
  simp only [Complex.add_re, Complex.ofReal_re]
  by_cases hnorm : ‖z‖ ≤ R
  · have hzK : z ∈ K := ⟨hz, by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm⟩
    have hbound := hlower (mem_image_of_mem (fun w => (p w).re) hzK)
    linarith [le_max_right (0 : ℝ) (-lower)]
  · have hnonnegative := hR z hz (le_of_not_ge hnorm)
    linarith [le_max_left (0 : ℝ) (-lower)]

/-- Adding a nonnegative real constant makes a coercive holomorphic
barrier nonnegative and preserves its full-domain coercivity. -/
theorem exists_nonnegative_coercive_holomorphic_shift {U : Set ℂ} {p : ℂ → ℂ}
    (hp : DiffContOnCl ℂ p U)
    (hproper : ∀ T : ℝ, ∃ R : ℝ, ∀ z ∈ closure U, R ≤ ‖z‖ → T ≤ (p z).re) :
    ∃ D : ℝ, 0 ≤ D ∧ DiffContOnCl ℂ (fun z => p z + (D : ℂ)) U ∧
      (∀ z ∈ closure U, 0 ≤ (p z + (D : ℂ)).re) ∧
      ∀ T : ℝ, ∃ R : ℝ, ∀ z ∈ closure U, R ≤ ‖z‖ → T ≤ (p z + (D : ℂ)).re := by
  obtain ⟨D, hD, hpos⟩ := exists_nonnegative_shift_of_coercive_re isClosed_closure
    hp.continuousOn hproper
  refine ⟨D, hD, hp.add_const (D : ℂ), hpos, ?_⟩
  intro T
  obtain ⟨R, hR⟩ := hproper (T - D)
  refine ⟨R, ?_⟩
  intro z hz hnorm
  have h := hR z hz hnorm
  simpa only [Complex.add_re, Complex.ofReal_re] using (show T ≤ (p z).re + D by linarith)

/-- A continuous exponential tail estimate extends to the entire
closed set after changing only its multiplicative constant. -/
theorem exists_global_exponential_bound_of_tail {S : Set ℂ} {f : ℂ → ℂ} {q : ℂ → ℝ}
    (hS : IsClosed S) (hf : ContinuousOn f S) (hq : ContinuousOn q S)
    {M R : ℝ} (hM : 0 ≤ M)
    (htail : ∀ z ∈ S, R ≤ ‖z‖ → ‖f z‖ ≤ M * Real.exp (q z)) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ z ∈ S, ‖f z‖ ≤ bound * Real.exp (q z) := by
  let K := S ∩ Metric.closedBall (0 : ℂ) R
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) R).inter_left hS
  have hcontinuous : ContinuousOn (fun z => ‖f z‖ * Real.exp (-q z)) S :=
    hf.norm.mul (Real.continuous_exp.comp_continuousOn hq.neg)
  obtain ⟨N, hN⟩ := hK.bddAbove_image (hcontinuous.mono inter_subset_left)
  let bound := max M N
  have hbound : 0 ≤ bound := hM.trans (le_max_left _ _)
  refine ⟨bound, hbound, ?_⟩
  intro z hz
  by_cases hnorm : ‖z‖ ≤ R
  · have hzK : z ∈ K := ⟨hz, by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm⟩
    have hratio : ‖f z‖ * Real.exp (-q z) ≤ bound :=
      (hN (mem_image_of_mem _ hzK)).trans (le_max_right _ _)
    calc
      ‖f z‖ = (‖f z‖ * Real.exp (-q z)) * Real.exp (q z) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ bound * Real.exp (q z) := mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le
  · exact (htail z hz (le_of_not_ge hnorm)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)


end Hilbert16.PackageProofs.WeightedMaximum
