import Mathlib.Topology.Order.Compact
import Hilbert16.Separation.GrowthMaximum
import Hilbert16.Separation.Maximum
/-!
A coercive continuous real part is bounded below on a closed domain.
A constant shift therefore makes a holomorphic barrier nonnegative,
without changing its domain or its behavior at infinity. Compactness
also extends exponential tail bounds over the initial bounded portion.
Source: §3, lines 855–886.
-/

open Set Filter
open scoped Topology

namespace Hilbert16.Separation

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

/-- A bounded holomorphic function needs only a coercive holomorphic
barrier; a constant shift supplies nonnegativity on the bounded portion. -/
theorem norm_le_of_bounded_of_coercive_holomorphic_barrier
    {U : Set ℂ} {f p : ℂ → ℂ} {C M : ℝ}
    (hf : DiffContOnCl ℂ f U) (hp : DiffContOnCl ℂ p U)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ closure U, ‖f z‖ ≤ M)
    (hfront : ∀ z ∈ frontier U, ‖f z‖ ≤ C)
    (hproper : ∀ T : ℝ, ∃ R : ℝ, ∀ z ∈ closure U, R ≤ ‖z‖ → T ≤ (p z).re)
    {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ C := by
  obtain ⟨D, _, hpShift, hpos, hproperShift⟩ :=
    exists_nonnegative_coercive_holomorphic_shift hp hproper
  exact norm_le_of_bounded_of_holomorphic_barrier hf hpShift hC hM hbound hfront
    hpos hproperShift hz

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

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_nonnegative_shift_of_coercive_re
#print axioms Hilbert16.Separation.exists_nonnegative_coercive_holomorphic_shift
#print axioms Hilbert16.Separation.norm_le_of_bounded_of_coercive_holomorphic_barrier
#print axioms Hilbert16.Separation.exists_global_exponential_bound_of_tail
