import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
/-! # Uniform bounds for the derivatives of the bin weight -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- The complex-valued bin weight is smooth and supported in `Icc (-1) 1`:
outside this interval use `binBump_eq_zero_of_le_neg_one` or
`binBump_eq_zero_of_one_le`, then take the closure of the support.
Apply `HasCompactSupport.exists_bound_iteratedFDeriv` to
`fun u : ℝ => (binBump u : ℂ)` and enlarge its constant to `max 1 B`.
Source: `06-additive.tex:1436–1450`; `07-regular.tex:459–477`. -/
theorem binBump_exists_bound_iteratedFDeriv (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ r : ℕ, r ≤ N → ∀ u : ℝ,
      ‖iteratedFDeriv ℝ r (fun v : ℝ => (binBump v : ℂ)) u‖ ≤ B := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (binBump v : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_binBump (⊤ : ℕ∞))
  have hsupp : HasCompactSupport (fun v : ℝ => (binBump v : ℂ)) := by
    refine HasCompactSupport.intro' (K := Icc (-1 : ℝ) 1) isCompact_Icc isClosed_Icc ?_
    intro u hu
    have hu' : ¬ (-1 ≤ u ∧ u ≤ 1) := by simpa [mem_Icc] using hu
    rcases not_and_or.mp hu' with hu | hu
    · exact Complex.ofReal_eq_zero.mpr (binBump_eq_zero_of_le_neg_one (le_of_not_ge hu))
    · exact Complex.ofReal_eq_zero.mpr (binBump_eq_zero_of_one_le (le_of_not_ge hu))
  obtain ⟨C, _, hC⟩ := hsupp.exists_bound_iteratedFDeriv hsmooth N
  refine ⟨max 1 C, le_max_left _ _, fun r hr u => (hC r hr u).trans (le_max_right _ _)⟩

end Hilbert16.AdditiveA
