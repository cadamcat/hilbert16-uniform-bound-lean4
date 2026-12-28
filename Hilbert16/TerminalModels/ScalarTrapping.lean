import Mathlib.Analysis.ODE.ExistUnique
/-! # Scalar state trapping by strict inward boundary derivatives -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set

/-- A real solution stays between two boundaries with strictly inward
derivatives. Only the boundary field values enter the estimate. -/
theorem scalar_solution_trapped (f : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (a b lo hi : ℝ)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (f t (v t)) t)
    (hstart : v a ∈ Icc lo hi)
    (hlower : ∀ t ∈ Ico a b, 0 < f t lo)
    (hupper : ∀ t ∈ Ico a b, f t hi < 0) :
    ∀ t ∈ Icc a b, v t ∈ Icc lo hi := by
  have hcont : ContinuousOn v (Icc a b) :=
    fun t ht => (hv t ht).continuousAt.continuousWithinAt
  have hhi : ∀ t ∈ Icc a b, v t ≤ hi := by
    apply image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => hi) (B' := fun _ => 0) hcont
      (fun t ht => (hv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hstart.2
      (fun t => hasDerivAt_const t hi)
    intro t ht heq
    rw [heq]
    exact hupper t ht
  have hlo : ∀ t ∈ Icc a b, -v t ≤ -lo := by
    apply image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => -lo) (B' := fun _ => 0) hcont.neg
      (fun t ht => (hv t (Ico_subset_Icc_self ht)).neg.hasDerivWithinAt)
      (neg_le_neg hstart.1) (fun t => hasDerivAt_const t (-lo))
    intro t ht heq
    have heq' : v t = lo := neg_inj.mp heq
    rw [heq']
    exact neg_neg_of_pos (hlower t ht)
  intro t ht
  exact ⟨neg_le_neg_iff.mp (hlo t ht), hhi t ht⟩

#print axioms scalar_solution_trapped

end Hilbert16.TerminalModels
