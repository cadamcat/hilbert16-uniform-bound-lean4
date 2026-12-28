import Hilbert16.ImplicitRoots.Contraction
/-! # Local regularity of an exponentially small perturbation of a square Jacobian -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ImplicitRoots

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Comparison with an actual regular Jacobian retains its inverse bound
when the normalized perturbation has norm at most one half. -/
theorem derivative_close_of_difference (J : X ≃L[ℝ] X) (K : X →L[ℝ] X)
    {L : ℝ} (inv : ‖J.symm.toContinuousLinearMap‖ ≤ L)
    (diff : L * ‖K-J.toContinuousLinearMap‖ ≤ 1/2) :
    ‖ContinuousLinearMap.id ℝ X - J.symm.toContinuousLinearMap.comp K‖ ≤ (1/2 : ℝ) := by
  have idEq : ContinuousLinearMap.id ℝ X =
      J.symm.toContinuousLinearMap.comp J.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  rw [idEq,← ContinuousLinearMap.comp_sub]
  calc
    ‖J.symm.toContinuousLinearMap.comp (J.toContinuousLinearMap-K)‖ ≤
        ‖J.symm.toContinuousLinearMap‖ * ‖J.toContinuousLinearMap-K‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ L * ‖J.toContinuousLinearMap-K‖ :=
      mul_le_mul_of_nonneg_right inv (norm_nonneg _)
    _ = L * ‖K-J.toContinuousLinearMap‖ := by rw [norm_sub_rev]
    _ ≤ _ := diff

/-- An old regular Jacobian and a sufficiently small new independent
unknown derivative yield a new regular Jacobian, with a bound depending
only on the old fixed inverse. -/
theorem exists_equiv_of_small_perturbation (L : X ≃L[ℝ] X)
    (J K : X →L[ℝ] X) {M : ℝ}
    (inv : ‖L.symm.toContinuousLinearMap‖ ≤ M)
    (close : ‖ContinuousLinearMap.id ℝ X - L.symm.toContinuousLinearMap.comp J‖ ≤ (1/2 : ℝ))
    (perturb : M * ‖K-J‖ ≤ 1/4) :
    ∃ E : X ≃L[ℝ] X, E.toContinuousLinearMap = K ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ 4*M := by
  obtain ⟨E,hE,hbound⟩ := near_identity_equiv L J close
  have invE : ‖E.symm.toContinuousLinearMap‖ ≤ 2*M :=
    hbound.trans (mul_le_mul_of_nonneg_left inv (by norm_num))
  have small : 2*M * ‖K-E.toContinuousLinearMap‖ ≤ 1/2 := by
    rw [hE]
    linarith
  obtain ⟨I,hI,boundI⟩ := near_identity_equiv E K (derivative_close_of_difference E K invE small)
  exact ⟨I,hI,boundI.trans (by linarith)⟩

#print axioms derivative_close_of_difference
#print axioms exists_equiv_of_small_perturbation

end Hilbert16.ImplicitRoots
