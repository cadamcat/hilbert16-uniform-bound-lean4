import Hilbert16.ScalarSubdivision.CriticalBranchOuterFields
/-! # Quantitative nonvanishing of actual normalized monomial fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

theorem normalized_monomial_factor_lower_bound {e : ℂ} {ε : ℝ} (he : ‖e‖ ≤ ε) :
    1 - ε ≤ ‖1 + e‖ := by
  have h := norm_sub_le (1 + e) e
  simp only [add_sub_cancel_right, norm_one] at h
  linarith

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

end RegularCriticalBranch

end Hilbert16.ScalarSubdivision
