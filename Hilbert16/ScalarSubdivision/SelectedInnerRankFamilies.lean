import Hilbert16.ScalarSubdivision.PreparedSmallSlopeFamily
import Hilbert16.ScalarSubdivision.InnerBoxRank
import Hilbert16.ScalarSubdivision.PreparedInnerDrop
import Hilbert16.ScalarSubdivision.PreparedInnerSubdivision
/-! # Decreasing inner box rank for every selected higher jet index -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn SimultaneousPreparation)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}

theorem innerBoxAlternative_order_le {R : ScalarIdentityPiece A} {F : UniformBoxForm R}
    {n : ℕ} (h : InnerBoxAlternative F n) : F.order ≤ n + 1 := by
  rcases h with hn | h1 | ⟨hn, _⟩ <;> omega

namespace RegularCriticalBranch

end RegularCriticalBranch

end Hilbert16.ScalarSubdivision
