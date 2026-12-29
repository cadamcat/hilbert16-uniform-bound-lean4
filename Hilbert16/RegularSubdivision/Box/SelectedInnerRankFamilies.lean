import Hilbert16.RegularSubdivision.Box.PreparedSmallSlopeFamily
import Hilbert16.RegularSubdivision.Box.InnerBoxRank
import Hilbert16.RegularSubdivision.Box.PreparedInnerDrop
import Hilbert16.RegularSubdivision.Box.PreparedInnerSubdivision
/-! # Decreasing inner box rank_reg for every selected higher jet index -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn SimultaneousPreparation)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}

theorem innerBoxAlternative_order_le_reg {R : ScalarIdentityPiece A} {F : UniformBoxForm R}
    {n : ℕ} (h : InnerBoxAlternative_reg F n) : F.order ≤ n + 1 := by
  rcases h with hn | h1 | ⟨hn, _⟩ <;> omega

namespace RegularCriticalBranch

end RegularCriticalBranch

end Hilbert16.ScalarSubdivision
