import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.RegularSubdivision.Box.PreparedSmallSlopeBoxes
/-! # A finite prepared family of actual lower-order inner children -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn PreparedFamily parameterBase
  AnalyticCellPartition SimultaneousPreparation)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

theorem preparationCell_subset_reg (C : RegularCriticalBranch P B n θ)
    (D : AnalyticCellPartition {q ∈ C.center.base | q (Fin.last a) ≠ 0}) (c : Fin D.count) :
    D.cell c ⊆ C.center.base := fun q hq => ((D.cover q).mpr ⟨c, hq⟩).1

end RegularCriticalBranch

end Hilbert16.ScalarSubdivision
