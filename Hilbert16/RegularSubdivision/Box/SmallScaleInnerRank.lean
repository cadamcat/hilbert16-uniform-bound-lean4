import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.FixedCriticalInnerRankFamilies
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedInnerCore
import Hilbert16.ScalarSubdivision.SmallScaleInnerOuter
/-! # Rank drop on the strict inner piece of a small positive chart -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (parameterBase)

variable {d a m n : ℕ} {A : PolynomialFieldFamily d a} {s : ScalarBoxState_reg A}
    {θ : ℝ} {C : RegularCriticalBranch s.piece s.box n θ}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The strict inner piece at the rank_reg response's own scale cutoff is a
decreasing-rank_reg subdivision. The state cutoff stays free: shrinking it
keeps the piece inside the same inner core.
Source: 09-subdivision.tex:479–555,566–573. -/
theorem smallScaleStrictInner_rank_response_reg
    (F : FullCriticalPreparation C earlier)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order) {H : ℝ} (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : OpenClockCell F.partition,
      (∀ v ∈ F.partition.cell c.val, C.radius v = 0) ∨
        ∃ hne : ∀ p ∈ parameterBase (F.partition.cell c.val),
            (F.prepared c.val).coefficient
              (RegularCriticalBranch.radiusIndex n m) p ≠ 0,
          ∀ η : ℝ,
            ∃ D : ScalarPieceSubdivision (smallScaleStrictInnerPiece
              C.positiveCenterPiece (F.partition.definableCell c.val) c.property
              (F.prepared c.val) (RegularCriticalBranch.radiusIndex n m) hne H δ η),
              ∀ j, ∃ t : ScalarBoxState_reg A, t.piece = D.piece j ∧ t.rank_reg < s.rank_reg := by
  obtain ⟨δ, hδ, hfamily⟩ := F.inner_rank_response_reg hn hselected hH
  refine ⟨δ, hδ, fun c => ?_⟩
  rcases hfamily c with hzero | ⟨hne, hQ⟩
  · exact Or.inl hzero
  · refine Or.inr ⟨hne, fun η => ?_⟩
    exact hQ (smallScaleStrictInnerPiece C.positiveCenterPiece
        (F.partition.definableCell c.val) c.property (F.prepared c.val)
        (RegularCriticalBranch.radiusIndex n m) hne H δ η)
      (smallScaleStrictInnerPiece_subset_core C.positiveCenterPiece
        (F.partition.definableCell c.val) c.property (F.prepared c.val)
        (RegularCriticalBranch.radiusIndex n m) hne H δ η)

#print axioms smallScaleStrictInner_rank_response_reg

end Hilbert16.ScalarSubdivision
