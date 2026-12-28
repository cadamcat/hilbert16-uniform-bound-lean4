import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.BoxStateRestriction
import Hilbert16.RegularSubdivision.Box.FixedCriticalInnerFamilies
import Hilbert16.RegularSubdivision.Box.InnerBoxRank
import Hilbert16.RegularSubdivision.Box.PreparedInnerSlopeBoxes
import Hilbert16.RegularSubdivision.Box.PreparedSmallSlopeFamily
import Hilbert16.RegularSubdivision.Box.SelectedInnerRankFamilies
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedInnerCore
/-! # Strictly decreasing inner ranks in a fixed full preparation -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (parameterBase)

variable {d a m n : ℕ} {A : PolynomialFieldFamily d a} {s : ScalarBoxState_reg A}
    {θ : ℝ} {C : RegularCriticalBranch s.piece s.box n θ}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- A fixed full preparation gives strictly decreasing inner children for
every selected higher index. Its finite exponent list is used before the
cutoff is chosen, and an inherited bound excludes repeated retention.
Source: 09-subdivision.tex:479–555,566–573. -/
theorem FullCriticalPreparation.inner_rank_family_reg (F : FullCriticalPreparation C earlier)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order) {H : ℝ} (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : OpenClockCell F.partition,
      (∀ v ∈ F.partition.cell c.val, C.radius v = 0) ∨
        ∃ hne : ∀ p ∈ parameterBase (F.partition.cell c.val),
            (F.prepared c.val).coefficient (RegularCriticalBranch.radiusIndex n m) p ≠ 0,
          ∃ D : ScalarPieceSubdivision (preparedInnerCorePiece C.positiveCenterPiece
            (F.partition.definableCell c.val) c.property (F.prepared c.val)
            (RegularCriticalBranch.radiusIndex n m) hne δ H),
            ∀ j, ∃ t : ScalarBoxState_reg A, t.piece = D.piece j ∧ t.rank_reg < s.rank_reg := by
  by_cases hbounded : s.bounded = true ∧ n + 1 = s.box.order
  · obtain ⟨M, hM, hbound⟩ := s.absolute_bound hbounded.1
    obtain ⟨δ, hδ, hδH, hfamily⟩ := F.inner_orderDrop_family_reg hn hM.le hbound hH
    refine ⟨δ, hδ, fun c => ?_⟩
    rcases hfamily c with hzero | ⟨hne, D, hD⟩
    · exact Or.inl hzero
    · refine Or.inr ⟨hne, D, fun j => ?_⟩
      obtain ⟨hcoord, hscalar, Q, hr, horder⟩ := hD j
      apply s.exists_inner_rank_child_of_order_drop_reg C
        (C.preparationCell_subset_reg F.partition c.val) (F.partition.definableCell c.val)
        c.property (F.prepared c.val) (RegularCriticalBranch.radiusIndex n m) hne
        hH hδH (D.subset j) hcoord hscalar Q hr
      rcases horder with hlow | hfirst <;> omega
  · obtain ⟨δ, hδ, hδH, hfamily⟩ := F.inner_box_family_reg hn hH
    refine ⟨δ, hδ, fun c => ?_⟩
    rcases hfamily c with hzero | ⟨hne, D, hD⟩
    · exact Or.inl hzero
    · refine Or.inr ⟨hne, D, fun j => ?_⟩
      obtain ⟨hcoord, hscalar, Q, hr, hcase⟩ := hD j
      rcases lt_or_eq_of_le hselected with hlt | heq
      · exact s.exists_inner_rank_child_of_order_drop_reg C
          (C.preparationCell_subset_reg F.partition c.val) (F.partition.definableCell c.val)
          c.property (F.prepared c.val) (RegularCriticalBranch.radiusIndex n m) hne
          hH hδH (D.subset j) hcoord hscalar Q hr
          ((innerBoxAlternative_order_le_reg hcase).trans_lt hlt)
      · have hb : s.bounded = false := by
          cases hb : s.bounded with
          | false => rfl
          | true => exact (hbounded ⟨hb, heq⟩).elim
        exact s.exists_inner_rank_child_of_alternative_reg C hn heq.symm hb
          (C.preparationCell_subset_reg F.partition c.val) (F.partition.definableCell c.val)
          c.property (F.prepared c.val) (RegularCriticalBranch.radiusIndex n m) hne
          hH hδH (D.subset j) hcoord hscalar Q hr hcase

/-- The fixed-preparation rank_reg response applies to every later open
physical restriction, retaining each actual child chart and absolute bound.
Source: 09-subdivision.tex:543–555,566–573. -/
theorem FullCriticalPreparation.inner_rank_response_reg (F : FullCriticalPreparation C earlier)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order) {H : ℝ} (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : OpenClockCell F.partition,
      (∀ v ∈ F.partition.cell c.val, C.radius v = 0) ∨
        ∃ hne : ∀ p ∈ parameterBase (F.partition.cell c.val),
            (F.prepared c.val).coefficient (RegularCriticalBranch.radiusIndex n m) p ≠ 0,
          ∀ Q : ScalarIdentityPiece A,
            Q.region ⊆ (preparedInnerCorePiece C.positiveCenterPiece
              (F.partition.definableCell c.val) c.property (F.prepared c.val)
              (RegularCriticalBranch.radiusIndex n m) hne δ H).region →
            ∃ D : ScalarPieceSubdivision Q,
              ∀ j, ∃ t : ScalarBoxState_reg A, t.piece = D.piece j ∧ t.rank_reg < s.rank_reg := by
  obtain ⟨δ, hδ, hfamily⟩ := F.inner_rank_family_reg hn hselected hH
  refine ⟨δ, hδ, fun c => ?_⟩
  rcases hfamily c with hzero | ⟨hne, D, hD⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨hne, fun Q hsub => D.exists_restrict_rank_reg hD Q hsub⟩

#print axioms FullCriticalPreparation.inner_rank_family_reg
#print axioms FullCriticalPreparation.inner_rank_response_reg

end Hilbert16.ScalarSubdivision
