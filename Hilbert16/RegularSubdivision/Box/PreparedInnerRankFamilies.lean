import Hilbert16.Blueprint.Interfaces.SimultaneousPreparation
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.InnerBoxRank
import Hilbert16.RegularSubdivision.Box.PreparedInnerDropFamilies
import Hilbert16.RegularSubdivision.Box.PreparedInnerFamilies
import Hilbert16.RegularSubdivision.Box.PreparedInnerSlopeBoxes
import Hilbert16.RegularSubdivision.Box.PreparedSmallSlopeFamily
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.PreparedInnerCore
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Actual prepared inner families with strictly decreasing box rank_reg -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn PreparedFamily parameterBase
  AnalyticCellPartition SimultaneousPreparation)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}

namespace RegularCriticalBranch

def PreparedInnerRankFamily_reg (s : ScalarBoxState_reg A) {n : ℕ} {θ : ℝ}
    (C : RegularCriticalBranch s.piece s.box n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) (H : ℝ) : Prop :=
  ∃ D : AnalyticCellPartition {q ∈ C.center.base | q (Fin.last a) ≠ 0},
    ∃ Q : ∀ c, PreparedFamily (D.cell c) (C.preparationData earlier),
      ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧
        (∀ c q, q ∈ D.cell c →
          K⁻¹ * PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q ≤ C.radius q ∧
            C.radius q ≤ K * PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q) ∧
        ∀ c (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ D.cell c}),
          (∀ q ∈ D.cell c, C.radius q = 0) ∨
            ∃ hne : ∀ p ∈ parameterBase (D.cell c), (Q c).coefficient (radiusIndex n m) p ≠ 0,
              ∃ E : ScalarPieceSubdivision (preparedInnerCorePiece C.positiveCenterPiece
                (D.definableCell c) hopen (Q c) (radiusIndex n m) hne δ H),
                ∀ j, ∃ t : ScalarBoxState_reg A, t.piece = E.piece j ∧ t.rank_reg < s.rank_reg

/-- An unbounded parent may retain order once by acquiring the actual
absolute bound. A bounded parent has only lower-order inner children.
Both give a strict decrease of the same integer rank_reg.
Source: 09-subdivision.tex:527–555. -/
theorem exists_preparedInnerRankFamily_of_preparation_reg (hPrep : SimultaneousPreparation)
    (s : ScalarBoxState_reg A) {n : ℕ} {θ : ℝ}
    (C : RegularCriticalBranch s.piece s.box n θ) (hn : 0 < n)
    (horder : s.box.order = n + 1)
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ j, GloballySubanalyticOn C.center.base (earlier j))
    {H : ℝ} (hH : 0 < H) : PreparedInnerRankFamily_reg s C earlier H := by
  cases hb : s.bounded with
  | false =>
    obtain ⟨D, Q, K, δ, α, β, hK, hδ, hδH, _, _, hcompare, hchildren⟩ :=
      C.exists_preparedInnerFamily_of_preparation_reg hPrep hn earlier hearlier hH
    refine ⟨D, Q, K, δ, hK, hδ, hcompare, ?_⟩
    intro c hopen
    rcases hchildren c hopen with hzero | ⟨hne, E, hE⟩
    · exact Or.inl hzero
    · refine Or.inr ⟨hne, E, fun j => ?_⟩
      obtain ⟨hcoord, hscalar, F, hr, hcase⟩ := hE j
      exact s.exists_inner_rank_child_of_alternative_reg C hn horder hb
        (C.preparationCell_subset_reg D c) (D.definableCell c) hopen (Q c) (radiusIndex n m) hne
        hH hδH (E.subset j) hcoord hscalar F hr hcase
  | true =>
    obtain ⟨M, hM, hbound⟩ := s.absolute_bound hb
    obtain ⟨D, Q, K, δ, hK, hδ, hδH, hcompare, hchildren⟩ :=
      C.exists_preparedInnerDropFamily_of_preparation_reg hPrep hn hM.le hbound earlier hearlier hH
    refine ⟨D, Q, K, δ, hK, hδ, hcompare, ?_⟩
    intro c hopen
    rcases hchildren c hopen with hzero | ⟨hne, E, hE⟩
    · exact Or.inl hzero
    · refine Or.inr ⟨hne, E, fun j => ?_⟩
      obtain ⟨hcoord, hscalar, F, hr, hcase⟩ := hE j
      apply s.exists_inner_rank_child_of_order_drop_reg C
        (C.preparationCell_subset_reg D c) (D.definableCell c) hopen (Q c) (radiusIndex n m) hne
        hH hδH (E.subset j) hcoord hscalar F hr
      rcases hcase with hlow | hfirst <;> omega

theorem exists_preparedInnerRankFamily_reg (s : ScalarBoxState_reg A) {n : ℕ} {θ : ℝ}
    (C : RegularCriticalBranch s.piece s.box n θ) (hn : 0 < n)
    (horder : s.box.order = n + 1)
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ j, GloballySubanalyticOn C.center.base (earlier j))
    {H : ℝ} (hH : 0 < H) : PreparedInnerRankFamily_reg s C earlier H :=
  exists_preparedInnerRankFamily_of_preparation_reg Packages.simultaneous_preparation s C hn horder
    earlier hearlier hH

end RegularCriticalBranch

#print axioms RegularCriticalBranch.exists_preparedInnerRankFamily_of_preparation_reg
#print axioms RegularCriticalBranch.exists_preparedInnerRankFamily_reg

end Hilbert16.ScalarSubdivision
