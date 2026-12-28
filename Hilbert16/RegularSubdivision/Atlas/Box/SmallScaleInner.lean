import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Atlas.Box.CriticalCells
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.BoxStateRestriction
import Hilbert16.RegularSubdivision.Box.FixedCriticalInnerFamilies
import Hilbert16.RegularSubdivision.Box.InnerBoxRank
import Hilbert16.RegularSubdivision.Box.PreparedInnerSlopeBoxes
import Hilbert16.RegularSubdivision.Box.PreparedSmallSlopeFamily
import Hilbert16.RegularSubdivision.Box.SelectedInnerRankFamilies
import Hilbert16.RegularSubdivision.Box.SmallScaleInnerRank
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedInnerCore
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.SmallScaleInnerOuter
/-! # Literal chart atlases on the strict inner pieces of a small positive chart

Every lower-rank child of the inner core keeps the prepared state chart of the
core. That chart divides the centered state by the prepared pure scale in the
prepared clock, so it has a literal chart atlas.
Source: 09-subdivision.tex:479–555,746–764.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (parameterBase)

section R

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Decreasing-rank_reg physical subdivisions remain valid on any open
physical subpiece. Every child retains its own original chart and bound.
Source: 09-subdivision.tex:543–555,566–573. -/
theorem ScalarPieceSubdivision.exists_restrict_rank_reg_atlas {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P) {r : ℕ}
    (hD : ∀ k, (D.piece k).HasLiteralChartAtlas ∧
      ∃ s : ScalarBoxState_reg A, s.piece = D.piece k ∧ s.rank_reg < r)
    (Q : ScalarIdentityPiece A) (hsub : Q.region ⊆ P.region) :
    ∃ E : ScalarPieceSubdivision Q,
      ∀ k, (E.piece k).HasLiteralChartAtlas ∧
        ∃ s : ScalarBoxState_reg A, s.piece = E.piece k ∧ s.rank_reg < r := by
  obtain ⟨E, hE⟩ := D.exists_restrict Q hsub
  refine ⟨E, fun k => ?_⟩
  obtain ⟨l, hl⟩ := hE k
  obtain ⟨hat, s, hs, hr⟩ := hD l
  have hatE : (E.piece k).HasLiteralChartAtlas := by
    rw [hl]
    exact ScalarIdentityPiece.HasLiteralChartAtlas.mono (P := D.piece l)
      (Q := intersectScalarPiece (D.piece l) Q) (fun _ hx => hx.2) (fun _ _ => rfl) hat
  let t := ScalarBoxState_reg.restrictTo s (intersectScalarPiece s.piece Q)
    (fun _ hx => hx.2) rfl rfl
  refine ⟨hatE, t, ?_, ?_⟩
  · change intersectScalarPiece s.piece Q = E.piece k
    rw [hl, hs]
  · exact (ScalarBoxState_reg.restrictTo_rank_reg s _ _ _ _).trans_lt hr


end R

section F

variable {d a m n : ℕ} {A : PolynomialFieldFamily d a} {s : ScalarBoxState_reg A}
    {θ : ℝ} {C : RegularCriticalBranch s.piece s.box n θ}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- A fixed full preparation gives strictly decreasing inner children for
every selected higher index. Its finite exponent list is used before the
cutoff is chosen, and an inherited bound excludes repeated retention.
Source: 09-subdivision.tex:479–555,566–573. -/
theorem FullCriticalPreparation.inner_rank_family_reg_atlas (F : FullCriticalPreparation C earlier)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order) {H : ℝ} (hH : 0 < H)
    (hPat : s.piece.HasLiteralChartAtlas) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : OpenClockCell F.partition,
      (∀ v ∈ F.partition.cell c.val, C.radius v = 0) ∨
        ∃ hne : ∀ p ∈ parameterBase (F.partition.cell c.val),
            (F.prepared c.val).coefficient (RegularCriticalBranch.radiusIndex n m) p ≠ 0,
          ∃ D : ScalarPieceSubdivision (preparedInnerCorePiece C.positiveCenterPiece
            (F.partition.definableCell c.val) c.property (F.prepared c.val)
            (RegularCriticalBranch.radiusIndex n m) hne δ H),
            ∀ j, (D.piece j).HasLiteralChartAtlas ∧ ∃ t : ScalarBoxState_reg A, t.piece = D.piece j ∧ t.rank_reg < s.rank_reg := by
  by_cases hbounded : s.bounded = true ∧ n + 1 = s.box.order
  · obtain ⟨M, hM, hbound⟩ := s.absolute_bound hbounded.1
    obtain ⟨δ, hδ, hδH, hfamily⟩ := F.inner_orderDrop_family_reg hn hM.le hbound hH
    refine ⟨δ, hδ, fun c => ?_⟩
    rcases hfamily c with hzero | ⟨hne, D, hD⟩
    · exact Or.inl hzero
    · refine Or.inr ⟨hne, D, fun j => ?_⟩
      obtain ⟨hcoord, hscalar, Q, hr, horder⟩ := hD j
      refine ⟨ScalarIdentityPiece.HasLiteralChartAtlas.mono (D.subset j)
        (fun x _ => congrFun hcoord x) (positiveCenter_preparedInnerCore_atlas C F c hPat (RegularCriticalBranch.radiusIndex n m) hne δ H), ?_⟩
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
      refine ⟨ScalarIdentityPiece.HasLiteralChartAtlas.mono (D.subset j)
        (fun x _ => congrFun hcoord x) (positiveCenter_preparedInnerCore_atlas C F c hPat (RegularCriticalBranch.radiusIndex n m) hne δ H), ?_⟩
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
theorem FullCriticalPreparation.inner_rank_response_reg_atlas (F : FullCriticalPreparation C earlier)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order) {H : ℝ} (hH : 0 < H)
    (hPat : s.piece.HasLiteralChartAtlas) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : OpenClockCell F.partition,
      (∀ v ∈ F.partition.cell c.val, C.radius v = 0) ∨
        ∃ hne : ∀ p ∈ parameterBase (F.partition.cell c.val),
            (F.prepared c.val).coefficient (RegularCriticalBranch.radiusIndex n m) p ≠ 0,
          ∀ Q : ScalarIdentityPiece A,
            Q.region ⊆ (preparedInnerCorePiece C.positiveCenterPiece
              (F.partition.definableCell c.val) c.property (F.prepared c.val)
              (RegularCriticalBranch.radiusIndex n m) hne δ H).region →
            ∃ D : ScalarPieceSubdivision Q,
              ∀ j, (D.piece j).HasLiteralChartAtlas ∧ ∃ t : ScalarBoxState_reg A, t.piece = D.piece j ∧ t.rank_reg < s.rank_reg := by
  obtain ⟨δ, hδ, hfamily⟩ := F.inner_rank_family_reg_atlas hn hselected hH hPat
  refine ⟨δ, hδ, fun c => ?_⟩
  rcases hfamily c with hzero | ⟨hne, D, hD⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨hne, fun Q hsub => D.exists_restrict_rank_reg_atlas hD Q hsub⟩


/-- The strict inner piece at the rank_reg response's own scale cutoff is a
decreasing-rank_reg subdivision. The state cutoff stays free: shrinking it
keeps the piece inside the same inner core.
Source: 09-subdivision.tex:479–555,566–573. -/
theorem smallScaleStrictInner_rank_response_reg_atlas
    (F : FullCriticalPreparation C earlier)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order) {H : ℝ} (hH : 0 < H)
    (hPat : s.piece.HasLiteralChartAtlas) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : OpenClockCell F.partition,
      (∀ v ∈ F.partition.cell c.val, C.radius v = 0) ∨
        ∃ hne : ∀ p ∈ parameterBase (F.partition.cell c.val),
            (F.prepared c.val).coefficient
              (RegularCriticalBranch.radiusIndex n m) p ≠ 0,
          ∀ η : ℝ,
            ∃ D : ScalarPieceSubdivision (smallScaleStrictInnerPiece
              C.positiveCenterPiece (F.partition.definableCell c.val) c.property
              (F.prepared c.val) (RegularCriticalBranch.radiusIndex n m) hne H δ η),
              ∀ j, (D.piece j).HasLiteralChartAtlas ∧ ∃ t : ScalarBoxState_reg A, t.piece = D.piece j ∧ t.rank_reg < s.rank_reg := by
  obtain ⟨δ, hδ, hfamily⟩ := F.inner_rank_response_reg_atlas hn hselected hH hPat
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


end F

end Hilbert16.ScalarSubdivision
