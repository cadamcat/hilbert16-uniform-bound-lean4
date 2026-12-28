import Hilbert16.Blueprint.Interfaces.SimultaneousPreparation
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.InnerBoxRank
import Hilbert16.RegularSubdivision.Box.PreparedInnerFamilies
import Hilbert16.RegularSubdivision.Box.PreparedInnerRankFamilies
import Hilbert16.RegularSubdivision.Box.PreparedInnerSlopeBoxes
import Hilbert16.RegularSubdivision.Box.PreparedSmallSlopeFamily
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.PreparedInnerCore
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
/-! # Decreasing inner box rank_reg for every selected higher jet index -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn SimultaneousPreparation)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}

theorem innerBoxAlternative_order_le_reg {R : ScalarIdentityPiece A} {F : UniformBoxForm R}
    {n : ℕ} (h : InnerBoxAlternative_reg F n) : F.order ≤ n + 1 := by
  rcases h with hn | h1 | ⟨hn, _⟩ <;> omega

theorem exists_rank_child_of_smaller_selected_index_reg (s : ScalarBoxState_reg A)
    {R : ScalarIdentityPiece A} {M q : ℕ}
    (R_child : RationalScalarData R M q)
    (F : UniformBoxForm R) (D_child : RationalDiskData R_child F.radius)
    (hdef_child : R_child.DefinableOn D_child.base)
    (hM : F.order ≤ M) {n : ℕ}
    (hselected : n + 1 < s.box.order) (hcase : InnerBoxAlternative_reg F n) :
    ∃ t : ScalarBoxState_reg A, t.piece = R ∧ t.rank_reg < s.rank_reg :=
  exists_rank_child_of_order_drop_reg s R_child F D_child hdef_child hM
    ((innerBoxAlternative_order_le_reg hcase).trans_lt hselected)

namespace RegularCriticalBranch

/-- A smaller selected index already gives lower-order children. At the
largest selected index the inherited absolute bound excludes a second
retention. The actual prepared inner family decreases rank_reg in both cases.
Source: 09-subdivision.tex:527–555. -/
theorem exists_selectedInnerRankFamily_of_preparation_reg (hPrep : SimultaneousPreparation)
    (s : ScalarBoxState_reg A) {n : ℕ} {θ : ℝ}
    (C : RegularCriticalBranch s.piece s.box n θ) (hn : 0 < n)
    (hselected : n + 1 ≤ s.box.order)
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ j, GloballySubanalyticOn C.center.base (earlier j))
    {H : ℝ} (hH : 0 < H) : PreparedInnerRankFamily_reg s C earlier H := by
  rcases lt_or_eq_of_le hselected with hlt | heq
  · obtain ⟨D, Q, K, δ, α, β, hK, hδ, hδH, _, _, hcompare, hchildren⟩ :=
      C.exists_preparedInnerFamily_of_preparation_reg hPrep hn earlier hearlier hH
    refine ⟨D, Q, K, δ, hK, hδ, hcompare, ?_⟩
    intro c hopen
    rcases hchildren c hopen with hzero | ⟨hne, E, hE⟩
    · exact Or.inl hzero
    · refine Or.inr ⟨hne, E, fun j => ?_⟩
      obtain ⟨hcoord, hscalar, F, hr, hcase⟩ := hE j
      exact s.exists_inner_rank_child_of_order_drop_reg C
        (C.preparationCell_subset_reg D c) (D.definableCell c) hopen (Q c) (radiusIndex n m) hne
        hH hδH (E.subset j) hcoord hscalar F hr
        ((innerBoxAlternative_order_le_reg hcase).trans_lt hlt)
  · exact exists_preparedInnerRankFamily_of_preparation_reg hPrep s C hn heq.symm earlier hearlier hH

theorem exists_selectedInnerRankFamily_reg (s : ScalarBoxState_reg A) {n : ℕ} {θ : ℝ}
    (C : RegularCriticalBranch s.piece s.box n θ) (hn : 0 < n)
    (hselected : n + 1 ≤ s.box.order)
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ j, GloballySubanalyticOn C.center.base (earlier j))
    {H : ℝ} (hH : 0 < H) : PreparedInnerRankFamily_reg s C earlier H :=
  exists_selectedInnerRankFamily_of_preparation_reg Packages.simultaneous_preparation s C hn hselected
    earlier hearlier hH

end RegularCriticalBranch

#print axioms innerBoxAlternative_order_le_reg
#print axioms exists_rank_child_of_smaller_selected_index_reg
#print axioms RegularCriticalBranch.exists_selectedInnerRankFamily_of_preparation_reg
#print axioms RegularCriticalBranch.exists_selectedInnerRankFamily_reg

end Hilbert16.ScalarSubdivision
