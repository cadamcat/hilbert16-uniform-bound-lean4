import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.ChartRoomContinuation.InitialExceptionalJetControls
import Hilbert16.ChartRoomContinuation.InitialExceptionalUncappedGapSupply
import Hilbert16.ChartRoomContinuation.InitialFamilyRealColumn
import Hilbert16.ChartRoomContinuation.InitialLogGapWithBoundedTuning
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
/-! # Individual exceptional estimates on the real forward columns -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.PackageProofs.RetainedContours

/-- On one selected path the finitely many tunings supply its auxiliary
exceptional modulus. The required real floor depends on the family jet
bounds, independently of those tunings.
Source: `02-flags.tex:305–336,793–829`. -/
theorem initialPath_individual_exceptional_from_columns_exists
    {m k : ℕ} (F : FlagSignature m k) {B M : ℝ} (BOne : 1 ≤ B) (MNonnegative : 0 ≤ M) (p : ℕ) :
    ∃ minimum : ℝ, ∀ (P : FreePath F) (cut floor : ℝ) (N : ℕ) (order : 1 ≤ N)
      (fraction : Fin m → ℝ) (error : VanishingModulus)
      (large : minimum ≤ floor) (past : P.start ≤ cut)
      (rules : FollowsFreeRules P) (dependent : ∀ j, j ∉ Set.range F.freeNode → P.uncappedAnchor j = none)
      (data : ∀ u, cut < u → InitialChartRealColumn P u B floor p N fraction error)
      (background : ∀ j u, cut < u → |P.referenceBackground u j| ≤ M),
      ∃ (ω : ℕ → VanishingModulus), ∀ (j : Fin m) (hj : 0 < j.val) (r : ℕ) u, cut < u →
        Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ u) ≤
          B * P.enteringExceptional j + (ω r).value u * P.scale j u / (1 + P.referenceLog j u) ^ r := by
  let B' := max 2 B
  have B'Nonnegative : 0 ≤ B' := zero_le_one.trans (BOne.trans (le_max_right _ _))
  obtain ⟨needed, uncapped⟩ :=
    initialPath_uncapped_log_gap_exists F M B' MNonnegative B'Nonnegative p
  refine ⟨max 2 needed, ?_⟩
  intro P cut floor N order fraction error large past rules dependent data background
  obtain ⟨A, q, backstep, tuning, actual⟩ := rules
  let K := ∑ l : Fin k, |tuning l|
  let rows := ∑ l : Fin m, coeffMass (F.coefficient l)
  let L := 1 + Real.log (1 + max 1 (max (rows + M) K))
  have KLe (l : Fin k) : tuning l ≤ K := (le_abs_self _).trans
    (Finset.single_le_sum (fun a _ => abs_nonneg (tuning a)) (Finset.mem_univ _))
  have LMin : 1 + Real.log 2 ≤ L := by
    have base : (2 : ℝ) ≤ 1 + max 1 (max (rows + M) K) := by
      calc
        (2 : ℝ) = 1 + 1 := by norm_num
        _ ≤ _ := add_le_add le_rfl (le_max_left _ _)
    exact add_le_add le_rfl (Real.log_le_log (by norm_num) base)
  have LPositive : 0 ≤ L := by
    linarith only [LMin, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have rowBound (i : Fin m) : max (coeffMass (F.coefficient i) + M) K ≤ max 1 (max (rows + M) K) := by
    have row : coeffMass (F.coefficient i) ≤ rows :=
      Finset.single_le_sum (fun l _ => coeffMass_nonneg (F.coefficient l)) (Finset.mem_univ i)
    exact (max_le_max (add_le_add row le_rfl) le_rfl).trans (le_max_right _ _)
  have rowCap (i : Fin m) : 1 + Real.log (1 + max (coeffMass (F.coefficient i) + M) K) ≤ L := by
    have positive : 0 < 1 + max (coeffMass (F.coefficient i) + M) K := by
      have := le_max_left (coeffMass (F.coefficient i) + M) K
      linarith only [this, coeffMass_nonneg (F.coefficient i), MNonnegative]
    exact add_le_add le_rfl (Real.log_le_log positive (add_le_add le_rfl (rowBound i)))
  obtain ⟨ω, estimate⟩ := initialExceptional_moduli_of_log_gaps B'Nonnegative LPositive p
  refine ⟨ω, ?_⟩
  intro j hj r u after
  let prev : Fin m := ⟨j.val - 1, by omega⟩
  have adjacent : j.val = prev.val + 1 := by dsimp only [prev]; omega
  have prevLt : prev < j := by rw [Fin.lt_def, adjacent]; exact Nat.lt_succ_self _
  let column := data u after
  have nodeTwo (l : Fin m) : 2 ≤ P.referenceLog l u :=
    ((le_max_left _ _).trans large).trans (column.node l).1
  have gapTwo (l a : Fin m) (la : l < a) : 2 ≤ P.referenceLog l u - P.referenceLog a u :=
    ((le_max_left _ _).trans large).trans (column.gap l a la).1
  have nodeOne (l : Fin m) : 1 ≤ P.referenceLog l u := le_trans (by norm_num) (nodeTwo l)
  have rateOne (l : Fin m) : 1 ≤ P.rate l u := by linarith only [nodeTwo l, (column.node l).2.1]
  have upper (l : Fin m) : |P.rate l u| ≤ B' * P.referenceLog l u * plog p (P.referenceLog l u) := by
    have BLe : B ≤ B' := le_max_right _ _
    simpa only [FreePath.rate, iteratedDeriv_one] using
      ((column.node l).2.2.mono BLe le_rfl (nodeOne l)) 1 (by decide) order
  have orderLog (l a : Fin m) (la : l ≤ a) : P.referenceLog a u ≤ P.referenceLog l u := by
    rcases la.eq_or_lt with same | strict
    · simp [same]
    · linarith only [gapTwo l a strict]
  have orderRate (l a : Fin m) (la : l ≤ a) : P.rate a u ≤ P.rate l u := by
    rcases la.eq_or_lt with same | strict
    · simp [same]
    · linarith only [gapTwo l a strict, (column.gap l a strict).2.1]
  have logGap : Real.log (1 + (P.referenceLog prev u - P.referenceLog j u)) ≤
      P.enteringExceptional j + L * P.referenceLog j u := by
    by_cases datum : P.uncappedAnchor prev = none
    · have h := initialPath_noDatum_logGap_of_tuning_bound P actual MNonnegative KLe adjacent
        (past.trans_lt after) (nodeOne j) orderLog (background prev u after) datum
      exact (h.trans (mul_le_mul_of_nonneg_right (rowCap prev) (zero_le_one.trans (nodeOne j)))).trans
        (le_add_of_nonneg_left (Setup.enteringExceptional_nonneg P j))
    · have minimumLe : needed ≤ floor := (le_max_right _ _).trans large
      have h := uncapped P ⟨A, q, backstep, tuning, actual⟩ u (past.trans_lt after)
        (fun l => ⟨minimumLe.trans (column.node l).1, nodeOne l⟩)
        (fun l a la => minimumLe.trans (column.gap l a la).1) (fun l => background l u after)
        (fun l => ⟨rateOne l, (column.node l).2.1, upper l⟩) orderRate column.clock dependent j hj datum
      exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right LMin (zero_le_one.trans (nodeOne j))))
  have next : (⟨prev.val + 1, adjacent ▸ j.isLt⟩ : Fin m) = j := Fin.ext adjacent.symm
  have relative := column.relative prev (adjacent ▸ j.isLt)
  rw [next] at relative
  have relative' := relative.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _ : (2 : ℝ) ≤ B') (zero_le_one.trans (rateOne j)))
  have final := estimate P u j hj (zero_le_one.trans (rateOne prev)) (zero_le_one.trans (rateOne j))
    (nodeOne j) ((by norm_num : (0 : ℝ) < 2).trans_le (gapTwo prev j prevLt))
    (column.expFloor j) relative' ((le_abs_self _).trans (upper j)) logGap r
  exact initialExceptional_widen_datum j hj BOne final

#print axioms initialPath_individual_exceptional_from_columns_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
