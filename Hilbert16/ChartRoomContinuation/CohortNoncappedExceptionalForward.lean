import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.CohortRealBackgroundBounds
import Hilbert16.ChartRoomContinuation.CohortSamplePathAtCut
import Hilbert16.ChartRoomContinuation.InitialAuxiliaryTargets
import Hilbert16.ChartRoomContinuation.InitialExceptionalBoundedGap
import Hilbert16.ChartRoomContinuation.InitialExceptionalJetControls
import Hilbert16.ChartRoomContinuation.InitialExceptionalUncappedGapSupply
import Hilbert16.ChartRoomContinuation.InitialFamilyRealColumn
import Hilbert16.ChartRoomContinuation.InitialNoncappedExceptionalForward
import Hilbert16.ChartRoomContinuation.InitialSamplePathAtCut
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
/-! # Common exceptional estimates at dependent and uncapped predecessors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
  Hilbert16.InversePackets.DatumEstimates Hilbert16.PackageProofs.RetainedContours
open scoped BigOperators

/-- The dependent and uncapped predecessors give a common exceptional
error on the real forward range at any fixed buffer power. The capped
free predecessor is treated through the original buffered room.
Source: `02-flags.tex:793–829` and `04-calculus.tex:46–57`. -/
theorem chartFamily_exceptional_of_dependent_or_uncapped
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (rooms : FixedChartRooms E A.test)
    {compactRange : Set (ComplexSpace n)} (compact : IsCompact compactRange) (chart : compactRange ⊆ E.domain)
    (order : ∀ i, 2 ≤ (A.test i).geometry.jetOrder) (chosen : ℝ) (chosenOne : 1 ≤ chosen) :
    ∃ (error : ℕ → VanishingModulus) (U : ℝ),
      ∀ (i : ι) {J : ℕ} (ordinary : OrdinaryTest n b J) (z : ℂ) (cut : ℝ)
        (P : InitialChartSamplePath E (A.test i) z ordinary cut),
        U ≤ cut → (A.test i).workingAnchor - R.backstep ≤ cut →
        ordinary.domain = interpolationStrip 1 →
        MapsTo ordinary.value (interpolationStrip 1) compactRange →
        ∀ (j : Fin m) (h : 0 < j.val) (r : ℕ) u, cut < u →
          let prev : Fin m := ⟨j.val - 1, by omega⟩
          (prev ∉ Set.range F.freeNode ∨ P.path.uncappedAnchor prev ≠ none) →
          Real.log (2 + P.path.rate prev u) ≤
            chosen * P.path.enteringExceptional j +
              (error r).value u * P.path.scale j u / (1 + P.path.referenceLog j u) ^ r := by
  obtain ⟨θ, θPositive, angles⟩ := fixed_chart_angle_floor E A rooms
  obtain ⟨M, MPositive, background⟩ := selectedChart_realBackgroundBound_of_compact_range E compact chart 2
  obtain ⟨Br, pr, fraction, realError, BrOne, _, real⟩ :=
    initialFamily_chart_real_column_exists A C.flag_saturated θPositive angles MPositive.le 2 le_rfl order
  let B := max 2 Br
  have BNonnegative : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  have BrLe : Br ≤ B := le_max_right _ _
  obtain ⟨uncappedFloor, uncapped⟩ := initialPath_uncapped_log_gap_exists F M B MPositive.le BNonnegative pr
  obtain ⟨realStart, atReal⟩ := real uncappedFloor
  let rows := ∑ d : Fin m, coeffMass (F.coefficient d)
  let L := 1 + Real.log (1 + max 1 (rows + M))
  have Csmall : 1 + Real.log 2 ≤ L := by
    have size : (2 : ℝ) ≤ 1 + max 1 (rows + M) := by
      calc
        (2 : ℝ) = 1 + 1 := by norm_num
        _ ≤ _ := add_le_add le_rfl (le_max_left _ _)
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) size
    exact add_le_add (le_refl (1 : ℝ)) h
  have LNonnegative : 0 ≤ L := by linarith only [Csmall, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have dependentCap (d : Fin m) : 1 + Real.log (1 + (coeffMass (F.coefficient d) + M)) ≤ L := by
    have h : coeffMass (F.coefficient d) ≤ rows :=
      Finset.single_le_sum (fun j _ => coeffMass_nonneg (F.coefficient j)) (Finset.mem_univ d)
    have cap : coeffMass (F.coefficient d) + M ≤ max 1 (rows + M) :=
      (add_le_add h (le_refl M)).trans (le_max_right _ _)
    have positive : 0 < 1 + (coeffMass (F.coefficient d) + M) :=
      by linarith only [coeffMass_nonneg (F.coefficient d), MPositive]
    exact add_le_add le_rfl (Real.log_le_log positive (add_le_add le_rfl cap))
  obtain ⟨ω, estimate⟩ := initialExceptional_moduli_of_log_gaps BNonnegative LNonnegative pr
  refine ⟨ω, realStart, ?_⟩
  intro i J ordinary z cut P late oldCut strip range j hj n u hu prev covered
  have prevEq : j.val = prev.val + 1 := by dsimp only [prev]; omega
  have prevLt : prev < j := by rw [Fin.lt_def, prevEq]; exact Nat.lt_succ_self _
  have pathCut : P.path.start ≤ cut := P.start.trans (sub_le_self _ (by norm_num))
  have past := pathCut.trans_lt hu
  have realLate := late.trans hu.le
  have oldLate := oldCut.trans_lt hu
  have bg (l : Fin m) (r : ℕ) (hr : r ≤ 2) :
      |iteratedDeriv r (fun v => P.path.referenceBackground v l) u| ≤ M :=
    background ordinary P.path strip range (fun v _ => P.reference v) l r u (by omega) past
  have column := atReal i P.path u realLate past oldLate P.freeLog P.anchor P.free_rules bg
  have fOne (l : Fin m) : 1 ≤ P.path.referenceLog l u :=
    (by norm_num : (1 : ℝ) ≤ 16).trans ((le_max_left _ _).trans (column.node l).1)
  have oneGap (l r : Fin m) (lr : l < r) : 1 ≤ P.path.referenceLog l u - P.path.referenceLog r u :=
    (by norm_num : (1 : ℝ) ≤ 16).trans ((le_max_left _ _).trans (column.gap l r lr).1)
  have rateOne (l : Fin m) : 1 ≤ P.path.rate l u := by
    linarith only [((le_max_left _ _).trans (column.node l).1 : (16 : ℝ) ≤ P.path.referenceLog l u),
      (column.node l).2.1]
  have upper (l : Fin m) : |P.path.rate l u| ≤ B * P.path.referenceLog l u * plog pr (P.path.referenceLog l u) := by
    simpa only [FreePath.rate, iteratedDeriv_one] using
      ((column.node l).2.2.mono BrLe le_rfl (fOne l)) 1 (by decide) (by decide)
  have orderLog (l r : Fin m) (lr : l ≤ r) : P.path.referenceLog r u ≤ P.path.referenceLog l u := by
    rcases lr.eq_or_lt with same | strict
    · simp [same]
    · linarith only [oneGap l r strict]
  have orderRate (l r : Fin m) (lr : l ≤ r) : P.path.rate r u ≤ P.path.rate l u := by
    rcases lr.eq_or_lt with same | strict
    · simp [same]
    · linarith only [oneGap l r strict, (column.gap l r strict).2.1]
  have bgValue (l : Fin m) : |P.path.referenceBackground u l| ≤ M := by
    simpa only [iteratedDeriv_zero] using bg l 0 (Nat.zero_le _)
  have logGap : Real.log (1 + (P.path.referenceLog prev u - P.path.referenceLog j u)) ≤
      P.path.enteringExceptional j + L * P.path.referenceLog j u := by
    have datumNonnegative := Setup.enteringExceptional_nonneg P.path j
    by_cases datum : P.path.uncappedAnchor prev = none
    · refine le_trans ?_ (le_add_of_nonneg_left datumNonnegative)
      have dep := initialDependent_logGap_le P.path prevEq (covered.resolve_right (fun nonempty => nonempty datum))
        MPositive.le past (fOne j) (sub_nonneg.mpr (orderLog prev j prevLt.le)) (orderLog j) (bgValue prev)
      exact dep.trans (mul_le_mul_of_nonneg_right (dependentCap prev) (zero_le_one.trans (fOne j)))
    · have h := uncapped P.path P.free_rules u past
        (fun l => ⟨(le_max_right _ _).trans (column.node l).1, fOne l⟩)
        (fun l r lr => (le_max_right _ _).trans (column.gap l r lr).1) bgValue
        (fun l => ⟨rateOne l, (column.node l).2.1, upper l⟩)
        orderRate column.clock P.dependent j hj datum
      exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right Csmall (zero_le_one.trans (fOne j))))
  have adjacent : prev.val + 1 < m := prevEq ▸ j.isLt
  have next : (⟨prev.val + 1, adjacent⟩ : Fin m) = j := Fin.ext prevEq.symm
  have ratio := column.relative prev adjacent
  rw [next] at ratio
  have sharpened := ratio.trans
    (mul_le_mul_of_nonneg_right (show 2 ≤ B from le_max_left _ _) (zero_le_one.trans (rateOne j)))
  have final := estimate P.path u j hj (zero_le_one.trans (rateOne prev)) (zero_le_one.trans (rateOne j))
    (fOne j) (zero_lt_one.trans_le (oneGap prev j prevLt)) (column.expFloor j) sharpened
    ((le_abs_self _).trans (upper j)) logGap n
  exact initialExceptional_widen_datum j hj chosenOne final

#print axioms chartFamily_exceptional_of_dependent_or_uncapped

end Hilbert16.FramePolynomial.ChartRoomAssembly
