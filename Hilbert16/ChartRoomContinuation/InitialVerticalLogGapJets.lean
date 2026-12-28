import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialVerticalAdjacentGapStep
import Hilbert16.ChartRoomContinuation.InitialVerticalGapsFromAdjacent
import Hilbert16.ChartRoomContinuation.InitialVerticalJetColumns
import Hilbert16.ChartRoomContinuation.InitialVerticalNodeInduction
import Hilbert16.ChartRoomContinuation.InitialVerticalSliceCloseness
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
/-! # Common vertical jets of logarithms and their differences -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- Uniform vertical jets of logarithms and ordered gaps on the selected
chart. One constant, exponent and floor work for every admitted column.
Source: `02-flags.tex:338–424,426–492` and `04-calculus.tex:46–57`. -/
theorem initialVerticalLogGap_jets_exists {m k : ℕ} {F : FlagSignature m k}
    (V : FlagSequence F) (fraction : Fin m → ℝ)
    (fractionBounds : ∀ i, 0 < fraction i ∧ fraction i ≤ 1) {J M : ℝ}
    (realCap : 0 ≤ J) (backgroundCap : 0 ≤ M) (p : ℕ) :
    ∃ (C floor : ℝ) (power : ℕ), 0 ≤ C ∧ 1 ≤ floor ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (u : ℝ),
        InitialVerticalJetColumn P D u J M p fraction →
        (∀ l, floor ≤ P.referenceLog l u) →
        (∀ l s, l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
        (∀ l, VJ 2 (C * P.referenceLog l u * plog power (P.referenceLog l u))
          (initialVerticalLog D l u) (initialVerticalSegment P l u)) ∧
        ∀ l s, l < s → VJ 2 (C * (P.referenceLog l u - P.referenceLog s u) *
          plog power (P.referenceLog l u - P.referenceLog s u))
            (fun w => initialVerticalLog D l u w - initialVerticalLog D s u w)
            (initialVerticalSegment P l u) := by
  obtain ⟨K, nodeFloor, q, KNonnegative, nodeOne, nodes⟩ :=
    initialVerticalNodes_jets_exists F realCap backgroundCap p
  let Index := {i : Fin m // i.val + 1 < m}
  choose gapConstant gapFloor gapPower gapNonnegative gapStep using fun a : Index =>
    initialVerticalAdjacentGap_step_exists V a.val a.property fraction (fractionBounds a.val).1
      (fractionBounds a.val).2 realCap KNonnegative backgroundCap p q
  obtain ⟨gapTarget, gapLate⟩ := eventually_atTop.mp
    (eventually_all.mpr fun a : Index => eventually_ge_atTop (max 1 (gapFloor a)))
  obtain ⟨closeFloor, close⟩ := initialVerticalSlice_closeness_exists KNonnegative
    (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 1 / 4) q 2 le_rfl
  let C := K + ∑ a : Index, gapConstant a
  let floor := max nodeFloor (max gapTarget closeFloor)
  let power := q + ∑ a : Index, gapPower a
  have CNonnegative : 0 ≤ C := add_nonneg KNonnegative (Finset.sum_nonneg fun a _ => gapNonnegative a)
  have one := nodeOne.trans (le_max_left _ _ : nodeFloor ≤ floor)
  have budget {B f : ℝ} {a : ℕ} (nonnegative : 0 ≤ B) (bounds : B ≤ C) (degree : a ≤ power)
      (positive : 1 ≤ f) : B * f * plog a f ≤ C * f * plog power f :=
    mul_le_mul (mul_le_mul_of_nonneg_right bounds (zero_le_one.trans positive))
      (plog_mono_pow positive degree) (plog_nonneg positive _) (mul_nonneg CNonnegative (zero_le_one.trans positive))
  refine ⟨C, floor, power, CNonnegative, one, ?_⟩
  intro P D u column logs gaps
  let U := fun l => initialVerticalSegment P l u
  let L := fun l => initialVerticalLog D l u
  have jets := nodes P D u fraction column (fun l => (le_max_left _ _).trans (logs l))
    (fun l s ls => (le_max_left _ _).trans (gaps l s ls))
  have nested (l s : Fin m) (ls : l ≤ s) : U l ⊆ U s :=
    column.nested (zero_lt_one.trans_le (one.trans (logs s))) ls
  refine ⟨fun l => (jets l).mono (budget KNonnegative
    (le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => gapNonnegative a)) (Nat.le_add_right _ _)
    (one.trans (logs l))), ?_⟩
  apply initialVerticalGaps_jets_from_adjacent CNonnegative U (fun l => P.referenceLog l u) L
    (fun _ => isOpen_Ioo) nested (fun l => column.smooth l l) (fun l s ls => one.trans (gaps l s ls))
  intro i h
  let j : Fin m := ⟨i.val + 1, h⟩
  let a : Index := ⟨i, h⟩
  have after : i < j := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have localFloor : max 1 (gapFloor a) ≤ floor :=
    (gapLate gapTarget le_rfl a).trans ((le_max_left _ _).trans (le_max_right _ _))
  have closeLe : closeFloor ≤ floor := (le_max_right _ _).trans (le_max_right _ _)
  have closeLater (l : Fin m) (later : i < l) (w : ℝ) (hw : w ∈ U i) :
      |(L l w).re - P.referenceLog l u| ≤ 1 / 4 ∧
      |(L l w).im - w * P.rate l u| ≤ 1 / 4 ∧
      ‖deriv (L l) w - Complex.I * (P.rate l u : ℂ)‖ ≤ P.rate l u / 4 := by
    have laterHeight := nested i l later.le hw
    have positive : 0 < P.rate l u := by linarith only [column.rates l, one.trans (logs l)]
    have angular : |w| * P.rate l u ≤ 4 :=
      (le_div_iff₀ positive).mp (abs_lt.mpr laterHeight).le
    obtain ⟨re, im, deriv⟩ := close (closeLe.trans (logs l)) (column.smooth l l) (jets l)
      (column.atZero l).1 (column.atZero l).2 (column.rates l) w laterHeight angular
    exact ⟨re, im, deriv.trans_eq (by ring)⟩
  have bound := gapStep a P D u column (fun l => localFloor.trans (logs l))
    (fun l s ls => localFloor.trans (gaps l s ls))
    (fun l later w hw => jets l w (nested i l later hw)) closeLater
  have constant : gapConstant a ≤ C :=
    (Finset.single_le_sum (fun b _ => gapNonnegative b) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left KNonnegative)
  have degree : gapPower a ≤ power :=
    (Finset.single_le_sum (fun b _ => Nat.zero_le (gapPower b)) (Finset.mem_univ a)).trans (Nat.le_add_left _ _)
  exact bound.mono (budget (gapNonnegative a) constant degree (one.trans (gaps i j after)))

#print axioms initialVerticalLogGap_jets_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
