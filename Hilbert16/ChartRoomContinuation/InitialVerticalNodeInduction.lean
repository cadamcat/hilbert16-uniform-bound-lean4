import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialVerticalJetColumns
import Hilbert16.ChartRoomContinuation.InitialVerticalNodeStep
import Hilbert16.ChartRoomContinuation.InitialVerticalSliceCloseness
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
/-! # A common vertical jet cap for all logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- Descending through the finite flag fixes a common vertical jet cap
before the real column and the selected member. Later vertical slices
contain the slice at the current node by real-rate ordering.
Source: `02-flags.tex:338–424,426–492` and `04-calculus.tex:46–57`. -/
theorem initialVerticalNodes_jets_exists {m k : ℕ} (F : FlagSignature m k)
    {J M : ℝ} (realCap : 0 ≤ J) (backgroundCap : 0 ≤ M) (p : ℕ) :
    ∃ (C floor : ℝ) (power : ℕ), 0 ≤ C ∧ 1 ≤ floor ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (u : ℝ) (fraction : Fin m → ℝ),
        InitialVerticalJetColumn P D u J M p fraction →
        (∀ l, floor ≤ P.referenceLog l u) →
        (∀ l s, l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
        ∀ l, VJ 2 (C * P.referenceLog l u * plog power (P.referenceLog l u))
          (initialVerticalLog D l u) (initialVerticalSegment P l u) := by
  let tail (start : ℕ) (K : ℝ) (q : ℕ) (P : FreePath F) (D : BandDetermination P) (u : ℝ) :=
    ∀ l : Fin m, start ≤ l.val → VJ 2 (K * P.referenceLog l u * plog q (P.referenceLog l u))
      (initialVerticalLog D l u) (initialVerticalSegment P l u)
  have extend (K C : ℝ) (q power : ℕ) (positive : 0 ≤ K) (constant : K ≤ C)
      (exponent : q ≤ power) {f : ℝ} (large : 1 ≤ f) :
      K * f * plog q f ≤ C * f * plog power f :=
    mul_le_mul (mul_le_mul_of_nonneg_right constant (zero_le_one.trans large))
      (plog_mono_pow large exponent) (plog_nonneg large _)
      (mul_nonneg (positive.trans constant) (zero_le_one.trans large))
  have uniform (count : ℕ) :
      ∃ (K floor : ℝ) (q : ℕ), 0 ≤ K ∧ 1 ≤ floor ∧
        ∀ (P : FreePath F) (D : BandDetermination P) (u : ℝ) (fraction : Fin m → ℝ),
          InitialVerticalJetColumn P D u J M p fraction →
          (∀ l, floor ≤ P.referenceLog l u) →
          (∀ l s, l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
          tail (m - count) K q P D u := by
    induction count with
    | zero =>
      refine ⟨0, 1, 0, le_rfl, le_rfl, ?_⟩
      intro P D u fraction column logs gaps l index
      have size := l.isLt
      omega
    | succ count ih =>
      by_cases endOfFlag : m ≤ count
      · have same : m - (count + 1) = m - count := by omega
        simpa only [Nat.succ_eq_add_one, same] using ih
      obtain ⟨K, previousFloor, q, nonnegative, previousOne, previous⟩ := ih
      let i : Fin m := ⟨m - (count + 1), by omega⟩
      have next : i.val + 1 = m - count := by dsimp [i]; omega
      obtain ⟨C, nodeFloor, power, nodeNonnegative, node⟩ :=
        initialVerticalNode_step_exists i realCap nonnegative backgroundCap p q
      obtain ⟨closeFloor, close⟩ := initialVerticalSlice_closeness_exists nonnegative
        (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 1 / 4) q 2 le_rfl
      let floor := max previousFloor (max (max 1 nodeFloor) closeFloor)
      have previousLe : previousFloor ≤ floor := le_max_left _ _
      have nodeLe : max 1 nodeFloor ≤ floor := (le_max_left _ _).trans (le_max_right _ _)
      have closeLe : closeFloor ≤ floor := (le_max_right _ _).trans (le_max_right _ _)
      have one := previousOne.trans previousLe
      refine ⟨max K C, floor, max q power, nonnegative.trans (le_max_left _ _), one, ?_⟩
      intro P D u fraction column logs gaps
      let U := initialVerticalSegment P i u
      let L := fun l => initialVerticalLog D l u
      have prev := previous P D u fraction column (fun l => previousLe.trans (logs l))
        (fun l s ls => previousLe.trans (gaps l s ls))
      have later (l : Fin m) (after : i < l) :
          VJ 2 (K * P.referenceLog l u * plog q (P.referenceLog l u)) (L l)
            (initialVerticalSegment P l u) :=
        prev l (next ▸ Nat.succ_le_of_lt (Fin.lt_def.mp after))
      have smaller (l : Fin m) (after : i < l) : U ⊆ initialVerticalSegment P l u :=
        column.nested (zero_lt_one.trans_le (one.trans (logs l))) after.le
      have closeLater (l : Fin m) (after : i < l) (w : ℝ) (hw : w ∈ U) :
          |(L l w).re - P.referenceLog l u| ≤ 1 / 4 ∧
          |(L l w).im - w * P.rate l u| ≤ 1 / 4 ∧
          ‖deriv (L l) w - Complex.I * (P.rate l u : ℂ)‖ ≤ P.rate l u / 4 := by
        have inLater := smaller l after hw
        have ratePositive : 0 < P.rate l u := by linarith only [one.trans (logs l), column.rates l]
        have angular : |w| * P.rate l u ≤ 4 :=
          (le_div_iff₀ ratePositive).mp (abs_lt.mpr inLater).le
        obtain ⟨re, im, deriv⟩ := close (closeLe.trans (logs l)) (column.smooth l l) (later l after)
          (column.atZero l).1 (column.atZero l).2 (column.rates l) w inLater angular
        exact ⟨re, im, deriv.trans_eq (by ring)⟩
      have current := node P D u fraction column (fun l => nodeLe.trans (logs l))
        (fun l s ls => nodeLe.trans (gaps l s ls))
        (fun l after w hw => later l after w (smaller l after hw)) closeLater
      intro l index
      have atTail : i ≤ l := Fin.le_def.mpr index
      rcases atTail.eq_or_lt with same | after
      · subst l
        exact current.mono (extend C (max K C) power (max q power) nodeNonnegative
          (le_max_right _ _) (le_max_right _ _) (one.trans (logs i)))
      · exact (later l after).mono (extend K (max K C) q (max q power) nonnegative
          (le_max_left _ _) (le_max_left _ _) (one.trans (logs l)))
  obtain ⟨K, floor, q, nonnegative, one, bound⟩ := uniform m
  refine ⟨K, floor, q, nonnegative, one, ?_⟩
  intro P D u fraction column logs gaps l
  exact bound P D u fraction column logs gaps l (by simp)

#print axioms initialVerticalNodes_jets_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
