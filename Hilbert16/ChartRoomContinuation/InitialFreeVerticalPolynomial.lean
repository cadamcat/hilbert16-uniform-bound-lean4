import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialFreeVerticalPolynomialStep
import Hilbert16.ChartRoomContinuation.InitialVerticalJetColumns
import Hilbert16.ChartRoomContinuation.InitialVerticalSliceCloseness
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
/-! # Common polynomial vertical jet bounds for free logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- Descending through the free nodes gives a polynomial bound on all
requested vertical jets. The existing second-order cap supplies the
small angular error used in the cap sector condition.
Source: `02-flags.tex:288–407,426–492` and `04-calculus.tex:46–57`. -/
theorem initialFreeVertical_polynomial_exists {m k : ℕ} (F : FlagSignature m k)
    {J B : ℝ} (realCap : 0 ≤ J) (lowCap : 0 ≤ B) (N p q : ℕ) (order : 1 ≤ N) :
    ∃ (C floor : ℝ) (power : ℕ), 0 ≤ C ∧ 1 ≤ floor ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (u M : ℝ) (fraction : Fin m → ℝ),
        InitialVerticalJetColumn P D u J M p fraction →
        (∀ l, floor ≤ P.referenceLog l u) →
        (∀ l s, l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
        (∀ l, VJ 2 (B * P.referenceLog l u * plog q (P.referenceLog l u))
          (initialVerticalLog D l u) (initialVerticalSegment P l u)) →
        ∀ l : Fin k, let i := F.freeNode l
          VJ N (C * (P.referenceLog i u) ^ power) (initialVerticalLog D i u) (initialVerticalSegment P i u) := by
  obtain ⟨errorFloor, close⟩ := initialVerticalSlice_closeness_exists lowCap
    (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 1 / 4) q 2 le_rfl
  let tail (start : ℕ) (C : ℝ) (power : ℕ) (P : FreePath F) (D : BandDetermination P) (u : ℝ) :=
    ∀ l : Fin k, start ≤ l.val → let i := F.freeNode l
      VJ N (C * (P.referenceLog i u) ^ power) (initialVerticalLog D i u) (initialVerticalSegment P i u)
  have extend {C C' : ℝ} {a b : ℕ} {f : ℝ} (compare : C ≤ C') (nonnegative : 0 ≤ C')
      (degree : a ≤ b) (one : 1 ≤ f) : C * f ^ a ≤ C' * f ^ b :=
    mul_le_mul compare (pow_le_pow_right₀ one degree) (by positivity) nonnegative
  have uniform (count : ℕ) :
      ∃ (C floor : ℝ) (power : ℕ), 0 ≤ C ∧ 1 ≤ floor ∧
        ∀ (P : FreePath F) (D : BandDetermination P) (u M : ℝ) (fraction : Fin m → ℝ),
          InitialVerticalJetColumn P D u J M p fraction →
          (∀ l, floor ≤ P.referenceLog l u) →
          (∀ l s, l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
          (∀ l, VJ 2 (B * P.referenceLog l u * plog q (P.referenceLog l u))
            (initialVerticalLog D l u) (initialVerticalSegment P l u)) →
          tail (k - count) C power P D u := by
    induction count with
    | zero =>
      refine ⟨0, 1, 0, le_rfl, le_rfl, ?_⟩
      intro P D u M fraction column logs gaps low l index
      have size := l.isLt
      omega
    | succ count ih =>
      by_cases endOfFlag : k ≤ count
      · have same : k - (count + 1) = k - count := by omega
        simpa only [Nat.succ_eq_add_one, same] using ih
      obtain ⟨K, previousFloor, r, nonnegative, previousOne, previous⟩ := ih
      let l : Fin k := ⟨k - (count + 1), by omega⟩
      let i := F.freeNode l
      have next : l.val + 1 = k - count := by dsimp [l]; omega
      obtain ⟨C, nodeFloor, power, nodeNonnegative, node⟩ :=
        initialFreeVertical_polynomial_step_exists l realCap nonnegative N p r order
      let floor := max previousFloor (max (max 1 nodeFloor) errorFloor)
      have previousLe : previousFloor ≤ floor := le_max_left _ _
      have nodeLe : max 1 nodeFloor ≤ floor := (le_max_left _ _).trans (le_max_right _ _)
      have errorLe : errorFloor ≤ floor := (le_max_right _ _).trans (le_max_right _ _)
      have one := previousOne.trans previousLe
      have capNonnegative : 0 ≤ max K C := nonnegative.trans (le_max_left _ _)
      refine ⟨max K C, floor, max r power, capNonnegative, one, ?_⟩
      intro P D u M fraction column logs gaps low
      let U := fun s => initialVerticalSegment P s u
      let L := fun s => initialVerticalLog D s u
      have prev := previous P D u M fraction column (fun s => previousLe.trans (logs s))
        (fun s t st => previousLe.trans (gaps s t st)) low
      have later (a : Fin k) (after : l < a) :
          VJ N (K * (P.referenceLog (F.freeNode a) u) ^ r) (L (F.freeNode a)) (U (F.freeNode a)) :=
        prev a (next ▸ Nat.succ_le_of_lt (Fin.lt_def.mp after))
      have nested (s : Fin m) (after : i ≤ s) : U i ⊆ U s :=
        column.nested (zero_lt_one.trans_le (one.trans (logs s))) after
      have closeLater (a : Fin k) (after : i < F.freeNode a) (w : ℝ) (hw : w ∈ U i) :
          |(L (F.freeNode a) w).re - P.referenceLog (F.freeNode a) u| ≤ 1 / 4 ∧
          |(L (F.freeNode a) w).im - w * P.rate (F.freeNode a) u| ≤ 1 / 4 := by
        let s := F.freeNode a
        have inLater := nested s after.le hw
        have positive : 0 < P.rate s u := by linarith only [column.rates s, one.trans (logs s)]
        have angle : |w| * P.rate s u ≤ 4 := (le_div_iff₀ positive).mp (abs_lt.mpr inLater).le
        obtain ⟨re, im, _⟩ := close (errorLe.trans (logs s)) (column.smooth s s) (low s)
          (column.atZero s).1 (column.atZero s).2 (column.rates s) w inLater angle
        exact ⟨re, im⟩
      have current := node P D u M fraction column (fun s => nodeLe.trans (logs s))
        (fun s t st => nodeLe.trans (gaps s t st))
        (fun a after w hw => later a (F.freeNode.lt_iff_lt.mp after) w (nested _ after.le hw)) closeLater
      intro a index
      have atTail : l ≤ a := Fin.le_def.mpr index
      rcases atTail.eq_or_lt with same | after
      · subst a
        exact current.mono (extend (le_max_right _ _) capNonnegative (le_max_right _ _) (one.trans (logs i)))
      · exact (later a after).mono (extend (le_max_left _ _) capNonnegative (le_max_left _ _)
          (one.trans (logs (F.freeNode a))))
  obtain ⟨C, floor, r, nonnegative, one, bound⟩ := uniform k
  refine ⟨C, floor, r, nonnegative, one, ?_⟩
  intro P D u M fraction column logs gaps low l
  exact bound P D u M fraction column logs gaps low l (by simp)

#print axioms initialFreeVertical_polynomial_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
