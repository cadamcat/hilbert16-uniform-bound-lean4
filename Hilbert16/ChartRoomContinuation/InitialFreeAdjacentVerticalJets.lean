import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.ChartRoomContinuation.InitialCappedVerticalJets
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialFreeAdjacentVerticalRules
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.VertCalc
/-! # Second vertical jets at consecutive free nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- At consecutive free nodes the later vertical jets control both the
left logarithm and the gap, in their respective real scales. Each cap uses
the jets of its actual later child and the two real jets of its actual gap.
Source: `02-flags.tex:298–322,366–407,426–492`. -/
theorem initialFreeAdjacent_vertical_jets_exists {J K : ℝ} (realCap : 0 ≤ J)
    (verticalCap : 0 ≤ K) (p q : ℕ) :
    ∃ (C floor : ℝ) (power : ℕ), 0 ≤ C ∧
      ∀ {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) (rules : FollowsFreeRules P)
        (D : BandDetermination P) (l next : Fin k)
        (adjacent : (F.freeNode next).val = (F.freeNode l).val + 1) (u : ℝ), P.start < u →
        let i := F.freeNode l
        let j := F.freeNode next
        let f := P.referenceLog i u
        let gap := fun v => P.referenceLog i v - P.referenceLog j v
        let U := initialVerticalSegment P i u
        let L := fun s => initialVerticalLog D s u
        (∀ w ∈ U, (u : ℂ) + Complex.I * w ∈ D.domain ∩ P.domain) →
        floor ≤ f → 1 ≤ gap u → f / 2 ≤ P.rate i u → JetsAt 2 J p gap u →
        (∀ s, i < s → floor ≤ P.referenceLog s u) →
        (∀ s, i < s → P.referenceLog s u / 2 ≤ P.rate s u) →
        (∀ s, i < s → |deriv (P.rate s) u| ≤ P.rate s u ^ 2 / 16) →
        (∀ s, VSm (L s) U) →
        (∀ s, i < s → VJ 2 (K * P.referenceLog s u * plog q (P.referenceLog s u)) (L s) U) →
        (∀ s, i < s → ∀ w ∈ U,
          |(L s w).re - P.referenceLog s u| ≤ 1 / 4 ∧
          |(L s w).im - w * P.rate s u| ≤ 1 / 4 ∧
          ‖deriv (L s) w - Complex.I * (P.rate s u : ℂ)‖ ≤ P.rate s u / 4) →
        VJ 2 (C * f * plog power f) (L i) U ∧
        VJ 2 (C * gap u * plog power (gap u)) (fun w => L i w - L j w) U := by
  obtain ⟨Cg, Lg, pg, CgNonnegative, cap⟩ :=
    initialCapped_vertical_jets_exists realCap verticalCap (by norm_num : (0 : ℝ) ≤ 4) p q
  let G := max 1 Cg
  let C := K + G
  let floor := max 64 Lg
  let power := max q pg
  have GNonnegative : 0 ≤ G := zero_le_one.trans (le_max_left _ _)
  have CNonnegative : 0 ≤ C := add_nonneg verticalCap GNonnegative
  refine ⟨C, floor, power, CNonnegative, ?_⟩
  intro m k F P rules D l next adjacent u past i j f gap U L inside leftFloor gapOne leftRate realJets
    laterFloors laterRates slow smooth laterJets close
  have step : i < j := Fin.lt_def.mpr (by rw [show j.val = i.val + 1 from adjacent]; exact Nat.lt_succ_self _)
  have floor64 : 64 ≤ floor := le_max_left _ _
  have laterOne : 1 ≤ P.referenceLog j u := (by norm_num : (1 : ℝ) ≤ 64).trans
    (floor64.trans (laterFloors j step))
  have gapBelow : gap u ≤ f := by dsimp only [gap, f]; linarith only [laterOne]
  have leftOne := gapOne.trans gapBelow
  have laterBelow : P.referenceLog j u ≤ f := by
    change 1 ≤ f - P.referenceLog j u at gapOne
    linarith only [gapOne]
  have openU : IsOpen U := isOpen_Ioo
  have rate16 : 16 ≤ P.rate i u := by linarith only [leftRate, floor64.trans leftFloor]
  have positiveRate : 0 < P.rate i u := by linarith only [rate16]
  have narrow (w : ℝ) (hw : w ∈ U) : |w| * P.rate i u ≤ 4 ∧ |w| ≤ 1 / 4 := by
    have h : |w| ≤ 4 / P.rate i u := (abs_lt.mpr hw).le
    exact ⟨(le_div_iff₀ positiveRate).mp h, h.trans
      ((div_le_iff₀ positiveRate).mpr (by linarith only [rate16]))⟩
  have gapJets : VJ 2 (G * gap u * plog power (gap u)) (fun w => L i w - L j w) U := by
    rcases initialFreeAdjacent_vertical_rules P rules D l next adjacent u U inside with
      ⟨x, positive, realEquation, verticalEquation⟩ |
      ⟨x, τ, child, positive, tuning, after, realEquation, verticalEquation⟩
    · have v := vexp_jets (S := 2) x (u - P.anchor) U
      have atU : gap u = x * Real.exp (u - P.anchor) := realEquation u past
      rw [abs_of_pos positive, ← atU] at v
      have budget := VJ.congr openU verticalEquation v
      have g := zero_le_one.trans gapOne
      exact budget.mono ((le_mul_of_one_le_left g (le_max_left _ _)).trans
        (le_mul_of_one_le_right (mul_nonneg GNonnegative g) (one_le_plog gapOne _)))
    · let g := capFun x P.anchor τ (P.referenceLog (F.freeNode child))
      have jetsG : JetsAt 2 J p g u :=
        JetsAt.congr (fun v hv => (realEquation v hv).symm) past realJets
      have real : gap u = g u := realEquation u past
      have childFloor : 64 ≤ P.referenceLog (F.freeNode child) u :=
        floor64.trans (laterFloors _ after)
      have fast : 32 ≤ P.rate (F.freeNode child) u := by linarith only [childFloor, laterRates _ after]
      have smoothReal : Smooth (P.referenceLog (F.freeNode child)) :=
        fun r => (P.referenceLog_smooth _).of_le (by exact_mod_cast le_top)
      have budget := cap openU (x₀ := x) (a := P.anchor) (τ := τ)
        (f := P.referenceLog (F.freeNode child)) (G := L (F.freeNode child))
        (u := u) (left := f) (Λ := P.rate i u) positive tuning smoothReal
        (show 1 ≤ g u from real ▸ gapOne) (show g u ≤ f from real ▸ gapBelow)
        ((le_max_right _ _).trans leftFloor) ((le_max_right _ _).trans (laterFloors _ after))
        fast (laterRates _ after) leftRate (slow _ after) jetsG (smooth _) (laterJets _ after)
        (fun w hw => ⟨(narrow w hw).1, (narrow w hw).2, close _ after w hw⟩)
      have bound : VJ 2 (Cg * g u * plog pg (g u)) (fun w => L i w - L j w) U :=
        VJ.congr openU verticalEquation budget
      rw [← real] at bound
      exact bound.mono (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans gapOne))
        (plog_mono_pow gapOne (le_max_right _ _)) (plog_nonneg gapOne _)
        (mul_nonneg GNonnegative (zero_le_one.trans gapOne)))
  have sum := VJ.add openU (laterJets j step) gapJets (smooth j) ((smooth i).sub (smooth j))
  have same : (fun w => L j w + (L i w - L j w)) = L i := by
    funext w
    ring
  rw [same] at sum
  have laterBudget : K * P.referenceLog j u * plog q (P.referenceLog j u) ≤ K * f * plog power f :=
    mul_le_mul (mul_le_mul_of_nonneg_left laterBelow verticalCap)
      ((plog_mono laterOne laterBelow q).trans (plog_mono_pow leftOne (le_max_left _ _)))
      (plog_nonneg laterOne q) (mul_nonneg verticalCap (zero_le_one.trans leftOne))
  have gapBudget : G * gap u * plog power (gap u) ≤ G * f * plog power f :=
    mul_le_mul (mul_le_mul_of_nonneg_left gapBelow GNonnegative) (plog_mono gapOne gapBelow power)
      (plog_nonneg gapOne _) (mul_nonneg GNonnegative (zero_le_one.trans leftOne))
  refine ⟨sum.mono ?_, gapJets.mono ?_⟩
  · have combined := add_le_add laterBudget gapBudget
    dsimp only [C]
    linarith only [combined]
  · have compare : G ≤ C := le_add_of_nonneg_left verticalCap
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right compare (zero_le_one.trans gapOne))
      (plog_nonneg gapOne _)

#print axioms initialFreeAdjacent_vertical_jets_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
