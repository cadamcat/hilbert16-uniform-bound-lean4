import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.ChartRoomContinuation.InitialCappedPolynomialJets
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialFreeAdjacentVerticalRules
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.VertCalc
/-! # Polynomial vertical jet bounds at consecutive free nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- At every requested order, the left free logarithm has polynomial
vertical jet bounds from those of the later free logarithms. The capped
case also uses the first real jet of the gap and the angular approximation
of its child. Source: `02-flags.tex:298–322,366–407,426–492`. -/
theorem initialFreeAdjacent_vertical_polynomial_exists {J K : ℝ} (realCap : 0 ≤ J)
    (verticalCap : 0 ≤ K) (N p q : ℕ) :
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
        (∀ s, i < s → 1 ≤ P.referenceLog s u) →
        (∀ s, i < s → P.referenceLog s u ≤ f) →
        (∀ s, i < s → 0 ≤ P.rate s u) →
        (∀ s, VSm (L s) U) →
        (∀ s : Fin k, i < F.freeNode s →
          VJ N (K * (P.referenceLog (F.freeNode s) u) ^ q) (L (F.freeNode s)) U) →
        (∀ s : Fin k, i < F.freeNode s → ∀ w ∈ U,
          |(L (F.freeNode s) w).re - P.referenceLog (F.freeNode s) u| ≤ 1 / 4 ∧
          |(L (F.freeNode s) w).im - w * P.rate (F.freeNode s) u| ≤ 1 / 4) →
        VJ N (C * f ^ power) (L i) U := by
  obtain ⟨Cg, Lg, pg, _, cap⟩ :=
    initialCap_vertical_polynomial_exists (W := 4) realCap verticalCap N p q
  let G := max 1 Cg
  let C := K + G
  let floor := max 32 Lg
  let power := max q (max 1 pg)
  have GNonnegative : 0 ≤ G := zero_le_one.trans (le_max_left _ _)
  have CNonnegative : 0 ≤ C := add_nonneg verticalCap GNonnegative
  refine ⟨C, floor, power, CNonnegative, ?_⟩
  intro m k F P rules D l next adjacent u past i j f gap U L inside leftFloor gapOne leftRate realJets
    laterFloors laterBelow laterRates smooth laterJets close
  have step : i < j := Fin.lt_def.mpr (by rw [show j.val = i.val + 1 from adjacent]; exact Nat.lt_succ_self _)
  have laterOne : 1 ≤ P.referenceLog j u := laterFloors j step
  have gapBelow : gap u ≤ f := by dsimp only [gap, f]; linarith only [laterOne]
  have leftOne := gapOne.trans gapBelow
  have openU : IsOpen U := isOpen_Ioo
  have rate16 : 16 ≤ P.rate i u := by linarith only [leftRate, leftFloor, le_max_left 32 Lg]
  have positiveRate : 0 < P.rate i u := by linarith only [rate16]
  have narrow (w : ℝ) (hw : w ∈ U) : |w| * P.rate i u ≤ 4 ∧ |w| ≤ 1 / 4 := by
    have h : |w| ≤ 4 / P.rate i u := (abs_lt.mpr hw).le
    exact ⟨(le_div_iff₀ positiveRate).mp h, h.trans
      ((div_le_iff₀ positiveRate).mpr (by linarith only [rate16]))⟩
  have extend {B g : ℝ} {a : ℕ} (budget : B ≤ G) (degree : a ≤ power)
      (one : 1 ≤ g) (compare : g ≤ f) : B * g ^ a ≤ G * f ^ power :=
    mul_le_mul budget ((pow_le_pow_left₀ (zero_le_one.trans one) compare _).trans
      (pow_le_pow_right₀ leftOne degree)) (pow_nonneg (zero_le_one.trans one) _) GNonnegative
  have gapJets : VJ N (G * f ^ power) (fun w => L i w - L j w) U := by
    rcases initialFreeAdjacent_vertical_rules P rules D l next adjacent u U inside with
      ⟨x, positive, realEquation, verticalEquation⟩ |
      ⟨x, τ, child, positive, tuning, after, realEquation, verticalEquation⟩
    · have v := vexp_jets (S := N) x (u - P.anchor) U
      rw [abs_of_pos positive] at v
      have budget := VJ.congr openU verticalEquation v
      rw [← show gap u = x * Real.exp (u - P.anchor) from realEquation u past] at budget
      exact budget.mono (by
        simpa only [one_mul, pow_one] using
          extend (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) gapOne gapBelow)
    · let g := capFun x P.anchor τ (P.referenceLog (F.freeNode child))
      have jetsG : JetsAt 2 J p g u :=
        JetsAt.congr (fun v hv => (realEquation v hv).symm) past realJets
      have real : gap u = g u := realEquation u past
      have smoothReal : Smooth (P.referenceLog (F.freeNode child)) :=
        fun r => (P.referenceLog_smooth _).of_le (by exact_mod_cast le_top)
      have budget := cap openU (x₀ := x) (a := P.anchor) (τ := τ)
        (f := P.referenceLog (F.freeNode child)) (G := L (F.freeNode child))
        (u := u) (left := f) (Λ := P.rate i u) positive tuning smoothReal
        (show 1 ≤ g u from real ▸ gapOne) (show g u ≤ f from real ▸ gapBelow)
        ((le_max_right _ _).trans leftFloor) (laterFloors _ after) (laterBelow _ after) (laterRates _ after)
        leftRate jetsG (smooth _) (laterJets _ after)
        (fun w hw => ⟨(narrow w hw).1, (narrow w hw).2, close _ after w hw⟩)
      exact (VJ.congr openU verticalEquation budget).mono
        (extend (le_max_right _ _) ((le_max_right _ _).trans (le_max_right _ _)) leftOne le_rfl)
  have sum := VJ.add openU (laterJets next step) gapJets (smooth j) ((smooth i).sub (smooth j))
  have same : (fun w => L j w + (L i w - L j w)) = L i := by
    funext w
    ring
  rw [same] at sum
  refine sum.mono ?_
  have nodeBudget : K * (P.referenceLog j u) ^ q ≤ K * f ^ power :=
    mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (zero_le_one.trans laterOne) (laterBelow j step) _).trans
      (pow_le_pow_right₀ leftOne (le_max_left _ _))) verticalCap
  rw [show C * f ^ power = K * f ^ power + G * f ^ power by dsimp [C]; ring]
  exact add_le_add nodeBudget le_rfl

#print axioms initialFreeAdjacent_vertical_polynomial_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
