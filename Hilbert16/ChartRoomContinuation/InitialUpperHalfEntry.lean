import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialLogGoodDisplacement
import Hilbert16.ChartRoomContinuation.InitialWindowCollarBudget
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodUnique
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.GoodPhase
/-! # Preserving the upper half of an entering good collar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- In the upper half of the original entering collar, a high-order
background difference and a common numerical threshold ensure that the
point stays strictly above the new entering edge. At greater heights the
upper bound on the new good contour supplies the comparison directly.
Source: `02-flags.tex:581–619,735–760`, `04-calculus.tex:795–812`. -/
theorem initialBand_upper_half_above_new_entry
    {m k : ℕ} {F : FlagSignature m k} {P P' : FreePath F}
    {D : Bool → Fin m → BandDetermination P'} {N : ℕ} {width start : ℝ}
    (G : AngularGeometry P) (H : AngularGeometry P') (estimates : PathEstimates P' D N width start)
    (determination : ∀ sign j, H.determination sign j = D sign j) (widthLarge : 4 ≤ width)
    (sign : Bool) (j : Fin m) (z : ℂ) (pathLate : start < z.re)
    (oldLate : G.commonStart < z.re) (newLate : H.commonStart < z.re)
    (angle : G.epsilon j = H.epsilon j) (rate : P.rate j z.re = P'.rate j z.re)
    (reference : ∀ l, j ≤ l → P'.referenceLog l z.re = P.referenceLog l z.re)
    (oldError : G.error.value z.re ≤ 1 / 2) (newError : H.error.value z.re ≤ 1 / 2)
    (pathError : estimates.error.value z.re ≤ 1 / 2) (freeLog : P'.freeLog = P.freeLog)
    (rateOne : ∀ l, j ≤ l → 1 ≤ P.rate l z.re)
    {K L C θ η : ℝ} (Knonneg : 0 ≤ K) (Lnonneg : 0 ≤ L)
    (constantBound : G.constant ≤ C) (anglePositive : 0 < θ) (angleBound : θ ≤ G.epsilon j)
    {q : ℕ} (order : 3 ≤ q)
    (ready : (2 * C * (2 * (1 + Real.exp 1 * K) ^ m * L) * 6 ^ q) / θ ≤ P.rate j z.re)
    (windowReady : 6 / P.rate j z.re ≤ η)
    (weighted : ∀ i, j ≤ i → i ∉ range F.freeNode →
      ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l z.re) * P.rate l z.re) ≤ K * P.rate i z.re)
    (background : ∀ (w : ℂ) (ρ : ℝ), w.re = z.re → w ∈ (G.room sign j).domain →
      (4 / 3 : ℝ) * |z.im| ≤ ρ → |w.im| ≤ ρ → ρ ≤ η →
      ∀ i, ‖(D sign j).background w i - (G.determination sign j).background w i‖ ≤ L * ρ ^ q)
    (widths : (G.room sign j).collarWidth z.re ≤ (H.room sign j).collarWidth z.re)
    (upperHalf : (G.room sign j).good z.re - (G.room sign j).collarWidth z.re / 2 < signedHeight sign z) :
    (H.room sign j).good z.re - (H.room sign j).collarWidth z.re < signedHeight sign z := by
  let u := z.re
  let a := (G.room sign j).good u
  let w := atHeight sign u a
  let rateAt := P.rate j u
  let ρ := 6 / rateAt
  have roomLate : (G.room sign j).start < u := by rwa [G.common_start]
  obtain ⟨aPositive, aBound, _, _, _⟩ :=
    good_contour_facts G (D := G.determination) (fun _ _ => rfl) sign j oldLate oldError
  obtain ⟨_, newBound, _, _, _⟩ :=
    good_contour_facts H determination sign j newLate newError
  have ratePositive : 0 < rateAt := zero_lt_one.trans_le (rateOne j le_rfl)
  by_cases high : Real.pi / rateAt ≤ signedHeight sign z
  · have newWidth := (H.room sign j).collar_positive u (by rwa [H.common_start])
    have newBound' : (H.room sign j).good u < Real.pi / rateAt := by
      rw [← rate] at newBound
      exact newBound
    linarith
  · have heightPositive : 0 < signedHeight sign z := by
      have small := ((G.room sign j).collar_small u roomLate).2
      linarith [upperHalf]
    have absoluteHeight : |z.im| = signedHeight sign z := by
      have signedAbs : |signedHeight sign z| = |z.im| := by
        rw [signedHeight, abs_mul, abs_lateralSign, one_mul]
      exact signedAbs.symm.trans (abs_of_pos heightPositive)
    have primaryHeight : (4 / 3 : ℝ) * |z.im| ≤ ρ := by
      rw [absoluteHeight, show ρ = 6 / rateAt from rfl, le_div_iff₀ ratePositive]
      have h := (lt_div_iff₀ ratePositive).mp (lt_of_not_ge high)
      nlinarith only [h, Real.pi_lt_four]
    have goodHeight : |w.im| ≤ ρ := by
      change |(atHeight sign u a).im| ≤ 6 / rateAt
      rw [abs_atHeight_im, abs_of_pos (show 0 < a from aPositive)]
      exact aBound.le.trans (div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) ratePositive.le)
    have oldRoom : w ∈ (G.room sign j).domain :=
      Hilbert16.Separation.good_height_mem_band (G.room sign j) roomLate
    have errorAtGood := background w ρ (atHeight_re sign u a) oldRoom primaryHeight goodHeight windowReady
    have displaced := initialBand_good_height_le_of_background_difference G H estimates determination widthLarge
      sign j pathLate oldLate newLate angle rate reference oldError newError pathError freeLog
      rateOne Knonneg (B := L * ρ ^ q) (by dsimp [ρ]; positivity) weighted
      (fun i _ _ => errorAtGood i)
    have budget := initialWindow_error_le_half_collar order
      (G.constant_positive.trans_le constantBound) anglePositive (rateOne j le_rfl) ready
    have originalWidth : θ / (C * rateAt ^ 2) ≤ (G.room sign j).collarWidth u := by
      calc
        _ ≤ θ / (G.constant * rateAt ^ 2) :=
          div_le_div_of_nonneg_left anglePositive.le (mul_pos G.constant_positive (pow_pos ratePositive _))
            (mul_le_mul_of_nonneg_right constantBound (sq_nonneg _))
        _ ≤ G.epsilon j / (G.constant * rateAt ^ 2) :=
          div_le_div_of_nonneg_right angleBound (mul_nonneg G.constant_positive.le (sq_nonneg _))
        _ ≤ _ := G.collar_width_lower sign j u roomLate
    have half : θ / (2 * (C * rateAt ^ 2)) ≤ (G.room sign j).collarWidth u / 2 := by
      rw [show θ / (2 * (C * rateAt ^ 2)) = θ / (C * rateAt ^ 2) / 2 by rw [div_div, mul_comm 2]]
      exact div_le_div_of_nonneg_right originalWidth (by norm_num)
    have halfBudget : 2 * (1 + Real.exp 1 * K) ^ m * (L * ρ ^ q) ≤ (G.room sign j).collarWidth u / 2 := by
      simpa only [ρ, rateAt, mul_assoc] using budget.trans half
    have goodBound : (H.room sign j).good u ≤ a + (G.room sign j).collarWidth u / 2 :=
      displaced.trans (add_le_add_right halfBudget a)
    change (H.room sign j).good u - (H.room sign j).collarWidth u < signedHeight sign z
    linarith only [goodBound, widths, upperHalf]

#print axioms initialBand_upper_half_above_new_entry

end Hilbert16.FramePolynomial.ChartRoomAssembly
