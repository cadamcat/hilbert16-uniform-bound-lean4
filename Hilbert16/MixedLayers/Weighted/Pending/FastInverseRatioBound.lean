import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.PoleDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fastPoleRatio_corrections_small_of_slot_small
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (E : FlagChartExtension D)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hy : ∀ t, ‖y.1 t‖ < 2 * κ.slot) :
    ‖∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t‖ ≤ 1 / 4 ∧
      ‖∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t‖ ≤ 1 / 4 := by
  classical
  let Q := fastPoleRatio g E
  let T : ℝ := ∑ s : FastSlotIndex g,
    (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)
  have hT : 0 ≤ T := by
    dsimp [T]
    positivity
  have hslotT : κ.slot * T ≤ 1 / 8 := by
    calc
      κ.slot * T ≤ κ.slot * (1 + T) := by
        exact mul_le_mul_of_nonneg_left (by linarith) κ.slot_pos.le
      _ ≤ 1 / 8 := κ.slot_small
  have hsum_one :
      (∑ t : Fin (Fintype.card (FastSlotIndex g)),
        ‖Q.numerator t y.2‖) =
        ∑ s : FastSlotIndex g, ‖fastThetaCoeff g 1 s.1‖ := by
    simpa [Q, fastPoleRatio] using
      ((fastSlotEquiv g).symm.sum_comp
        (fun s : FastSlotIndex g => ‖fastThetaCoeff g 1 s.1‖))
  have hsum_zero :
      (∑ t : Fin (Fintype.card (FastSlotIndex g)),
        ‖Q.denominator t y.2‖) =
        ∑ s : FastSlotIndex g, ‖fastThetaCoeff g 0 s.1‖ := by
    simpa [Q, fastPoleRatio, otherMixedClock] using
      ((fastSlotEquiv g).symm.sum_comp
        (fun s : FastSlotIndex g => ‖fastThetaCoeff g 0 s.1‖))
  have hcoeff_one :
      (∑ t : Fin (Fintype.card (FastSlotIndex g)), ‖Q.numerator t y.2‖) ≤ T := by
    rw [hsum_one]
    dsimp [T]
    exact Finset.sum_le_sum fun s _ => le_add_of_nonneg_right (norm_nonneg _)
  have hcoeff_zero :
      (∑ t : Fin (Fintype.card (FastSlotIndex g)), ‖Q.denominator t y.2‖) ≤ T := by
    rw [hsum_zero]
    dsimp [T]
    exact Finset.sum_le_sum fun s _ => le_add_of_nonneg_left (norm_nonneg _)
  have hbound (c : Fin 2) (f : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
      (hf : ∀ t, ‖f t‖ ≤ 2 * κ.slot)
      (hcoeff : (∑ t, ‖(if c = 1 then Q.numerator t y.2 else Q.denominator t y.2)‖) ≤ T) :
      ‖∑ t, (if c = 1 then Q.numerator t y.2 else Q.denominator t y.2) * f t‖ ≤ 1 / 4 := by
    calc
      ‖∑ t, (if c = 1 then Q.numerator t y.2 else Q.denominator t y.2) * f t‖ ≤
          ∑ t, ‖(if c = 1 then Q.numerator t y.2 else Q.denominator t y.2) * f t‖ :=
        norm_sum_le _ _
      _ = ∑ t, ‖(if c = 1 then Q.numerator t y.2 else Q.denominator t y.2)‖ * ‖f t‖ := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [norm_mul]
      _ ≤ ∑ t, ‖(if c = 1 then Q.numerator t y.2 else Q.denominator t y.2)‖ * (2 * κ.slot) :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (hf t) (norm_nonneg _)
      _ = (2 * κ.slot) * ∑ t,
          ‖(if c = 1 then Q.numerator t y.2 else Q.denominator t y.2)‖ := by
        rw [← Finset.sum_mul]
        ring
      _ ≤ (2 * κ.slot) * T :=
        mul_le_mul_of_nonneg_left hcoeff (mul_nonneg (by norm_num) κ.slot_pos.le)
      _ ≤ 1 / 4 := by
        nlinarith [hslotT]
  have hy_le : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot := fun t => (hy t).le
  constructor
  · simpa [Q] using hbound 1 y.1 hy_le (by simpa using hcoeff_one)
  · simpa [Q, otherMixedClock] using hbound 0 y.1 hy_le (by simpa using hcoeff_zero)

/- Proof sketch. `RationalPoleRatio.value y = unit · (1 + Σ num·y) / (y_inv · (1 + Σ den·y))` (`Weighted/PoleDefs.lean`), so in a field
`value⁻¹ = y_inv · (1 + Σ den·y) / (unit · (1 + Σ num·y))` (`inv_div`). With `‖y t‖ < 2 κ.slot` (`fastPoleRatio_corrections_small`
gives both correction sums `≤ 1/4`), `‖y_inv‖ < 2 κ.slot`, `‖unit‖ > 2048 κ.cutoff > 0`:
`‖value⁻¹‖ ≤ 2 κ.slot · (5/4) / (2048 κ.cutoff · (3/4))`. Take `H` that constant. -/
/-- On the slot polydisc of twice the slot radius, where the ratio unit clears its floor, the inverse retained ratio is
bounded. Source: `08-mixed.tex:120–126,1170–1183`. -/
theorem fastPoleRatio_inv_le {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      (∀ t, ‖y.1 t‖ < 2 * κ.slot) → 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
        ‖((fastPoleRatio g (fastExtension D)).value y)⁻¹‖ ≤ H := by
  have hconst_nonneg :
      0 ≤ (2 * κ.slot * (5 / 4)) / (2048 * κ.cutoff * (3 / 4)) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) κ.slot_pos.le) (by norm_num)
    · exact mul_nonneg (mul_nonneg (by norm_num) κ.cutoff_pos.le) (by norm_num)
  refine ⟨(2 * κ.slot * (5 / 4)) / (2048 * κ.cutoff * (3 / 4)), hconst_nonneg, ?_⟩
  intro y hy hunit
  let Q := fastPoleRatio g (fastExtension D)
  let numCorr : ℂ := ∑ t, Q.numerator t y.2 * y.1 t
  let denCorr : ℂ := ∑ t, Q.denominator t y.2 * y.1 t
  obtain ⟨hnumCorr, hdenCorr⟩ :=
    fastPoleRatio_corrections_small_of_slot_small g Φ κ (fastExtension D) y hy
  have hnumLower : (3 : ℝ) / 4 ≤ ‖1 + numCorr‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (1 + numCorr)
    have heq : (1 : ℂ) - (1 + numCorr) = -numCorr := by ring
    rw [norm_one, heq, norm_neg] at h
    linarith
  have hdenUpper : ‖1 + denCorr‖ ≤ (5 : ℝ) / 4 := by
    have h := norm_add_le (1 : ℂ) denCorr
    rw [norm_one] at h
    linarith
  have hcut : 0 < (2048 : ℝ) * κ.cutoff := mul_pos (by norm_num) κ.cutoff_pos
  have hunitPos : 0 < ‖Q.unit y.2‖ := lt_trans hcut hunit
  have hnumPos : 0 < ‖1 + numCorr‖ := lt_of_lt_of_le (by norm_num) hnumLower
  have hdenomPos : 0 < ‖Q.unit y.2‖ * ‖1 + numCorr‖ := mul_pos hunitPos hnumPos
  have hfloorPos : 0 < (2048 * κ.cutoff) * (3 / 4 : ℝ) := by positivity
  have hdenomLower :
      (2048 * κ.cutoff) * (3 / 4 : ℝ) ≤ ‖Q.unit y.2‖ * ‖1 + numCorr‖ := by
    exact mul_le_mul (le_of_lt hunit) hnumLower (by norm_num) (norm_nonneg _)
  have htop : ‖y.1 Q.inverseSlot‖ * ‖1 + denCorr‖ ≤
      (2 * κ.slot) * (5 / 4 : ℝ) := by
    calc
      ‖y.1 Q.inverseSlot‖ * ‖1 + denCorr‖ ≤
          (2 * κ.slot) * ‖1 + denCorr‖ :=
        mul_le_mul_of_nonneg_right ((hy Q.inverseSlot).le) (norm_nonneg _)
      _ ≤ (2 * κ.slot) * (5 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hdenUpper
          (mul_nonneg (by norm_num) κ.slot_pos.le)
  have hcross :
      (‖y.1 Q.inverseSlot‖ * ‖1 + denCorr‖) * ((2048 * κ.cutoff) * (3 / 4 : ℝ)) ≤
        ((2 * κ.slot) * (5 / 4 : ℝ)) * (‖Q.unit y.2‖ * ‖1 + numCorr‖) := by
    calc
      _ ≤ ((2 * κ.slot) * (5 / 4 : ℝ)) * ((2048 * κ.cutoff) * (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right htop (le_of_lt hfloorPos)
      _ ≤ _ := mul_le_mul_of_nonneg_left hdenomLower
        (mul_nonneg (mul_nonneg (by norm_num) κ.slot_pos.le) (by norm_num))
  have hratio :
      (‖y.1 Q.inverseSlot‖ * ‖1 + denCorr‖) / (‖Q.unit y.2‖ * ‖1 + numCorr‖) ≤
        ((2 * κ.slot) * (5 / 4 : ℝ)) / ((2048 * κ.cutoff) * (3 / 4 : ℝ)) := by
    exact (div_le_div_iff₀ hdenomPos hfloorPos).2 hcross
  have hvalue : (Q.value y)⁻¹ =
      (y.1 Q.inverseSlot * (1 + denCorr)) / (Q.unit y.2 * (1 + numCorr)) := by
    dsimp [RationalPoleRatio.value, numCorr, denCorr]
    rw [inv_div]
  calc
    ‖((fastPoleRatio g (fastExtension D)).value y)⁻¹‖ =
        (‖y.1 Q.inverseSlot‖ * ‖1 + denCorr‖) / (‖Q.unit y.2‖ * ‖1 + numCorr‖) := by
      rw [hvalue]
      simp only [norm_div, norm_mul]
    _ ≤ ((2 * κ.slot) * (5 / 4 : ℝ)) / ((2048 * κ.cutoff) * (3 / 4 : ℝ)) := hratio
    _ = (2 * κ.slot * (5 / 4)) / (2048 * κ.cutoff * (3 / 4)) := by ring

end Hilbert16.MixedLayers
