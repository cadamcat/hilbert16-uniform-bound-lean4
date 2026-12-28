import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.WeightedBandBase
import Hilbert16.RegularSubdivision.WSplit.WeightedBandData
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.ReclockedRationalData
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Fixed half-planes of the scaled poles

Proof sketch:
1. `(weightedPole E c α k v).im = stateSign i.2 * (F.pole j k w).im / s` with
   `w = previousClockBase … v ∈ F.base j` (`preparedCell_subset_band`), `s = weightScale α v > 0`,
   because the band center is real (`poleBandDisplacement`, `Complex.div_ofReal_im`).
2. From `G0.real_iff` / `G0.upper_iff` at the points `w`, the imaginary part of `F.pole j k` is
   identically zero, identically positive or identically negative on `F.base j`; multiplying by the
   constant `stateSign i.2 = ±1` and dividing by `s > 0` keeps the trichotomy (`HasConstantSign`).
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (HasConstantSign)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

private theorem weightedPole_im (E : PreparedPoleBand f F j i earlier)
    (c : OpenStratifiedClockCell E.preparation) (α : ℚ) (k : Fin (F.degree j.val))
    (v : Space (a + 1)) :
    (weightedPole E c α k v).im =
      stateSign i.2 *
        (F.pole j.val k
          (previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v)).im /
        weightScale α v := by
  dsimp only [weightedPole]
  rw [Complex.div_ofReal_im]
  dsimp only [poleBandDisplacement]
  simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero]

/-- The scaled poles stay in fixed half-planes on the base points of the cell. -/
theorem weightedPole_im_sign (E : PreparedPoleBand f F j i earlier)
    (c : OpenStratifiedClockCell E.preparation) (α : ℚ)
    (G0 : FixedPoleHalfplanes (F.base j.val) (F.pole j.val)) (k : Fin (F.degree j.val)) :
    HasConstantSign (fun v => (weightedPole E c α k v).im) (preparedCellBase E c) := by
  classical
  by_cases hreal : k ∈ G0.realIndices
  · right; left
    intro v hv
    dsimp only
    rw [weightedPole_im]
    have hw : previousClockBase (E.preparation.prepared c.val).center
        (E.preparation.prepared c.val).side v ∈ F.base j.val :=
      preparedCell_subset_band E c hv.1
    have hzero : (F.pole j.val k (previousClockBase (E.preparation.prepared c.val).center
        (E.preparation.prepared c.val).side v)).im = 0 :=
      (G0.real_iff _ hw k).mp hreal
    rw [hzero, mul_zero, zero_div]
  · by_cases hupper : k ∈ G0.upperIndices
    · rcases stateSign_sign i.2 with hsign | hsign
      · right; right
        intro v hv
        dsimp only
        rw [weightedPole_im]
        have hw : previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v ∈ F.base j.val :=
          preparedCell_subset_band E c hv.1
        have hpos : 0 < (F.pole j.val k (previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v)).im :=
          (G0.upper_iff _ hw k).mp hupper
        have hs : 0 < weightScale α v := Real.rpow_pos_of_pos hv.2 _
        have hnum : 0 < stateSign i.2 * (F.pole j.val k (previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v)).im := by
          rw [hsign]
          linarith
        exact div_pos hnum hs
      · left
        intro v hv
        dsimp only
        rw [weightedPole_im]
        have hw : previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v ∈ F.base j.val :=
          preparedCell_subset_band E c hv.1
        have hpos : 0 < (F.pole j.val k (previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v)).im :=
          (G0.upper_iff _ hw k).mp hupper
        have hs : 0 < weightScale α v := Real.rpow_pos_of_pos hv.2 _
        have hnum : stateSign i.2 * (F.pole j.val k (previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v)).im < 0 := by
          rw [hsign]
          linarith
        exact div_neg_of_neg_of_pos hnum hs
    · rcases stateSign_sign i.2 with hsign | hsign
      · left
        intro v hv
        dsimp only
        rw [weightedPole_im]
        have hw : previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v ∈ F.base j.val :=
          preparedCell_subset_band E c hv.1
        have hne : (F.pole j.val k (previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v)).im ≠ 0 :=
          fun h => hreal ((G0.real_iff _ hw k).mpr h)
        have hnotpos : ¬ 0 < (F.pole j.val k (previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v)).im :=
          fun h => hupper ((G0.upper_iff _ hw k).mpr h)
        have hneg : (F.pole j.val k (previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v)).im < 0 :=
          lt_of_le_of_ne (not_lt.mp hnotpos) hne
        have hs : 0 < weightScale α v := Real.rpow_pos_of_pos hv.2 _
        have hnum : stateSign i.2 * (F.pole j.val k (previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v)).im < 0 := by
          rw [hsign]
          linarith
        exact div_neg_of_neg_of_pos hnum hs
      · right; right
        intro v hv
        dsimp only
        rw [weightedPole_im]
        have hw : previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v ∈ F.base j.val :=
          preparedCell_subset_band E c hv.1
        have hne : (F.pole j.val k (previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v)).im ≠ 0 :=
          fun h => hreal ((G0.real_iff _ hw k).mpr h)
        have hnotpos : ¬ 0 < (F.pole j.val k (previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v)).im :=
          fun h => hupper ((G0.upper_iff _ hw k).mpr h)
        have hneg : (F.pole j.val k (previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v)).im < 0 :=
          lt_of_le_of_ne (not_lt.mp hnotpos) hne
        have hs : 0 < weightScale α v := Real.rpow_pos_of_pos hv.2 _
        have hnum : 0 < stateSign i.2 * (F.pole j.val k (previousClockBase (E.preparation.prepared c.val).center
            (E.preparation.prepared c.val).side v)).im := by
          rw [hsign]
          linarith
        exact div_pos hnum hs

end Hilbert16.ResonantRedo
