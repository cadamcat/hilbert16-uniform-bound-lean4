import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.WeightedBandBase
import Hilbert16.RegularSubdivision.WSplit.WeightedBandData
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ReclockedRationalData
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ResonantWeighting
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Exact factorization of the weighted band denominator

Proof sketch:
1. Let `D` be the weighted denominator at `v` and `w = previousClockBase … v ∈ F.base j`
   (`preparedCell_subset_band E c hv.1`). `weightedBandDenominator_map` (WeightedBandData.lean)
   gives `D.map ofRealHom = C κ * ∏ k, (X - C (weightedPole E c α k v))` with
   `κ = s * (lc * stateSign i.2 ^ deg) * s ^ deg`, `s = weightScale α v > 0`
   (`Real.rpow_pos_of_pos hv.2`), `lc = (fiberPolynomial g w).leadingCoeff ≠ 0` (`F.nonzero`),
   `stateSign i.2 ≠ 0` (`stateSign_sign`); so `κ ≠ 0`.
2. `leadingCoeff_of_map_eq` (WeightedBandData.lean) gives `(D.leadingCoeff : ℂ) = κ` and
   `D.natDegree = deg`; rewrite the product formula with it.
3. `D ≠ 0`: otherwise `D.map = 0`, but `C κ * monic product ≠ 0`.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The weighted denominator of a prepared pole-band cell is nonzero, has the
band degree, and splits over the scaled poles. Source: 09-subdivision.tex:600–624. -/
theorem weightedBandDenominator_factor (P : ScalarIdentityPiece A)
    (hR : RationalPieceFormula P f g) (hD : RationalPieceDenominator P g)
    (E : PreparedPoleBand f F j i earlier) (c : OpenStratifiedClockCell E.preparation) (α : ℚ)
    {v : Space (a + 1)} (hv : v ∈ preparedCellBase E c) :
    (weightedBandRationalData P hR hD E c α).denominator v ≠ 0 ∧
      ((weightedBandRationalData P hR hD E c α).denominator v).natDegree = F.degree j.val ∧
      ((weightedBandRationalData P hR hD E c α).denominator v).map Complex.ofRealHom =
        Polynomial.C (((weightedBandRationalData P hR hD E c α).denominator v).leadingCoeff : ℂ) *
          ∏ k, (Polynomial.X - Polynomial.C (weightedPole E c α k v)) := by
  set D := (weightedBandRationalData P hR hD E c α).denominator v
  set w := previousClockBase (E.preparation.prepared c.val).center
    (E.preparation.prepared c.val).side v
  set s := weightScale α v
  set deg := F.degree j.val
  set lc := (fiberPolynomial g w).leadingCoeff
  set κ : ℝ := s * (lc * stateSign i.2 ^ deg) * s ^ deg

  have hs : 0 < s := Real.rpow_pos_of_pos hv.2 _
  have hw : w ∈ F.base j.val := preparedCell_subset_band E c hv.1
  have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (F.nonzero j.val w hw)
  have hsign : stateSign i.2 ≠ 0 := by
    rcases stateSign_sign i.2 with h | h <;> rw [h] <;> norm_num
  have hsign_pow : stateSign i.2 ^ deg ≠ 0 := pow_ne_zero _ hsign
  have hs_pow : s ^ deg ≠ 0 := pow_ne_zero _ hs.ne'
  have hκ_real : κ ≠ 0 := mul_ne_zero (mul_ne_zero hs.ne' (mul_ne_zero hlc hsign_pow)) hs_pow
  have hκ : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ_real

  have hmap : D.map Complex.ofRealHom =
      Polynomial.C (κ : ℂ) * ∏ k, (Polynomial.X - Polynomial.C (weightedPole E c α k v)) :=
    weightedBandDenominator_map P hR hD E c α hv

  obtain ⟨hlc_eq, hdeg_eq⟩ := leadingCoeff_of_map_eq hκ hmap

  have hD_ne : D ≠ 0 := by
    intro h0
    have : (D.leadingCoeff : ℂ) = 0 := by simp [h0]
    rw [hlc_eq] at this
    exact hκ this

  have hmap_final : D.map Complex.ofRealHom =
      Polynomial.C (D.leadingCoeff : ℂ) * ∏ k, (Polynomial.X - Polynomial.C (weightedPole E c α k v)) := by
    rw [hlc_eq]
    exact hmap

  exact ⟨hD_ne, hdeg_eq, hmap_final⟩

end Hilbert16.ResonantRedo
