import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
/-! # Actual prepared physical charts on every numerator stratum -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {a m : ℕ} {g : PolyFamily_w (a + 1)}

abbrev poleBandDataCount_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F) (m : ℕ) : ℕ :=
  Fintype.card (RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) +
    (max f.totalDegree g.totalDegree + 1 + (F.degree j.val + (F.degree j.val + (3 + m))))

def poleBandJointData_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ) :
    Fin (poleBandDataCount_w f F j m) → Space (a + 1) → ℝ :=
  jointRadiusData (poleBandDisplacement_w F j i) (poleBandCoefficients_w f F j i)
    (poleBandExtraData_w f F j i earlier)

theorem poleBandJointData_definable_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ k, GloballySubanalyticOn (F.base j.val) (earlier k))
    (k : Fin (poleBandDataCount_w f F j m)) :
    GloballySubanalyticOn (F.base j.val) (poleBandJointData_w f F j i earlier k) :=
  jointRadiusData_definable _ _ _ (poleBandDisplacement_re_definable_w F j i)
    (poleBandDisplacement_im_definable_w F j i) (poleBandCoefficients_definable_w f F j i)
      (poleBandExtraData_definable_w f F j i earlier hearlier) k

/-- A signed pole band carries all numerator zero patterns, the complete
radius list, pole directions, centers, derivatives and earlier time data.
Source: 09-subdivision.tex:174–204. -/
structure PreparedPoleBand_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ) where
  strata : RegularCoefficientStrata (F.base j.val) (poleBandCoefficients_w f F j i)
  preparation : StratifiedPreparation strata (poleBandJointData_w f F j i earlier)

theorem preparedPoleBand_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ k, GloballySubanalyticOn (F.base j.val) (earlier k)) :
    Nonempty (PreparedPoleBand_w f F j i earlier) := by
  obtain ⟨S⟩ := regularPoleBandCoefficientStrata_w f F j i
  obtain ⟨E⟩ := stratifiedPreparation S (poleBandJointData_w f F j i earlier)
    (poleBandJointData_definable_w f F j i earlier hearlier)
  exact ⟨⟨S, E⟩⟩

variable {d : ℕ} {A : PolynomialFieldFamily d a}

end Hilbert16.ScalarSubdivision
