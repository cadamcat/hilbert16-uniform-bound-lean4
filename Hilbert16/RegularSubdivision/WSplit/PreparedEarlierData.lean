import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleExtraction
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedRatioProfiles
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedEarlierData
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Exact retained earlier data in prepared scalar clock charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {a m : ℕ} {g : PolyFamily_w (a + 1)}

def poleBandEarlierSlot_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F) (m : ℕ)
    (k : Fin m) : Fin (poleBandDataCount_w f F j m) :=
  Fin.natAdd (Fintype.card (RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)))
    (Fin.natAdd (max f.totalDegree g.totalDegree + 1)
      (Fin.natAdd (F.degree j.val) (Fin.natAdd (F.degree j.val) (Fin.natAdd 3 k))))

theorem poleBandJointData_earlier_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (k : Fin m) (v : Space (a + 1)) :
    poleBandJointData_w f F j i earlier (poleBandEarlierSlot_w f F j m k) v = earlier k v := by
  simp only [poleBandJointData_w, jointRadiusData, poleBandEarlierSlot_w, poleBandExtraData_w, Fin.append_right]

variable {d : ℕ} {A : PolynomialFieldFamily d a}
    {f : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- Every retained earlier datum, in particular an old physical clock
or a finite denominator-prefactor family, has the same exact new-clock
preparation as the numerator and pole data.
Source: 09-subdivision.tex:78–105,180–204. -/
theorem PreparedPoleBand_w.earlier_representation (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (k : Fin m) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val)) :
    let Q := E.preparation.prepared c.val
    let p := fun l => x (Fin.castAdd 2 l)
    let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
    let slot := poleBandEarlierSlot_w f F j m k
    earlier k (clockBasePoint P x) =
      Q.coefficient slot p * Real.rpow τ (Q.exponent slot : ℝ) *
        Q.unit slot (preparationArguments Q p τ) := by
  have h := preparedClockPiece_representation P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val) (poleBandEarlierSlot_w f F j m k) x hx
  rw [poleBandJointData_earlier_w] at h
  exact h

#print axioms poleBandJointData_earlier_w
#print axioms PreparedPoleBand_w.earlier_representation

end Hilbert16.ScalarSubdivision
