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
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleRatioProfiles
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedPoleDirections
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Exact prepared coordinates of normalized pole directions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube PreparedFamily)

variable {a m : ℕ} {f g : PolyFamily_w (a + 1)}
    {F : RegularPolynomialFactorizations_w g} {j : OpenPoleBand_w F}
    {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def poleBandDirectionSlot_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F) (m : ℕ)
    (k : Fin (F.degree j.val)) (imaginary : Bool) : Fin (poleBandDataCount_w f F j m) :=
  Fin.natAdd (Fintype.card (RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)))
    (Fin.natAdd (max f.totalDegree g.totalDegree + 1)
      (if imaginary then Fin.natAdd (F.degree j.val) (Fin.castAdd (3 + m) k)
        else Fin.castAdd (F.degree j.val + (3 + m)) k))

theorem poleBandJointData_direction_w (k : Fin (F.degree j.val)) (imaginary : Bool)
    (v : Space (a + 1)) :
    poleBandJointData_w f F j i earlier (poleBandDirectionSlot_w f F j m k imaginary) v =
      poleDirectionCoordinate (poleBandDisplacement_w F j i k v) imaginary := by
  cases imaginary <;>
    simp only [poleBandJointData_w, jointRadiusData, poleBandDirectionSlot_w, Bool.false_eq_true,
      ↓reduceIte, Fin.append_right, poleBandExtraData_w, Fin.append_left,
      poleDirectionCoordinate, poleDirection, Complex.div_ofReal_re, Complex.div_ofReal_im]

variable {d : ℕ} {A : PolynomialFieldFamily d a}

/-- Both normalized direction coordinates retain their exact signed
prepared monomial and positive unit, including at a zero displacement.
Source: 09-subdivision.tex:69–76,180–194,213–242. -/
theorem PreparedPoleBand_w.direction_representation (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (k : Fin (F.degree j.val)) (imaginary : Bool) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val)) :
    let Q := E.preparation.prepared c.val
    let p := fun l => x (Fin.castAdd 2 l)
    let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
    let slot := poleBandDirectionSlot_w f F j m k imaginary
    poleDirectionCoordinate (poleBandDisplacement_w F j i k (clockBasePoint P x)) imaginary =
      Q.coefficient slot p * Real.rpow τ (Q.exponent slot : ℝ) *
        Q.unit slot (preparationArguments Q p τ) := by
  have h := preparedClockPiece_representation P (E.preparation.definableCell c.val)
    c.property (E.preparation.prepared c.val) (poleBandDirectionSlot_w f F j m k imaginary) x hx
  rw [poleBandJointData_direction_w] at h
  exact h

/-- One constant bounds all pure direction coordinates across every
prepared cell. No active-pole assumption or division by a pole is needed.
Source: 09-subdivision.tex:69–76,180–194. -/
theorem PreparedPoleBand_w.direction_pure_bound (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation)
      (k : Fin (F.degree j.val)) (imaginary : Bool) x,
      x ∈ preparedClockRegion P (E.preparation.cell c.val) →
      let Q := E.preparation.prepared c.val
      let p := fun l => x (Fin.castAdd 2 l)
      let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
      let slot := poleBandDirectionSlot_w f F j m k imaginary
      |Q.coefficient slot p * Real.rpow τ (Q.exponent slot : ℝ)| ≤ K := by
  classical
  choose K hK hb using (fun c => PreparedFamily.unit_bounds (E.preparation.prepared c))
  let M := 1 + ∑ c, K c
  have hnonneg (c : Fin E.preparation.count) : 0 ≤ K c := zero_le_one.trans (hK c)
  have hsum : 0 ≤ ∑ c, K c := Finset.sum_nonneg (fun c _ => hnonneg c)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hKM (c : Fin E.preparation.count) : K c ≤ M := by
    have h := Finset.single_le_sum (fun c _ => hnonneg c) (Finset.mem_univ c)
    dsimp [M]
    linarith
  refine ⟨M, hM, fun c k imaginary x hx => ?_⟩
  let Q := E.preparation.prepared c.val
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
  let Y := preparationArguments Q p τ
  have hY : Y ∈ argumentCube Q.argumentCount :=
    preparedClockPiece_bounded_arguments P (E.preparation.definableCell c.val) c.property Q x hx
  have h := pure_bound_of_unit (zero_lt_one.trans_le (hK c.val))
    (hb c.val (poleBandDirectionSlot_w f F j m k imaginary) Y hY).1
    (E.direction_representation P c k imaginary x hx)
  exact (h.trans (mul_le_of_le_one_right (zero_lt_one.trans_le (hK c.val)).le
    (poleDirectionCoordinate_bound _ imaginary))).trans (hKM c.val)

#print axioms poleBandJointData_direction_w
#print axioms PreparedPoleBand_w.direction_representation
#print axioms PreparedPoleBand_w.direction_pure_bound

end Hilbert16.ScalarSubdivision
