import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleRatioProfiles
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Exact prepared coordinates of normalized pole directions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube PreparedFamily)

theorem poleDirection_norm_le (pole : ℂ) : ‖poleDirection pole‖ ≤ 1 := by
  by_cases hp : pole = 0
  · simp [hp, poleDirection]
  · exact (poleDirection_norm hp).le

def poleDirectionCoordinate (pole : ℂ) (imaginary : Bool) : ℝ :=
  if imaginary then (poleDirection pole).im else (poleDirection pole).re

theorem poleDirectionCoordinate_bound (pole : ℂ) (imaginary : Bool) :
    |poleDirectionCoordinate pole imaginary| ≤ 1 := by
  cases imaginary
  · exact (Complex.abs_re_le_norm _).trans (poleDirection_norm_le pole)
  · exact (Complex.abs_im_le_norm _).trans (poleDirection_norm_le pole)

/-- A signed pure representative of a bounded datum is bounded by its
positive unit's reciprocal comparison constant. -/
theorem pure_bound_of_unit {X f U K : ℝ} (hK : 0 < K) (hU : K⁻¹ ≤ U)
    (hrep : f = X * U) : |X| ≤ K * |f| := by
  have hUpos : 0 < U := (inv_pos.mpr hK).trans_le hU
  have hinv : U⁻¹ ≤ K := (inv_le_comm₀ hUpos hK).mpr hU
  have heq : X = f * U⁻¹ := by rw [hrep, mul_inv_cancel_right₀ (ne_of_gt hUpos)]
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hUpos), mul_comm K]
  exact mul_le_mul_of_nonneg_left hinv (abs_nonneg f)

variable {a m : ℕ} {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    {F : RegularPolynomialFactorizations g} {j : OpenPoleBand F}
    {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def poleBandDirectionSlot (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F) (m : ℕ)
    (k : Fin (F.degree j.val)) (imaginary : Bool) : Fin (poleBandDataCount f F j m) :=
  Fin.natAdd (Fintype.card (RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)))
    (Fin.natAdd (max f.totalDegree g.totalDegree + 1)
      (if imaginary then Fin.natAdd (F.degree j.val) (Fin.castAdd (3 + m) k)
        else Fin.castAdd (F.degree j.val + (3 + m)) k))

theorem poleBandJointData_direction (k : Fin (F.degree j.val)) (imaginary : Bool)
    (v : Space (a + 1)) :
    poleBandJointData f F j i earlier (poleBandDirectionSlot f F j m k imaginary) v =
      poleDirectionCoordinate (poleBandDisplacement F j i k v) imaginary := by
  cases imaginary <;>
    simp only [poleBandJointData, jointRadiusData, poleBandDirectionSlot, Bool.false_eq_true,
      ↓reduceIte, Fin.append_right, poleBandExtraData, Fin.append_left,
      poleDirectionCoordinate, poleDirection, Complex.div_ofReal_re, Complex.div_ofReal_im]

variable {d : ℕ} {A : PolynomialFieldFamily d a}

/-- Both normalized direction coordinates retain their exact signed
prepared monomial and positive unit, including at a zero displacement.
Source: 09-subdivision.tex:69–76,180–194,213–242. -/
theorem PreparedPoleBand.direction_representation (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (k : Fin (F.degree j.val)) (imaginary : Bool) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val)) :
    let Q := E.preparation.prepared c.val
    let p := fun l => x (Fin.castAdd 2 l)
    let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
    let slot := poleBandDirectionSlot f F j m k imaginary
    poleDirectionCoordinate (poleBandDisplacement F j i k (clockBasePoint P x)) imaginary =
      Q.coefficient slot p * Real.rpow τ (Q.exponent slot : ℝ) *
        Q.unit slot (preparationArguments Q p τ) := by
  have h := preparedClockPiece_representation P (E.preparation.definableCell c.val)
    c.property (E.preparation.prepared c.val) (poleBandDirectionSlot f F j m k imaginary) x hx
  rw [poleBandJointData_direction] at h
  exact h

/-- One constant bounds all pure direction coordinates across every
prepared cell. No active-pole assumption or division by a pole is needed.
Source: 09-subdivision.tex:69–76,180–194. -/
theorem PreparedPoleBand.direction_pure_bound (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation)
      (k : Fin (F.degree j.val)) (imaginary : Bool) x,
      x ∈ preparedClockRegion P (E.preparation.cell c.val) →
      let Q := E.preparation.prepared c.val
      let p := fun l => x (Fin.castAdd 2 l)
      let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
      let slot := poleBandDirectionSlot f F j m k imaginary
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
    (hb c.val (poleBandDirectionSlot f F j m k imaginary) Y hY).1
    (E.direction_representation P c k imaginary x hx)
  exact (h.trans (mul_le_of_le_one_right (zero_lt_one.trans_le (hK c.val)).le
    (poleDirectionCoordinate_bound _ imaginary))).trans (hKM c.val)

#print axioms poleDirectionCoordinate_bound
#print axioms pure_bound_of_unit
#print axioms poleBandJointData_direction
#print axioms PreparedPoleBand.direction_representation
#print axioms PreparedPoleBand.direction_pure_bound

end Hilbert16.ScalarSubdivision
