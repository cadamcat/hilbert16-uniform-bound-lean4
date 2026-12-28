import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleRatioProfiles
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedPoleRadii
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Rational profiles in actual prepared physical pole charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily)

def preparationArguments {a N : ℕ} {C : Set (Space (a + 1))}
    {data : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C data)
    (p : Space a) (τ : ℝ) : Space Q.argumentCount :=
  fun k => Q.argumentCoefficient k p * Real.rpow τ (Q.argumentExponent k : ℝ)

variable {a m : ℕ} {g f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    {F : RegularPolynomialFactorizations g} {j : OpenPoleBand F}
    {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def poleBandCoefficientSlot (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F) (m : ℕ)
    (l : Fin (max f.totalDegree g.totalDegree + 1)) : Fin (poleBandDataCount f F j m) :=
  Fin.natAdd (Fintype.card (RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)))
    (Fin.castAdd (F.degree j.val + (F.degree j.val + (3 + m))) l)

theorem poleBandJointData_coefficient (l : Fin (max f.totalDegree g.totalDegree + 1))
    (v : Space (a + 1)) :
    poleBandJointData f F j i earlier (poleBandCoefficientSlot f F j m l) v =
      poleBandCoefficients f F j i l v := by
  simp only [poleBandJointData, jointRadiusData, poleBandCoefficientSlot,
    Fin.append_right, poleBandExtraData, Fin.append_left]

def PreparedPoleBand.poleProfiles (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count) (large : Fin (F.degree j.val) → Bool) : ScalarProfiles a :=
  Hilbert16.ScalarSubdivision.poleProfiles
    (fun k => (E.preparation.prepared c).coefficient (poleBandRadiusSlot f F j m (Sum.inl k)))
    (fun k => (E.preparation.prepared c).exponent (poleBandRadiusSlot f F j m (Sum.inl k))) large

def PreparedPoleBand.numeratorProfiles (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1)) : ScalarProfiles a :=
  Hilbert16.ScalarSubdivision.numeratorProfiles
    (fun l => (E.preparation.prepared c).coefficient (poleBandCoefficientSlot f F j m l))
    (fun l => (E.preparation.prepared c).exponent (poleBandCoefficientSlot f F j m l)) r

variable {d : ℕ} {A : PolynomialFieldFamily d a}

theorem PreparedPoleBand.coefficient_representation (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (l : Fin (max f.totalDegree g.totalDegree + 1)) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val)) :
    let Q := E.preparation.prepared c.val
    let p := fun k => x (Fin.castAdd 2 k)
    let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
    poleBandCoefficients f F j i l (clockBasePoint P x) =
      Q.coefficient (poleBandCoefficientSlot f F j m l) p *
        Real.rpow τ (Q.exponent (poleBandCoefficientSlot f F j m l) : ℝ) *
        Q.unit (poleBandCoefficientSlot f F j m l) (preparationArguments Q p τ) := by
  have h := preparedClockPiece_representation P (E.preparation.definableCell c.val)
    c.property (E.preparation.prepared c.val) (poleBandCoefficientSlot f F j m l) x hx
  rw [poleBandJointData_coefficient] at h
  exact h

theorem PreparedPoleBand.pole_radius_representation (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (k : Fin (F.degree j.val)) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val)) :
    let Q := E.preparation.prepared c.val
    let p := fun l => x (Fin.castAdd 2 l)
    let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
    ‖poleBandDisplacement F j i k (clockBasePoint P x)‖ =
      Q.coefficient (poleBandRadiusSlot f F j m (Sum.inl k)) p *
        Real.rpow τ (Q.exponent (poleBandRadiusSlot f F j m (Sum.inl k)) : ℝ) *
        Q.unit (poleBandRadiusSlot f F j m (Sum.inl k)) (preparationArguments Q p τ) := by
  have h := preparedClockPiece_representation P (E.preparation.definableCell c.val)
    c.property (E.preparation.prepared c.val) (poleBandRadiusSlot f F j m (Sum.inl k)) x hx
  rw [poleBandJointData_radius] at h
  exact h

/-- These are the actual physical numerator ratios, expressed through
the current clock and state and positive prepared unit quotients.
No nonleading coefficient is required to be active.
Source: 09-subdivision.tex:213–254. -/
theorem PreparedPoleBand.numerator_profile_identity (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val))
    (k : Fin (E.numeratorProfiles c.val r).count) :
    let Q := E.preparation.prepared c.val
    let p := fun l => x (Fin.castAdd 2 l)
    let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
    let Y := preparationArguments Q p τ
    numeratorRatio (fun l => poleBandCoefficients f F j i l (clockBasePoint P x))
        r (nonleadingIndex r k) (P.coordinate x).2 =
      (E.numeratorProfiles c.val r).value p τ (P.coordinate x).2 k *
        (Q.unit (poleBandCoefficientSlot f F j m (nonleadingIndex r k)) Y /
          Q.unit (poleBandCoefficientSlot f F j m r) Y) := by
  dsimp only
  have hc := fun l => E.coefficient_representation P c l x hx
  conv_lhs => arg 1; ext l; rw [hc l]
  exact numeratorProfiles_ratio _ _ r _ _
    ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)).positive_clock x hx) k

/-- The physical extraction ratio is a nonconstant pure profile times
the exact normalized direction and strong unit. Zero displacement is
allowed precisely on the large-state branch.
Source: 09-subdivision.tex:213–254. -/
theorem PreparedPoleBand.pole_profile_identity (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (large : Fin (F.degree j.val) → Bool) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val))
    (k : Fin (F.degree j.val))
    (hp : large k = false → poleBandDisplacement F j i k (clockBasePoint P x) ≠ 0) :
    let Q := E.preparation.prepared c.val
    let p := fun l => x (Fin.castAdd 2 l)
    let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
    let Y := preparationArguments Q p τ
    let pole := poleBandDisplacement F j i k (clockBasePoint P x)
    poleRatio pole (large k) ((P.coordinate x).2 : ℂ) =
      poleProfileUnit pole (Q.unit (poleBandRadiusSlot f F j m (Sum.inl k)) Y) (large k) *
        ((E.poleProfiles c.val large).value p τ (P.coordinate x).2 k : ℂ) := by
  dsimp only
  simp only [PreparedPoleBand.poleProfiles, poleProfiles_value]
  exact poleRatio_prepared _ _ _ _ _
    ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)).positive_clock x hx) _ hp
    (E.pole_radius_representation P c k x hx)

#print axioms PreparedPoleBand.coefficient_representation
#print axioms PreparedPoleBand.numerator_profile_identity
#print axioms PreparedPoleBand.pole_profile_identity

end Hilbert16.ScalarSubdivision
