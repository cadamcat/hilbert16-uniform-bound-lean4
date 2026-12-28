import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPoleRadii
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedRadiusCuts
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.PureStateScaling
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Actual comparable-scale state coordinates and exact scalar fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand.comparable_scale_ratio (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    {H : ℝ} (hH : 0 < H) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (x : Space (a + 2))
    (hx : x ∈ (comparableRadiusPiece _ (E.physicalRadiusFamily P c) H
      (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r)).region) :
    let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)
    let s := E.radiusScale c.val r (fun k => x (Fin.castAdd 2 k)) (T.coordinate x).1
    0 < s ∧ (2 * H)⁻¹ < (P.coordinate x).2 / s ∧ (P.coordinate x).2 / s < 2 * H := by
  have h := comparableRadiusRegion_ratio _ (E.physicalRadiusFamily P c) hH
    (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r) x hx (hpos x hx.1.1)
  simp only [PreparedPoleBand.physicalRadiusFamily, Equiv.symm_apply_apply] at h
  exact h

theorem PreparedPoleBand.comparable_scale_coefficient_definable (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation) (H : ℝ)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) :
    GloballySubanalyticOn
      (comparableRadiusPiece _ (E.physicalRadiusFamily P c) H
        (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r)).region
      (fun x => (E.preparation.prepared c.val).coefficient (poleBandRadiusSlot f F j m r)
        (fun k => x (Fin.castAdd 2 k))) := by
  apply scalarParameterFunction_definable _
    ((E.preparation.prepared c.val).coefficientDefinable (poleBandRadiusSlot f F j m r))
  intro x hx
  exact ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.1.2⟩

theorem PreparedPoleBand.comparable_scale_coefficient_nonzero (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    {H : ℝ} (hH : 0 < H) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (x : Space (a + 2))
    (hx : x ∈ (comparableRadiusPiece _ (E.physicalRadiusFamily P c) H
      (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r)).region) :
    (E.preparation.prepared c.val).coefficient (poleBandRadiusSlot f F j m r)
      (fun k => x (Fin.castAdd 2 k)) ≠ 0 := by
  have hs := (E.comparable_scale_ratio P c hH hpos r x hx).1
  intro hz
  simp only [PreparedPoleBand.radiusScale, hz, zero_mul] at hs
  exact lt_irrefl 0 hs

/-- The actual comparable chart keeps the positive prepared clock and
uses the state divided by the selected positive pure radius scale.
Source: 09-subdivision.tex:271–280. -/
def PreparedPoleBand.comparableScaledPiece (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    {H : ℝ} (hH : 0 < H) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) : ScalarIdentityPiece A :=
  pureStateScalingPiece
    (comparableRadiusPiece _ (E.physicalRadiusFamily P c) H
      (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r))
    ((E.preparation.prepared c.val).coefficient (poleBandRadiusSlot f F j m r))
    ((E.preparation.prepared c.val).exponent (poleBandRadiusSlot f F j m r))
    (E.comparable_scale_coefficient_definable P c H r)
    (E.comparable_scale_coefficient_nonzero P c hH hpos r)

theorem PreparedPoleBand.comparableScaledPiece_coordinate (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    {H : ℝ} (hH : 0 < H) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) (x : Space (a + 2)) :
    let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)
    (E.comparableScaledPiece P c hH hpos r).coordinate x =
      ((T.coordinate x).1, (P.coordinate x).2 /
        E.radiusScale c.val r (fun k => x (Fin.castAdd 2 k)) (T.coordinate x).1) := rfl

theorem PreparedPoleBand.comparableScaledPiece_scalar (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    {H : ℝ} (hH : 0 < H) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (p : Space a) {t : ℝ} (ht : 0 < t)
    (hC : (E.preparation.prepared c.val).coefficient (poleBandRadiusSlot f F j m r) p ≠ 0)
    (z : ℝ) :
    let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)
    (E.comparableScaledPiece P c hH hpos r).scalar p (t, z) =
      T.scalar p (t, E.radiusScale c.val r p t * z) / E.radiusScale c.val r p t -
        ((E.preparation.prepared c.val).exponent (poleBandRadiusSlot f F j m r) : ℝ) * z :=
  pureStateScalingPiece_scalar _ _ _ _ _ p ht hC z

theorem PreparedPoleBand.comparableScaledPiece_state_bounds (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    {H : ℝ} (hH : 0 < H) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (x : Space (a + 2)) (hx : x ∈ (E.comparableScaledPiece P c hH hpos r).region) :
    (2 * H)⁻¹ < ((E.comparableScaledPiece P c hH hpos r).coordinate x).2 ∧
      ((E.comparableScaledPiece P c hH hpos r).coordinate x).2 < 2 * H := by
  rw [E.comparableScaledPiece_coordinate]
  exact (E.comparable_scale_ratio P c hH hpos r x hx).2

#print axioms PreparedPoleBand.comparableScaledPiece
#print axioms PreparedPoleBand.comparableScaledPiece_scalar
#print axioms PreparedPoleBand.comparableScaledPiece_state_bounds

end Hilbert16.ScalarSubdivision
