import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparableStateCharts
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPoleRadii
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedRadiusCuts
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SignedClock
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Exact pole separation after comparable state scaling -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

theorem scaled_pole_distance {s u : ℝ} (hs : 0 < s) (pole : ℂ)
    (hpole : u ≤ ‖(u : ℂ) - pole‖) :
    u / s ≤ ‖((u / s : ℝ) : ℂ) - pole / (s : ℂ)‖ := by
  have heq : ((u / s : ℝ) : ℂ) - pole / (s : ℂ) = ((u : ℂ) - pole) / (s : ℂ) := by
    push_cast
    ring
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact div_le_div_of_nonneg_right hpole hs.le

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem regularPoleBandPiece_distance (P : ScalarIdentityPiece A)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (x : Space (a + 2))
    (hx : x ∈ (nearestCenterPiece P (regularPoleBandCenters F j) i).region)
    (k : Fin (F.degree j.val)) :
    let Q := nearestCenterPiece P (regularPoleBandCenters F j) i
    (Q.coordinate x).2 ≤ ‖((Q.coordinate x).2 : ℂ) - poleBandDisplacement F j i k (clockBasePoint P x)‖ := by
  have hnorm : ‖(((nearestCenterPiece P (regularPoleBandCenters F j) i).coordinate x).2 : ℂ) -
      poleBandDisplacement F j i k (clockBasePoint P x)‖ =
      ‖((P.coordinate x).2 : ℂ) - F.pole j.val k (clockBasePoint P x)‖ := by
    rw [nearestCenterPiece_state]
    exact translated_pole_distance _ _ _ _ (stateSign_sign i.2)
  dsimp only
  rw [hnorm, nearestCenterPiece_abs_state P _ i x hx]
  have hn := nearestCenterPiece_nearest P (regularPoleBandCenters F j) i x hx k.castSucc
  have hk : centerDisplacement P (regularPoleBandCenters F j) k.castSucc x =
      (P.coordinate x).2 - (F.pole j.val k (clockBasePoint P x)).re := by
    simp [centerDisplacement, regularPoleBandCenters]
  rw [hk] at hn
  exact hn.trans (real_distance_le_pole_distance _ _)

def PreparedFamily.originalClockPoint {N : ℕ} {B : Set (Space (a + 1))}
    {data : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily B data)
    (p : Space a) (τ : ℝ) : Space (a + 1) := Fin.snoc p (Q.center p + Q.side * τ)

theorem preparedClockPiece_original_base {N : ℕ} (P : ScalarIdentityPiece A)
    {B : Set (Space (a + 1))} (hB : GloballySubanalytic B)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ B})
    {data : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily B data) (x : Space (a + 2)) :
    PreparedFamily.originalClockPoint Q (fun k => x (Fin.castAdd 2 k))
      ((preparedClockPiece P hB hopen Q).coordinate x).1 = clockBasePoint P x := by
  have h := congrArg Prod.fst (signedClock_leftInverse
    (Q.center (fun k => x (Fin.castAdd 2 k))) Q.sideSign (P.coordinate x))
  change Q.center (fun k => x (Fin.castAdd 2 k)) +
    Q.side * ((preparedClockPiece P hB hopen Q).coordinate x).1 = (P.coordinate x).1 at h
  rw [clockBasePoint_eq]
  unfold PreparedFamily.originalClockPoint
  rw [h]

def PreparedPoleBand.scaledPole (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (k : Fin (F.degree j.val)) (v : Space (a + 1)) : ℂ :=
  poleBandDisplacement F j i k (PreparedFamily.originalClockPoint (E.preparation.prepared c)
    (Fin.init v) (v (Fin.last a))) / (E.radiusScale c r (Fin.init v) (v (Fin.last a)) : ℂ)

/-- The normalized pole bound holds at every actual comparable point,
in the new prepared clock base, including repeated and nonreal poles.
Source: 09-subdivision.tex:271–284. -/
theorem PreparedPoleBand.comparableScaledPiece_pole_distance
    (E : PreparedPoleBand f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement F j i k (clockBasePoint P x)‖)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (x : Space (a + 2)) (hx : x ∈ (E.comparableScaledPiece P c hH hpos r).region)
    (k : Fin (F.degree j.val)) :
    let S := E.comparableScaledPiece P c hH hpos r
    (2 * H)⁻¹ ≤ ‖((S.coordinate x).2 : ℂ) - E.scaledPole c.val r k (clockBasePoint S x)‖ := by
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let τ := (T.coordinate x).1
  have hbase : clockBasePoint (E.comparableScaledPiece P c hH hpos r) x = Fin.snoc p τ := by
    rw [clockBasePoint_eq, E.comparableScaledPiece_coordinate]
  have hscale := (E.comparable_scale_ratio P c hH hpos r x hx).1
  have hnorm := scaled_pole_distance hscale (poleBandDisplacement F j i k (clockBasePoint P x))
    (hsep x hx.1.1 k)
  dsimp only
  rw [hbase]
  simp only [PreparedPoleBand.scaledPole, Fin.init_snoc, Fin.snoc_last]
  have hold := preparedClockPiece_original_base P (E.preparation.definableCell c.val)
    c.property (E.preparation.prepared c.val) x
  change PreparedFamily.originalClockPoint (E.preparation.prepared c.val) p τ = clockBasePoint P x at hold
  rw [hold]
  change (2 * H)⁻¹ ≤ ‖(((E.comparableScaledPiece P c hH hpos r).coordinate x).2 : ℂ) -
    poleBandDisplacement F j i k (clockBasePoint P x) / (E.radiusScale c.val r p τ : ℂ)‖
  rw [E.comparableScaledPiece_coordinate]
  exact (E.comparable_scale_ratio P c hH hpos r x hx).2.1.le.trans hnorm

#print axioms scaled_pole_distance
#print axioms regularPoleBandPiece_distance
#print axioms preparedClockPiece_original_base
#print axioms PreparedPoleBand.comparableScaledPiece_pole_distance

end Hilbert16.ScalarSubdivision
