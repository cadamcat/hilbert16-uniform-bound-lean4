import Hilbert16.RegularSubdivision.WSplit.ComparableStateCharts
import Hilbert16.ScalarSubdivision.ScaledPoleGeometry
/-! # Exact pole separation after comparable state scaling -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand_w.scaledPole (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (k : Fin (F.degree j.val)) (v : Space (a + 1)) : ℂ :=
  poleBandDisplacement_w F j i k (PreparedFamily.originalClockPoint (E.preparation.prepared c)
    (Fin.init v) (v (Fin.last a))) / (E.radiusScale c r (Fin.init v) (v (Fin.last a)) : ℂ)

/-- The normalized pole bound holds at every actual comparable point,
in the new prepared clock base, including repeated and nonreal poles.
Source: 09-subdivision.tex:271–284. -/
theorem PreparedPoleBand_w.comparableScaledPiece_pole_distance
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement_w F j i k (clockBasePoint P x)‖)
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
  have hnorm := scaled_pole_distance hscale (poleBandDisplacement_w F j i k (clockBasePoint P x))
    (hsep x hx.1.1 k)
  dsimp only
  rw [hbase]
  simp only [PreparedPoleBand_w.scaledPole, Fin.init_snoc, Fin.snoc_last]
  have hold := preparedClockPiece_original_base P (E.preparation.definableCell c.val)
    c.property (E.preparation.prepared c.val) x
  change PreparedFamily.originalClockPoint (E.preparation.prepared c.val) p τ = clockBasePoint P x at hold
  rw [hold]
  change (2 * H)⁻¹ ≤ ‖(((E.comparableScaledPiece P c hH hpos r).coordinate x).2 : ℂ) -
    poleBandDisplacement_w F j i k (clockBasePoint P x) / (E.radiusScale c.val r p τ : ℂ)‖
  rw [E.comparableScaledPiece_coordinate]
  exact (E.comparable_scale_ratio P c hH hpos r x hx).2.1.le.trans hnorm

end Hilbert16.ScalarSubdivision
