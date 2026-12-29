import Hilbert16.ScalarSubdivision.ComparableRationalIdentity
import Hilbert16.ScalarSubdivision.CenteredRationalBins
import Hilbert16.ScalarSubdivision.ComparableAnalyticExtensions
/-! # Analytic extensions equal the actual comparable-bin fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand.comparableBinExtension_actual_of_rational
    (E : PreparedPoleBand f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (hrat : ∀ x ∈ (E.comparableScaledPiece P c hH hpos r).region,
      let S := E.comparableScaledPiece P c hH hpos r
      S.scalar (fun l => x (Fin.castAdd 2 l)) (S.coordinate x) =
        (E.comparableNumerator c.val r (clockBasePoint S x)).eval (S.coordinate x).2 /
          (E.comparableDenominator c.val r (clockBasePoint S x)).eval (S.coordinate x).2)
    (center δ : ℝ) (x : Space (a + 2))
    (hx : x ∈ (centeredStateBinPiece (E.comparableScaledPiece P c hH hpos r) center δ).region) :
    let B := centeredStateBinPiece (E.comparableScaledPiece P c hH hpos r) center δ
    E.comparableBinExtension P c hH hpos r center δ (fun l => x (Fin.castAdd 2 l))
      (B.coordinate x).1 ((B.coordinate x).2 : ℂ) =
        (B.scalar (fun l => x (Fin.castAdd 2 l)) (B.coordinate x) : ℂ) := by
  let S := E.comparableScaledPiece P c hH hpos r
  let B := centeredStateBinPiece S center δ
  have hmeeting : clockBasePoint S x ∈ stateBinMeetingBase S center δ := ⟨x, hx, rfl⟩
  have hb : Fin.snoc (fun l => x (Fin.castAdd 2 l)) (B.coordinate x).1 = clockBasePoint S x := by
    rw [← clockBasePoint_eq B x, centeredStateBinPiece_clockBasePoint]
  change admittedRationalExtension (stateBinMeetingBase S center δ)
    (E.centeredComparableNumerator c.val r center)
    (E.centeredComparableDenominator c.val r center)
    (Fin.snoc (fun l => x (Fin.castAdd 2 l)) (B.coordinate x).1) ((B.coordinate x).2 : ℂ) = _
  rw [hb, admittedRationalExtension_eq _ _ _ hmeeting, complexRational_real]
  have h := centeredStateBinPiece_rational_at S (E.comparableNumerator c.val r)
    (E.comparableDenominator c.val r) hrat center δ x hx
  dsimp only at h
  rw [centeredStateBinPiece_clockBasePoint] at h
  exact congrArg (fun y : ℝ => (y : ℂ)) h.symm

end Hilbert16.ScalarSubdivision
