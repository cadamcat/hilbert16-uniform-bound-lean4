import Hilbert16.ScalarSubdivision.FarAnnulusSubdivision
/-! # Far initial forms including every zero numerator cell -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The final far split retains zero scalar charts directly and uses
normalized annuli on every active numerator cell.
Source: 09-subdivision.tex:164–178,233–269. -/
theorem PreparedPoleBand.far_zero_or_annulus_subdivision
    (E : PreparedPoleBand f F j i (poleBandRetainedData F j i earlier))
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial g (clockBasePoint P x))
            ((regularPoleBandCenters F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
              (P.coordinate x).2)
    (V : ∀ c : OpenStratifiedClockCell E.preparation,
      RealComplexStrongUnits (E.preparation.prepared c.val).unit)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 1 < H ∧ ∀ (c : OpenStratifiedClockCell E.preparation)
      (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool),
      ∃ D : ScalarPieceSubdivision (farRadiusPiece _ (E.physicalRadiusFamily P c) H b),
        ∀ k, (∀ x ∈ (D.piece k).region, (D.piece k).scalar
          (fun l => x (Fin.castAdd 2 l)) ((D.piece k).coordinate x) = 0) ∨
          Nonempty (AnnulusForm (D.piece k) ε) := by
  obtain ⟨H, hH, hD⟩ := E.far_annulus_subdivision G P hpos hscalar V hε
  refine ⟨H, hH, fun c b => ?_⟩
  rcases E.numerator_zero_or_active c with hz | hactive
  · refine ⟨identityPieceSubdivision _, fun _ => Or.inl ?_⟩
    intro x hx
    exact E.scalar_zero_of_numerator_zero P hscalar c hz x hx.1
  · obtain ⟨D, hD⟩ := hD c b hactive
    exact ⟨D, fun k => Or.inr (hD k)⟩

end Hilbert16.ScalarSubdivision
