import Hilbert16.RegularSubdivision.WSplit.PreparedNumerators
import Hilbert16.ScalarSubdivision.ZeroNumerator
/-! # Exact zero scalar fields on whole prepared numerator strata -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- On a zero numerator cell the actual prepared scalar is identically
zero, including its signed Euler-clock multiplier. No coefficient ratio
is formed on this branch. Source: 09-subdivision.tex:164–178. -/
theorem PreparedPoleBand_w.scalar_zero_of_numerator_zero (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator_w f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial_w g (clockBasePoint P x))
            ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
              (P.coordinate x).2)
    (c : OpenStratifiedClockCell E.preparation)
    (hz : ∀ l v, v ∈ E.preparation.cell c.val → poleBandCoefficients_w f F j i l v = 0) :
    ∀ x ∈ preparedClockRegion P (E.preparation.cell c.val),
      let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
        (E.preparation.prepared c.val)
      T.scalar (fun l => x (Fin.castAdd 2 l)) (T.coordinate x) = 0 := by
  intro x hx
  have hzero := polynomial_zero_of_bounded_coefficients
    (poleBandNumerator_w f F j i (clockBasePoint P x))
    (poleBandNumerator_degree_w f F j i _) (fun l => hz l _ hx.2)
  dsimp only
  rw [preparedClockPiece_scalar_multiplier, hscalar x hx.1, hzero,
    Polynomial.eval_zero, zero_div, mul_zero]

end Hilbert16.ScalarSubdivision
