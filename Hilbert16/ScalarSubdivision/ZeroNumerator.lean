import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedLeadingPrefactor
import Hilbert16.ScalarSubdivision.PreparedNumerators
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact zero scalar fields on whole prepared numerator strata -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem polynomial_zero_of_bounded_coefficients {N : ℕ} (f : Polynomial ℝ)
    (hdegree : f.natDegree ≤ N) (hz : ∀ k : Fin (N + 1), f.coeff k.val = 0) : f = 0 := by
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_zero]
  by_cases hk : k ≤ N
  · exact hz ⟨k, Nat.lt_succ_of_le hk⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdegree.trans_lt (Nat.lt_of_not_ge hk))

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- On a zero numerator cell the actual prepared scalar is identically
zero, including its signed Euler-clock multiplier. No coefficient ratio
is formed on this branch. Source: 09-subdivision.tex:164–178. -/
theorem PreparedPoleBand.scalar_zero_of_numerator_zero (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial g (clockBasePoint P x))
            ((regularPoleBandCenters F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
              (P.coordinate x).2)
    (c : OpenStratifiedClockCell E.preparation)
    (hz : ∀ l v, v ∈ E.preparation.cell c.val → poleBandCoefficients f F j i l v = 0) :
    ∀ x ∈ preparedClockRegion P (E.preparation.cell c.val),
      let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
        (E.preparation.prepared c.val)
      T.scalar (fun l => x (Fin.castAdd 2 l)) (T.coordinate x) = 0 := by
  intro x hx
  have hzero := polynomial_zero_of_bounded_coefficients
    (poleBandNumerator f F j i (clockBasePoint P x))
    (poleBandNumerator_degree f F j i _) (fun l => hz l _ hx.2)
  dsimp only
  rw [preparedClockPiece_scalar_multiplier, hscalar x hx.1, hzero,
    Polynomial.eval_zero, zero_div, mul_zero]

#print axioms polynomial_zero_of_bounded_coefficients
#print axioms PreparedPoleBand.scalar_zero_of_numerator_zero

end Hilbert16.ScalarSubdivision
