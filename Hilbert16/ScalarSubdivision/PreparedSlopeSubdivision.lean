import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.SlopeRegimeSubdivision
/-! # The three slope regimes on actual prepared state charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily parameterBase)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}
  {C : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}

def preparedSlopeValue (P : ScalarIdentityPiece A) (Q : PreparedFamily C f)
    (i k : Fin N) (n : ℕ) (x : Space (a + 2)) : ℝ :=
  |(Q.exponent i : ℝ) / preparedEulerLeading P Q i k n x|

/-- The exact prepared-clock slope has a finite actual physical
subdivision into small, large and comparable regimes. The coordinate
and full scalar field on every child are the prepared ones.
Source: 09-subdivision.tex:499–520. -/
theorem exists_preparedSlopeSubdivision (P : ScalarIdentityPiece A)
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (i k : Fin N) (n : ℕ)
    (hne : ∀ p ∈ parameterBase C, Q.coefficient i p ≠ 0)
    (hf : GloballySubanalyticOn C (f k)) (hk : ∀ q ∈ C, f k q ≠ 0)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    let R := preparedStatePiece P hC hopen Q i hne
    ∃ D : ScalarPieceSubdivision R,
      ∀ j, SlopeRegimeProperty R (preparedSlopeValue P Q i k n) α β (D.piece j) := by
  let R := preparedStatePiece P hC hopen Q i hne
  have hconst : GloballySubanalyticOn R.region (fun _ => (Q.exponent i : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn R.region_definable
      (MvPolynomial.C (Q.exponent i : ℝ))
  have hdef : GloballySubanalyticOn R.region (preparedSlopeValue P Q i k n) :=
    globallySubanalyticOn_abs (globallySubanalyticOn_div hconst
      (preparedEulerLeading_definable P hC hopen Q i k n hne hf))
  have hcont (p : Space a) : ContinuousOn
      (fun z : Plane => preparedSlopeValue P Q i k n (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ R.region} := by
    have hc : ContinuousOn (fun _ : Plane => (Q.exponent i : ℝ))
        {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P C} := continuousOn_const
    exact (hc.div (preparedEulerLeading_continuous P hC hopen Q i k n p)
      (fun z hz => preparedEulerLeading_nonzero P hC hopen Q i k n hne hk hz)).abs
  exact exists_slopeRegimeSubdivision R (preparedSlopeValue P Q i k n) hdef hcont hα hαβ

#print axioms exists_preparedSlopeSubdivision

end Hilbert16.ScalarSubdivision
