import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.PhysicalCharts
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RationalFields
/-! # Polynomial denominators in the actual shifted physical clocks -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

def horizontalClockPolynomial {a : ℕ} (f : MvPolynomial (Fin (a + 2)) ℝ) :
    MvPolynomial (Fin (a + 1 + 1)) ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (Fin.append (fun i : Fin a => MvPolynomial.X (Fin.castAdd 2 i))
      ![MvPolynomial.X (Fin.natAdd a (0 : Fin 2)) - MvPolynomial.C 2,
        MvPolynomial.X (Fin.natAdd a (1 : Fin 2))]) f

def verticalClockPolynomial {a : ℕ} (f : MvPolynomial (Fin (a + 2)) ℝ) :
    MvPolynomial (Fin (a + 1 + 1)) ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (Fin.append (fun i : Fin a => MvPolynomial.X (Fin.castAdd 2 i))
      ![MvPolynomial.X (Fin.natAdd a (1 : Fin 2)),
        MvPolynomial.X (Fin.natAdd a (0 : Fin 2)) - MvPolynomial.C 2]) f

theorem eval_horizontalClockPolynomial {a : ℕ} (f : MvPolynomial (Fin (a + 2)) ℝ)
    (p : Space a) (τ u : ℝ) :
    MvPolynomial.eval (Fin.snoc (Fin.snoc p τ) u) (horizontalClockPolynomial f) =
      MvPolynomial.eval (Fin.append p ![τ - 2, u]) f := by
  unfold horizontalClockPolynomial
  change (MvPolynomial.eval₂Hom (RingHom.id ℝ) _) (MvPolynomial.eval₂ _ _ f) = _
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext c
    simp
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Fin.snoc]
      congr 1
    · fin_cases j <;> simp [Fin.snoc]

theorem eval_verticalClockPolynomial {a : ℕ} (f : MvPolynomial (Fin (a + 2)) ℝ)
    (p : Space a) (τ u : ℝ) :
    MvPolynomial.eval (Fin.snoc (Fin.snoc p τ) u) (verticalClockPolynomial f) =
      MvPolynomial.eval (Fin.append p ![u, τ - 2]) f := by
  unfold verticalClockPolynomial
  change (MvPolynomial.eval₂Hom (RingHom.id ℝ) _) (MvPolynomial.eval₂ _ _ f) = _
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext c
    simp
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Fin.snoc]
      congr 1
    · fin_cases j <;> simp [Fin.snoc]

theorem fiber_horizontalClockPolynomial {a : ℕ} (f : MvPolynomial (Fin (a + 2)) ℝ)
    (p : Space a) (τ : ℝ) :
    fiberPolynomial (horizontalClockPolynomial f) (Fin.snoc p τ) =
      statePolynomial f p (τ - 2) := by
  apply Polynomial.funext
  intro u
  rw [eval_fiberPolynomial, eval_horizontalClockPolynomial, eval_statePolynomial]

theorem fiber_verticalClockPolynomial {a : ℕ} (f : MvPolynomial (Fin (a + 2)) ℝ)
    (p : Space a) (τ : ℝ) :
    fiberPolynomial (verticalClockPolynomial f) (Fin.snoc p τ) =
      swappedStatePolynomial f p (τ - 2) := by
  apply Polynomial.funext
  intro u
  rw [eval_fiberPolynomial, eval_verticalClockPolynomial, eval_swappedStatePolynomial]

theorem horizontalPiece_nonzero_clock_fiber {d a : ℕ} (A : PolynomialFieldFamily d a)
    (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ (horizontalPiece A).region) :
    Fin.snoc p ((horizontalPiece A).coordinate (Fin.append p (planeCoordinates z))).1 ∈
      polynomialNonzeroBase (horizontalClockPolynomial A.first) := by
  change fiberPolynomial (horizontalClockPolynomial A.first)
    (Fin.snoc p (horizontalCoordinate (Fin.append p (planeCoordinates z))).1) ≠ 0
  rw [horizontalCoordinate_append]
  rw [fiber_horizontalClockPolynomial, add_sub_cancel_right]
  intro hzero
  exact horizontalPiece_denominator_ne A p z hz (by rw [hzero]; simp)

theorem verticalPiece_nonzero_clock_fiber {d a : ℕ} (A : PolynomialFieldFamily d a)
    (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ (verticalPiece A).region) :
    Fin.snoc p ((verticalPiece A).coordinate (Fin.append p (planeCoordinates z))).1 ∈
      polynomialNonzeroBase (verticalClockPolynomial A.second) := by
  change fiberPolynomial (verticalClockPolynomial A.second)
    (Fin.snoc p (verticalCoordinate (Fin.append p (planeCoordinates z))).1) ≠ 0
  rw [verticalCoordinate_append]
  rw [fiber_verticalClockPolynomial, add_sub_cancel_right]
  intro hzero
  exact verticalPiece_denominator_ne A p z hz (by rw [hzero]; simp)

#print axioms fiber_horizontalClockPolynomial
#print axioms fiber_verticalClockPolynomial
#print axioms horizontalPiece_nonzero_clock_fiber
#print axioms verticalPiece_nonzero_clock_fiber

end Hilbert16.ScalarSubdivision
