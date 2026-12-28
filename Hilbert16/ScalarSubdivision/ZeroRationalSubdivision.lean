import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientClockSubdivision
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.PolynomialStrata
/-! # Separate zero rational numerators without changing the current clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A bounded-degree rational numerator is either zero throughout a
child piece or nonzero on its entire actual clock base. The child keeps
the old coordinate and scalar exactly. Source: 09-subdivision.tex:326–340. -/
theorem exists_zeroOrNonzeroRationalSubdivision
    (P : ScalarIdentityPiece A) {B : Set (Space (a + 1))} (hB : GloballySubanalytic B)
    (N D : Space (a + 1) → Polynomial ℝ) (hN : DefinablePolynomialFamily B N)
    (M : ℕ) (hdegree : ∀ v ∈ B, (N v).natDegree ≤ M)
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B)
    (hrat : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (N (clockBasePoint P x)).eval (P.coordinate x).2 /
          (D (clockBasePoint P x)).eval (P.coordinate x).2) :
    ∃ S : ScalarPieceSubdivision P, ∀ k,
      (S.piece k).coordinate = P.coordinate ∧ (S.piece k).scalar = P.scalar ∧
      ((∀ x ∈ (S.piece k).region,
        (S.piece k).scalar (fun l => x (Fin.castAdd 2 l)) ((S.piece k).coordinate x) = 0) ∨
      (∀ x ∈ (S.piece k).region, N (clockBasePoint (S.piece k) x) ≠ 0)) := by
  obtain ⟨C⟩ := regularCoefficientStrata hB (fun (l : Fin (M + 1)) v => (N v).coeff l.val)
    (fun l => hN l.val)
  obtain ⟨S, hS⟩ := exists_coefficientClockSubdivision P C hbase
  refine ⟨S, fun k => ?_⟩
  obtain ⟨j, hopen, hj⟩ := hS k
  rw [hj]
  refine ⟨rfl, rfl, ?_⟩
  rcases coefficientStratum_zero_or_nonzero hdegree C j with hz | hn
  · left
    intro x hx
    change P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) = 0
    rw [hrat x hx.1, hz _ hx.2, Polynomial.eval_zero, zero_div]
  · right
    intro x hx
    exact hn _ hx.2

#print axioms exists_zeroOrNonzeroRationalSubdivision

end Hilbert16.ScalarSubdivision
