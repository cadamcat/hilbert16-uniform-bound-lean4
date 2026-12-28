import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
/-! # Finite coefficient parameters for planar polynomial fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint Module

abbrev DegreePolynomial (d : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d

def coefficientCount (d : ℕ) : ℕ := Module.finrank ℝ (DegreePolynomial d)

def coefficientBasis (d : ℕ) :
    Basis (Fin (coefficientCount d)) ℝ (DegreePolynomial d) :=
  Module.finBasis ℝ (DegreePolynomial d)

/-- A coordinate polynomial for a linear combination with independent
coefficient variables and two physical variables. -/
def universalPolynomial {n a : ℕ} (slot : Fin n → Fin a)
    (b : Fin n → MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin (a + 2)) ℝ :=
  ∑ i, MvPolynomial.X (Fin.castAdd 2 (slot i)) *
    MvPolynomial.rename (Fin.natAdd a) (b i)

theorem eval_universalPolynomial {n a : ℕ} (slot : Fin n → Fin a)
    (b : Fin n → MvPolynomial (Fin 2) ℝ) (p : Space a) (z : Plane) :
    MvPolynomial.eval (Fin.append p (planeCoordinates z))
      (universalPolynomial slot b) =
      ∑ i, p (slot i) * MvPolynomial.eval (planeCoordinates z) (b i) := by
  classical
  simp [universalPolynomial, MvPolynomial.eval_rename, Function.comp_def]

theorem eval_coefficientExpansion (d : ℕ) (p : Space (coefficientCount d))
    (z : Plane) :
    MvPolynomial.eval (planeCoordinates z)
      ((coefficientBasis d).equivFun.symm p : DegreePolynomial d).val =
      ∑ i, p i * MvPolynomial.eval (planeCoordinates z)
        ((coefficientBasis d) i).val := by
  rw [Basis.equivFun_symm_apply]
  simp

/-- Every polynomial field of degree at most `d` has finite coefficient
parameters, and evaluation is polynomial in the full parameter/point tuple. -/
def polynomialFieldFamily (d : ℕ) :
    PolynomialFieldFamily d (coefficientCount d + coefficientCount d) := by
  classical
  exact {
  field p :=
    { P := ((coefficientBasis d).equivFun.symm
        (fun i => p (Fin.castAdd (coefficientCount d) i)) : DegreePolynomial d).val
      Q := ((coefficientBasis d).equivFun.symm
        (fun i => p (Fin.natAdd (coefficientCount d) i)) : DegreePolynomial d).val }
  degree p := by
    constructor
    · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
        ((coefficientBasis d).equivFun.symm
          (fun i => p (Fin.castAdd (coefficientCount d) i))).property
    · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
        ((coefficientBasis d).equivFun.symm
          (fun i => p (Fin.natAdd (coefficientCount d) i))).property
  parameter V := if h : V.DegreeLE d then
    Fin.append
      ((coefficientBasis d).equivFun
        ⟨V.P, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr h.1⟩)
      ((coefficientBasis d).equivFun
        ⟨V.Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr h.2⟩)
    else 0
  recovery V hV := by
    dsimp
    rw [dite_eq_left hV]
    simp only [Fin.append_left, Fin.append_right]
    simp
  first := universalPolynomial (Fin.castAdd (coefficientCount d))
    (fun i => ((coefficientBasis d) i).val)
  second := universalPolynomial (Fin.natAdd (coefficientCount d))
    (fun i => ((coefficientBasis d) i).val)
  evaluation p z := by
    have hz : (fun i : Fin 2 => if i = 0 then z.1 else z.2) = planeCoordinates z := by
      funext i
      fin_cases i <;> rfl
    simp only [PolynomialVectorField.toFun, hz, eval_universalPolynomial]
    congr 1 <;> exact eval_coefficientExpansion d _ z }

theorem exists_polynomialFieldFamily (d : ℕ) :
    ∃ a : ℕ, Nonempty (PolynomialFieldFamily d a) :=
  ⟨_, ⟨polynomialFieldFamily d⟩⟩

#print axioms polynomialFieldFamily
#print axioms exists_polynomialFieldFamily

end Hilbert16.ScalarSubdivision
