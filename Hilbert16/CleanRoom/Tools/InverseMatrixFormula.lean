import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Tools.FormulaCoordinateRead
/-! # Analytic formula readings of inverse differential columns

The inverse derivative of a regular coordinate map is read by
Cramer's rule. Its entries are holomorphic functions of the finite
matrix of actual derivative readings on the open nonsingular locus,
and are real on real matrices. Source: `04-calculus.tex:187–195`,
`05-elimination.tex:184–201,334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology Matrix

variable {r d n m k : ℕ}

/-- Read a square matrix from a finite tuple of its entries. -/
def matrixTuple {R : Type} (z : Fin (r*r) → R) : Matrix (Fin r) (Fin r) R :=
  fun i j => z (finProdFinEquiv (i,j))

/-- The nonsingular matrices form the domain of the inverse-entry
analytic operation. -/
def inverseMatrixDomain (r : ℕ) : Set (ComplexSpace (r*r)) := {z | (matrixTuple z).det ≠ 0}

/-- Cramer's rule for one inverse matrix entry. -/
def inverseMatrixEntry (row col : Fin r) (z : ComplexSpace (r*r)) : ℂ :=
  ((matrixTuple z).updateCol row (Pi.single col 1)).det / (matrixTuple z).det

private theorem analytic_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → Matrix (Fin r) (Fin r) ℂ) (z : E)
    (entry : ∀ i j, AnalyticAt ℂ (fun x => f x i j) z) :
    AnalyticAt ℂ (fun x => (f x).det) z := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => entry (σ i) i)

/-- The actual matrix operation is analytic on its open domain. -/
theorem inverseMatrix_analytic (row col : Fin r) :
    IsOpen (inverseMatrixDomain r) ∧ AnalyticOnNhd ℂ (inverseMatrixEntry row col) (inverseMatrixDomain r) := by
  have entries (z : ComplexSpace (r*r)) (i j : Fin r) : AnalyticAt ℂ (fun x => matrixTuple x i j) z :=
    (ContinuousLinearMap.proj (finProdFinEquiv (i,j)) : ComplexSpace (r*r) →L[ℂ] ℂ).analyticAt z
  have det (z : ComplexSpace (r*r)) := analytic_det matrixTuple z (entries z)
  have continuous : Continuous (fun z : ComplexSpace (r*r) => (matrixTuple z).det) :=
    continuous_iff_continuousAt.mpr fun z => (det z).continuousAt
  refine ⟨isOpen_compl_singleton.preimage continuous,fun z hz => ?_⟩
  have numerator : AnalyticAt ℂ (fun x : ComplexSpace (r*r) => ((matrixTuple x).updateCol row (Pi.single col 1)).det) z := by
    apply analytic_det
    intro i j
    by_cases eq : j = row
    · have read : (fun x : ComplexSpace (r*r) => ((matrixTuple x).updateCol row (Pi.single col 1)) i j) =
          fun _ : ComplexSpace (r*r) => (Pi.single col (1:ℂ) : Fin r → ℂ) i := funext fun _ => by rw [Matrix.updateCol_apply,if_pos eq]
      rw [read]
      exact analyticAt_const
    · have read : (fun x : ComplexSpace (r*r) => ((matrixTuple x).updateCol row (Pi.single col 1)) i j) =
          fun x => matrixTuple x i j := funext fun _ => by rw [Matrix.updateCol_apply,if_neg eq]
      rw [read]
      exact entries z i j
  exact numerator.div (det z) hz

/-- Real matrix entries give real inverse entries. -/
theorem inverseMatrixEntry_ofReal (row col : Fin r) (z : Space (r*r)) :
    inverseMatrixEntry row col (fun i => (z i : ℂ)) =
      (((matrixTuple z).updateCol row (Pi.single col 1)).det / (matrixTuple z).det : ℝ) := by
  have mat : matrixTuple (fun i => (z i : ℂ)) = Complex.ofRealHom.mapMatrix (matrixTuple z) := rfl
  have updated : (matrixTuple (fun i => (z i : ℂ))).updateCol row (Pi.single col 1) =
      Complex.ofRealHom.mapMatrix ((matrixTuple z).updateCol row (Pi.single col 1)) := by
    ext i j
    by_cases h : j = row
    · rw [Matrix.updateCol_apply,if_pos h]
      change _ = ((matrixTuple z).updateCol row (Pi.single col 1) i j : ℂ)
      rw [Matrix.updateCol_apply,if_pos h]
      by_cases hi : i = col <;> simp [Pi.single_apply,hi]
    · rw [Matrix.updateCol_apply,if_neg h]
      change _ = ((matrixTuple z).updateCol row (Pi.single col 1) i j : ℂ)
      rw [Matrix.updateCol_apply,if_neg h]
      rfl
  rw [inverseMatrixEntry,updated,mat,← Complex.ofRealHom.map_det,← Complex.ofRealHom.map_det]
  exact (Complex.ofReal_div _ _).symm

/-- The inverse-entry packet operation uses precisely the finite
matrix of derivative arguments. -/
def inverseMatrixFormula (entry : Fin r → Fin r → PacketFormula d n m k) (row col : Fin r) : PacketFormula d n m k :=
  .analytic (r*r) (inverseMatrixEntry row col) (inverseMatrixDomain r)
    (fun s => entry (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2)

/-- Admission of the inverse formula follows from admission and
bounds of its entries and a nonsingular limiting matrix. -/
theorem inverseMatrixFormula_admissible (entry : Fin r → Fin r → PacketFormula d n m k)
    (row col : Fin r) {a : ℕ → Space (n+k)} {b : Space n}
    {base : Fin d → Space (n+k) → ℝ} {scales : Space (n+k) → Space m}
    (adm : ∀ i j, (entry i j).Admissible a b base scales)
    (bound : ∀ i j, BoundedNear a b ((entry i j).eval base scales))
    (z : ComplexSpace (r*r)) (nonzero : z ∈ inverseMatrixDomain r)
    (lim : Tendsto (fun q s => ((entry (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2).eval base scales (a q) : ℂ)) atTop (𝓝 z)) :
    (inverseMatrixFormula entry row col).Admissible a b base scales := by
  obtain ⟨op,analytic⟩ := inverseMatrix_analytic row col
  refine ⟨op,analytic,?_,fun i => adm _ _,fun i => bound _ _,z,nonzero,lim⟩
  intro t ht real
  have eq : t = fun i => ((t i).re : ℂ) := by
    funext i
    apply Complex.ext
    · simp
    · simp [real i]
  rw [eq,inverseMatrixEntry_ofReal]
  exact Complex.ofReal_im _

/-- The actual formula value is the corresponding real quotient
of determinants. -/
theorem inverseMatrixFormula_eval (entry : Fin r → Fin r → PacketFormula d n m k)
    (row col : Fin r) (base : Fin d → Space (n+k) → ℝ) (scales : Space (n+k) → Space m)
    (x : Space (n+k)) :
    let A : Matrix (Fin r) (Fin r) ℝ := fun i j => (entry i j).eval base scales x
    (inverseMatrixFormula entry row col).eval base scales x = ((A.updateCol row (Pi.single col 1)).det)/A.det := by
  intro A
  let z : Space (r*r) := fun s => (entry (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2).eval base scales x
  change (inverseMatrixEntry row col (fun s => (z s : ℂ))).re = _
  rw [inverseMatrixEntry_ofReal,Complex.ofReal_re]
  have matrix : matrixTuple z = A := by
    funext i j
    change (entry (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2).eval base scales x = A i j
    rw [Equiv.symm_apply_apply]
  rw [matrix]

/-- These formulas give a right inverse column for the actual real
matrix whenever it is nonsingular. -/
theorem inverseMatrixFormula_column (entry : Fin r → Fin r → PacketFormula d n m k)
    (col : Fin r) (base : Fin d → Space (n+k) → ℝ) (scales : Space (n+k) → Space m)
    (x : Space (n+k))
    (A : Matrix (Fin r) (Fin r) ℝ) (read : ∀ i j, (entry i j).eval base scales x = A i j)
    (nonzero : A.det ≠ 0) :
    A *ᵥ (fun j => (inverseMatrixFormula entry j col).eval base scales x) = Pi.single col 1 := by
  have matrix : (fun i j => (entry i j).eval base scales x) = A := funext fun i => funext (read i)
  have eq : (fun j => (inverseMatrixFormula entry j col).eval base scales x) =
      A.det⁻¹ • A.cramer (Pi.single col 1) := by
    funext j
    have readj := inverseMatrixFormula_eval entry j col base scales x
    dsimp only at readj
    rw [matrix] at readj
    rw [readj]
    change (A.updateCol j (Pi.single col 1)).det / A.det = A.det⁻¹ * (A.cramer (Pi.single col 1)) j
    rw [Matrix.cramer_apply,div_eq_mul_inv,mul_comm]
  rw [eq,Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ nonzero,one_smul]

#print axioms inverseMatrix_analytic
#print axioms inverseMatrixFormula_admissible
#print axioms inverseMatrixFormula_column

end Hilbert16.CleanRoom.PacketFormula
