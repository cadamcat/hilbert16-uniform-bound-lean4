import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Tools.RetestTerminalRawFormula
import Hilbert16.CleanRoom.Tools.RetestTerminalUnknownJets
import Hilbert16.Retest.FormalArray
/-! # The ordinary atoms of the final implicit correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  (P : OrdinaryImplicitProblem Tag F n q b u) (sign : Bool) (j : Fin m)
  (last : owningTailStart j = Fin.last m)

/-- The actual ordinary analytic coefficient of one equation child at
its final owning band. -/
def terminalEquationFactor (v : ℝ) (i : Fin q) :=
  (P.equation i).coefficient sign ((PacketLabel.child j 0 v).terminalExponent last)

/-- The zero-child ordinary Jacobian is formed before substituting the
unknown graph, in the independent ordinary coordinates. -/
def terminalOwningMatrix (z : ComplexSpace (n+q)) : Matrix (Fin q) (Fin q) ℂ :=
  fun i l => terminalUnknownJet [l] (terminalEquationFactor P sign j last 0 i).value z

/-- The ordinary finite correction formula uses the inverse of this
Jacobian and the original ordinary analytic Taylor tensors. -/
def terminalOwningAtom : OwningTaylorAtom q → ComplexSpace (n+q) → ℂ
  | .inverse i l => fun z => (terminalOwningMatrix P sign j last z)⁻¹ i l
  | .tensor v h color i => fun z => if v = 0 ∧ h = 0 then 0 else
      (1 / (h.factorial : ℂ)) * terminalUnknownJet (List.ofFn color)
        (terminalEquationFactor P sign j last v i).value z

/-- Scalar matrix determinants are analytic wherever every entry is
analytic. -/
theorem terminalMatrixDet_analytic {d : ℕ} {z : ComplexSpace d}
    (M : ComplexSpace d → Matrix (Fin q) (Fin q) ℂ)
    (entry : ∀ i l, AnalyticAt ℂ (fun w => M w i l) z) :
    AnalyticAt ℂ (fun w => (M w).det) z := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro s _
  apply analyticAt_const.fun_mul
  apply Finset.analyticAt_fun_prod
  intro i _
  exact entry _ _

/-- The analytic inverse entries only use the ordinary regularity of
the zero child at the base. -/
theorem terminalOwningAtom_analytic
    (regular : (terminalOwningMatrix P sign j last (fun l => ((Fin.append b u l : ℝ) : ℂ))).det ≠ 0)
    (atom : OwningTaylorAtom q) : AnalyticAt ℂ (terminalOwningAtom P sign j last atom)
      (fun l => ((Fin.append b u l : ℝ) : ℂ)) := by
  let center : ComplexSpace (n+q) := fun l => ((Fin.append b u l : ℝ) : ℂ)
  let M := terminalOwningMatrix P sign j last
  have entry (i l : Fin q) : AnalyticAt ℂ (fun w => M w i l) center :=
    terminalUnknownJet_analytic ((terminalEquationFactor P sign j last 0 i).analytic _
      (terminalEquationFactor P sign j last 0 i).contains_germ) [l]
  cases atom with
  | inverse i l =>
    have determinant := terminalMatrixDet_analytic M entry
    have adj : AnalyticAt ℂ (fun w => (M w).adjugate i l) center := by
      simp only [Matrix.adjugate_apply]
      apply terminalMatrixDet_analytic
      intro row col
      by_cases eq : row = l
      · subst row
        simpa only [Matrix.updateRow_self] using (analyticAt_const :
          AnalyticAt ℂ (fun _ : ComplexSpace (n+q) => (Pi.single i (1 : ℂ) : Fin q → ℂ) col) center)
      · simpa only [Matrix.updateRow_ne eq] using entry row col
    change AnalyticAt ℂ (fun z => (M z)⁻¹ i l) center
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    exact (determinant.inv regular).mul adj
  | tensor v h color i =>
    by_cases zero : v = 0 ∧ h = 0
    · simpa only [terminalOwningAtom,if_pos zero] using (analyticAt_const :
        AnalyticAt ℂ (fun _ : ComplexSpace (n+q) => (0 : ℂ)) center)
    · simp only [terminalOwningAtom,if_neg zero]
      exact analyticAt_const.mul (terminalUnknownJet_analytic
        ((terminalEquationFactor P sign j last v i).analytic _
          (terminalEquationFactor P sign j last v i).contains_germ) (List.ofFn color))

/-- A finite polynomial of analytic ordinary atoms is itself analytic. -/
theorem terminalOwningPolynomial_analytic
    (regular : (terminalOwningMatrix P sign j last (fun l => ((Fin.append b u l : ℝ) : ℂ))).det ≠ 0)
    (poly : OwningCoefficientPolynomial q) : AnalyticAt ℂ
      (fun z => MvPolynomial.eval (fun atom => terminalOwningAtom P sign j last atom z) poly)
      (fun l => ((Fin.append b u l : ℝ) : ℂ)) := by
  induction poly using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (analyticAt_const : AnalyticAt ℂ
      (fun _ : ComplexSpace (n+q) => a) (fun l => ((Fin.append b u l : ℝ) : ℂ)))
  | add f g hf hg => simpa only [map_add] using hf.fun_add hg
  | mul_X f atom hf =>
    simpa only [map_mul,MvPolynomial.eval_X] using hf.fun_mul
      (terminalOwningAtom_analytic P sign j last regular atom)

#print axioms terminalMatrixDet_analytic
#print axioms terminalOwningAtom_analytic
#print axioms terminalOwningPolynomial_analytic

end Hilbert16.Blueprint
