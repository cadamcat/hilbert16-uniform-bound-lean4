import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
/-! # Exact first derivative formulas before Taylor correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {d n m k : ℕ}

/-- The chain rule before the corrected jets of the arguments
are chosen. Each partial of the outer operation is evaluated
on the same argument tuple as the operation.
Source: `05-elimination.tex:264–281,310–317,452–461`. -/
def chainRule (D : PacketFormula d n m k → PacketFormula d n m k)
    (s : ℕ) (G : ComplexSpace s → ℂ) (O : Set (ComplexSpace s))
    (fs : Fin s → PacketFormula d n m k) : PacketFormula d n m k :=
  (List.ofFn fun i : Fin s => PacketFormula.mul
    (.analytic s (fun z => fderiv ℂ G z (Pi.single i 1)) O fs) (D (fs i))).foldr .add (.const 0)

variable (f g : PacketFormula d n m k) (base : Fin d → Space (n+k) → ℝ)
  (scale : Space (n+k) → Space m) (x : Space (n+k))
  (hf : DifferentiableAt ℝ (f.eval base scale) x)
  (hg : DifferentiableAt ℝ (g.eval base scale) x)

include hf hg in
theorem deriv_product (j : Fin n) :
    (deriv j (.mul f g)).eval base scale x =
      (add (.mul (.deriv j f) g) (.mul f (.deriv j g))).eval base scale x := by
  simp only [eval]
  rw [fderiv_fun_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

include hf hg in
theorem freeDeriv_product (j : Fin k) :
    (freeDeriv j (.mul f g)).eval base scale x =
      (add (.mul (.freeDeriv j f) g) (.mul f (.freeDeriv j g))).eval base scale x := by
  simp only [eval]
  rw [fderiv_fun_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

#print axioms deriv_product
#print axioms freeDeriv_product

end Hilbert16.CleanRoom.PacketFormula
