import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CramerExpressions
/-! # The coordinate matrix of an actual finite continuous linear map -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

variable {d : ℕ}

def terminalCLMMatrix (A : Space d →L[ℝ] Space d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => A (Pi.single j 1) i

theorem terminalCLMMatrix_mulVec (A : Space d →L[ℝ] Space d) (v : Space d) :
    (terminalCLMMatrix A).mulVec v = A v := by
  have hv : v = ∑ j : Fin d, v j • (Pi.single j (1 : ℝ)) := by
    ext k
    simp [Pi.single_apply,Finset.sum_apply]
  calc
    (terminalCLMMatrix A).mulVec v = ∑ j : Fin d, v j • A (Pi.single j 1) := by
      ext i
      simp only [Matrix.mulVec,dotProduct,terminalCLMMatrix,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = A (∑ j : Fin d, v j • Pi.single j 1) := by simp
    _ = A v := by rw [← hv]

/-- A bijective state derivative has a nonzero coordinate determinant,
including the zero-dimensional case. Source: 10-terminal.tex:890–945;
11-counting.tex:742–778. -/
theorem terminalCLMMatrix_det_ne_zero (A : Space d →L[ℝ] Space d) (hA : Function.Injective A) :
    (terminalCLMMatrix A).det ≠ 0 := by
  have hm : (terminalCLMMatrix A).mulVec = A := funext (terminalCLMMatrix_mulVec A)
  have hu : IsUnit (terminalCLMMatrix A) :=
    Matrix.mulVec_injective_iff_isUnit.mp (hm.symm ▸ hA)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

end Hilbert16.RawPackets
