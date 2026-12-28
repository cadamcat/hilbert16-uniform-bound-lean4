import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Family
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Path
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Spec
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.StableCoordinates
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/- Proof sketch. Rewrite with `SimpleNonzeroForm.stPointAt_eq` and unfold `StRoom.domain`;
`stPoint_layout` turns membership into three inequalities. The damping slot is `Q - q > thr`
(`hthr`). The input slot: `|vAt ti| ≤ size` (`SimpleNonzeroForm.vAt_le`) and
`size < 2 size ≤ 2 size exp (2E) ≤ amp` (`Real.one_le_exp`, `addExpSum_nonneg`, `Fm.size_positive`).
The parameter slot is `hη` after unfolding `stPar`. -/
/-- The stable point of a passage with length above the threshold, small input
and parameters within the slack of the center is admitted. -/
theorem stPointAt_mem (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) {rev : Bool}
    {C : StCenter Fm hlam} (M : StRoom (nzStableSpec Fm hlam rev C))
    (V : PolynomialVectorField) (curve : ℝ → Plane) {tq tp ti : ℝ}
    (hi : Fin.append (A.parameter V) (planeCoordinates (curve ti)) ∈ Fm.supp)
    (hthr : M.thr < Fm.outerAt V curve tq tp - Fm.actionAt V curve tq)
    (hamp : 2 * Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) ≤ M.amp)
    (hη : ‖stPar (N.factor.ordinary (A.parameter V), Fm.ampAt V curve tq tp,
      Fm.gammaAt V curve tq / Fm.actionAt V curve tq,
      (Fm.outerAt V curve tq tp - Fm.actionAt V curve tq) / Fm.actionAt V curve tq) - C.pt‖ <
        M.slack) :
    Fm.stPointAt V curve tq tp ti ∈ M.domain := by
  rw [Fm.stPointAt_eq]
  set Sq := Fm.outerAt V curve tq tp - Fm.actionAt V curve tq
  set v := Fm.vAt V curve ti
  set η := slowActionParameter (N.factor.ordinary (A.parameter V)) (Fm.ampAt V curve tq tp)
      (Fm.gammaAt V curve tq / Fm.actionAt V curve tq)
      ((Fm.outerAt V curve tq tp - Fm.actionAt V curve tq) / Fm.actionAt V curve tq)
  have hvle : |v| ≤ Fm.size := Fm.vAt_le V curve hi
  have hexp : 1 ≤ Real.exp (2 * addExpSum (nonzeroSlow N hlam)) :=
    Real.one_le_exp (by linarith [addExpSum_nonneg (nonzeroSlow N hlam)])
  have htwo : 2 * Fm.size ≤ 2 * Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) := by
    calc
      2 * Fm.size = 2 * Fm.size * 1 := by ring
      _ ≤ 2 * Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) :=
        mul_le_mul_of_nonneg_left hexp (by linarith [Fm.size_positive])
  have hvamp : |v| < M.amp := by
    linarith [hvle, htwo, hamp, Fm.size_positive]
  show M.thr < (stableLayout (StDim N) (stPoint Sq v η)).1 ∧
      |(stableLayout (StDim N) (stPoint Sq v η)).2.1| < M.amp ∧
      ‖(stableLayout (StDim N) (stPoint Sq v η)).2.2 - C.pt‖ < M.slack
  rw [stPoint_layout]
  exact ⟨hthr, hvamp, hη⟩

end Hilbert16.BoxKernels
