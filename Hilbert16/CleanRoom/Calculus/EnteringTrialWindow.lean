import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.RayAgreement
/-! # The numerical window of a trial at two real columns

The reference logarithms at the two real columns depend on the free path
and the ordinary background values there. An unchanged exceptional
constant, a greater side power, and a larger window constant transport the
entering-window inequalities to the trial.
Source: `02-flags.tex:289–364,852–877`; `03-separation.tex:149–172`;
`04-calculus.tex:101–127,795–812`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.CleanRoom.ScaleLoss

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}
  (G : AngularGeometry P) (H : AngularGeometry Q)

private theorem enteringExceptional_eq_of_mark {j : Fin m} (positive : 0 < j.val)
    (mark : Q.uncappedAnchor ⟨j.val - 1, by omega⟩ = P.uncappedAnchor ⟨j.val - 1, by omega⟩) :
    Q.enteringExceptional j = P.enteringExceptional j := by
  simp only [FreePath.enteringExceptional, dif_pos positive, FreePath.exceptional, mark]

/-- At the two matched columns the trial retains the active condition and
the reference-logarithm window of the entering band. Matching slopes is
needed for the contour receipt at the target, but the window only uses
the values. -/
theorem entering_trial_window_of_matched_columns (j : Fin m) (positive : 0 < j.val)
    {u v Cw Cw' : ℝ} (started : G.commonStart < u)
    (pastU : Q.start < u) (pastV : P.start < v) (trialPastV : Q.start < v)
    (free : Q.freeLog = P.freeLog)
    (column : Q.referenceBackground u = P.referenceBackground u)
    (target : Q.referenceBackground v = P.referenceBackground v)
    (cap : Q.uncappedAnchor ⟨j.val - 1, by omega⟩ = P.uncappedAnchor ⟨j.val - 1, by omega⟩)
    (side : G.sidePower ≤ H.sidePower) (windowConstant : Cw ≤ Cw')
    (active : P.scale j u / Real.rpow (P.referenceLog j u) (G.sidePower + 3) < P.enteringExceptional j)
    (window : |P.referenceLog ⟨j.val - 1, by omega⟩ v - P.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
      Cw * Real.log (2 + P.enteringExceptional j)) :
    Q.scale j u / Real.rpow (Q.referenceLog j u) (H.sidePower + 3) < Q.enteringExceptional j ∧
      |Q.referenceLog ⟨j.val - 1, by omega⟩ v - Q.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
        Cw' * Real.log (2 + Q.enteringExceptional j) := by
  have logU := referenceLog_eq_at free column pastU (G.path_start.trans_lt started)
  have logV := referenceLog_eq_at free target trialPastV pastV
  have exc := enteringExceptional_eq_of_mark positive cap
  have start : (G.room true j).start < u := by rwa [G.common_start]
  have logLarge := G.reference_positive true j j u start
  have denominator : Real.rpow (P.referenceLog j u) (G.sidePower + 3) ≤
      Real.rpow (P.referenceLog j u) (H.sidePower + 3) :=
    Real.rpow_le_rpow_of_exponent_le logLarge.le (by linarith only [side])
  have scale : Q.scale j u = P.scale j u := congrArg Real.exp (logU j)
  refine ⟨?_, ?_⟩
  · rw [scale, logU, exc]
    exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.rpow_pos_of_pos (zero_lt_one.trans logLarge) _) denominator).trans_lt active
  · rw [logU, logV, exc]
    exact window.trans (mul_le_mul_of_nonneg_right windowConstant (Real.log_nonneg (by
      linarith [enteringExceptional_nonneg P j])))

#print axioms entering_trial_window_of_matched_columns

end Hilbert16.CleanRoom
