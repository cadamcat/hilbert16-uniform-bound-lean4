import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L2Sep
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogField
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogSpec
/-!
# Cell specs from actual region points in the bounded-slope regime

The cell slope center is the signed amplitude at an actual region point;
its sign is chosen by the sign of the center, and its separation comes
from the frame rate margin. The caller supplies the analytic room data.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The sign of a slope center, as a rational. -/
def l2CellSign (A0c : ℝ) : ℚ := if 0 ≤ A0c then 1 else -1

/-- The cell sign signs a nonzero center. -/
theorem l2CellSign_spec (A0c : ℝ) (hA0 : A0c ≠ 0) :
    ((l2CellSign A0c : ℚ) : ℝ) * |A0c| = A0c := by
  unfold l2CellSign
  split_ifs with h
  · simp only [Rat.cast_one, one_mul]
    exact abs_of_nonneg h
  · simp only [Rat.cast_neg, Rat.cast_one]
    have habs : |A0c| = -A0c := abs_of_neg (lt_of_not_ge h)
    linarith

/-- Cell specs from actual region points. -/
def l2CellSpec (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (cs : ℝ) (hcs : 0 < cs)
    (x : Space (a + 2)) (hx : x ∈ P.region)
    (hA : cs ≤ |N.amplitude (fun i => x (Fin.castAdd 2 i))|)
    (Amax : ℝ) (hAmax : 0 < Amax)
    (stateRadius parameterRadius profileRadius : ℝ)
    (hsR : 0 < stateRadius) (hpR : 0 < parameterRadius) (hprR : 0 < profileRadius)
    (parameterCenter : Space (N.factor.ordinaryCount + 1))
    (room : ∀ (E : ComplexSpace
        (leftCount (l2LeftSet C N (signedAmp C N (fun i => x (Fin.castAdd 2 i))))))
      (H : ComplexSpace
        (rightCount (l2LeftSet C N (signedAmp C N (fun i => x (Fin.castAdd 2 i))))))
      (z : ℂ) (η : ComplexSpace (N.factor.ordinaryCount + 1)),
      ‖E‖ < profileRadius → ‖H‖ < profileRadius → ‖z‖ < stateRadius →
      ‖η - complexify parameterCenter‖ < parameterRadius →
        Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η ∈
          (logField
            (partitionEquiv
              (l2LeftSet C N (signedAmp C N (fun i => x (Fin.castAdd 2 i)))))
            N.profiles.statePower N.factor.field Amax hAmax).domain) :
    LogSpecData
      (leftCount (l2LeftSet C N (signedAmp C N (fun i => x (Fin.castAdd 2 i)))))
      (rightCount (l2LeftSet C N (signedAmp C N (fun i => x (Fin.castAdd 2 i)))))
      N.profiles.count N.factor.ordinaryCount :=
  have hsign : |(C.sign : ℝ)| = 1 := by
    rcases C.sign_cases with h | h <;> simp [h]
  have habs : |signedAmp C N (fun i => x (Fin.castAdd 2 i))| =
      |N.amplitude (fun i => x (Fin.castAdd 2 i))| := by
    simp only [signedAmp, abs_mul, hsign, one_mul]
  have hpos : 0 < |signedAmp C N (fun i => x (Fin.castAdd 2 i))| := by
    rw [habs]
    exact lt_of_lt_of_le hcs hA
  have hA0 : signedAmp C N (fun i => x (Fin.castAdd 2 i)) ≠ 0 :=
    abs_pos.mp hpos
  l2SpecData C N (l2CellSign _) _ (l2CellSign_spec _ hA0) hA0
    (l2Margin F cs) (l2Margin_pos F hcs)
    (l2sep_at_region_point C N F hfit hm hc hcs.le x hx hA)
    Amax hAmax stateRadius parameterRadius profileRadius hsR hpR hprR
    parameterCenter room

#print axioms l2CellSign_spec

end Hilbert16.TerminalAnnuli
