import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.EarlierFamilyTests
import Hilbert16.CleanRoom.Calculus.ExactAnchors
import Hilbert16.CleanRoom.Calculus.PathCalibrationWindow
/-! # Exact reads of the clipped path window -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

/-- The window read of a test keeps its calibration and all its actual
input functions. In particular every clock-free history comparison gives
its original value, and the physical cut is identical.
Source: `02-flags.tex:288–336`; `04-calculus.tex:46–57,795–797`. -/
theorem certifiedPathWindow_atEarlier (T : PacketTest F n b R) {s : ℝ} (s0 : 0 < s)
    (explicit : ExplicitRulesTo T.path (T.workingAnchor - R.backstep)) :
    let V := testAtEarlier T s0
    CertifiedPathWindow T V ∧ V.path.referenceLog = T.path.referenceLog ∧ V.path.rate = T.path.rate ∧
      V.path.referenceBackground = T.path.referenceBackground ∧ V.ordinary = T.ordinary ∧ V.input = T.input ∧
      V.workingAnchor - (JointGrowth.withBackstep R s s0).backstep = T.workingAnchor - R.backstep ∧
      ∀ e : RateExpression m, e.ClockFree → ∀ u, e.eval V.path u = e.eval T.path u := by
  obtain ⟨column, tuning, held⟩ := exists_pathCalibrationAt explicit
  have shifted := held.testAtEarlier T s0
  refine ⟨⟨rfl, earlierAnchor_le T s, earlierAnchor_close T s0, column, tuning, held, shifted.1⟩,
    rfl, rfl, rfl, rfl, rfl, testAtEarlier_cut T s0, fun e clock u => ?_⟩
  exact rateEval_eq_of_at (P := (testAtEarlier T s0).path) (Q := T.path) (u := u)
    (fun _ => rfl) (fun _ => rfl) e clock

#print axioms certifiedPathWindow_atEarlier

end Hilbert16.CleanRoom
