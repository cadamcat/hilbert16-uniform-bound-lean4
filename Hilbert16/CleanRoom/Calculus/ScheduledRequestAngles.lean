import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledHeldItems
/-! # The request fixed before numerical angles

The finite request for a numerical precision includes the backstep
and the minimum side weight. Only the join angles can still vary.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–231,407–432,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.PacketRequest

variable {m n k : ℕ} {b : Space n} {R Q W : PacketRequest m n k b}

structure SameExceptAngles (R Q : PacketRequest m n k b) : Prop extends R.SameBeforeCeiling Q where
  backstep : Q.backstep = R.backstep
  minimumSideWeight : Q.minimumSideWeight = R.minimumSideWeight

theorem SameExceptAngles.refl (R : PacketRequest m n k b) : R.SameExceptAngles R :=
  ⟨SameBeforeCeiling.refl _, rfl, rfl⟩

theorem SameExceptAngles.trans (left : R.SameExceptAngles Q) (right : Q.SameExceptAngles W) :
    R.SameExceptAngles W :=
  ⟨left.toSameBeforeCeiling.trans right.toSameBeforeCeiling, right.backstep.trans left.backstep,
    right.minimumSideWeight.trans left.minimumSideWeight⟩

theorem sameExceptAngles_lowerAngles (R : PacketRequest m n k b) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) : R.SameExceptAngles (R.lowerAngles cap positive) :=
  ⟨R.sameBeforeCeiling_lowerAngles cap positive, rfl, rfl⟩

def unitAngles (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with maximumJoinEpsilon := fun _ => 1, maximumJoinEpsilon_positive := fun _ => one_pos }

theorem SameExceptAngles.unitAngles_eq (same : R.SameExceptAngles Q) : Q.unitAngles = R.unitAngles := by
  cases R
  cases Q
  obtain ⟨old, back, side⟩ := same
  cases old
  try dsimp only at *
  subst_vars
  rfl

#print axioms SameExceptAngles.unitAngles_eq
#print axioms sameExceptAngles_lowerAngles

end Hilbert16.Blueprint.PacketRequest
