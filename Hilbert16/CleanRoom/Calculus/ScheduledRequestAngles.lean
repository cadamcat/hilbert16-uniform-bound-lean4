import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedInitialReserveClass
/-! # The request fixed before numerical angles

The finite request for a numerical precision includes the backstep
and the minimum side weight. Only the join angles can still vary.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–231,407–432,505–537`. -/

noncomputable section

namespace Hilbert16.Blueprint.PacketRequest

variable {m n k : ℕ} {b : Space n} {R Q W : PacketRequest m n k b}

structure SameExceptAngles (R Q : PacketRequest m n k b) : Prop extends R.SameBeforeCeiling Q where
  backstep : Q.backstep = R.backstep
  minimumSideWeight : Q.minimumSideWeight = R.minimumSideWeight

def unitAngles (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with maximumJoinEpsilon := fun _ => 1, maximumJoinEpsilon_positive := fun _ => one_pos }

end Hilbert16.Blueprint.PacketRequest
