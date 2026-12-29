import Hilbert16.Blueprint.FlagCalculus.InterpolationTests
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.History
import Hilbert16.ImplicitRoots.Defects
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.CleanRoom.Calculus.HistoryResidual
/-! # The prescribed composite ordinary jets for broad comparison tests -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {R : PacketRequest m n k b} (T : PacketTest F n b R) (branch : Space (n + k) → Space q)

/-- Append exactly the real unknown branch evaluated on the original
source path, keeping the old independent real reference.
Source: `04-calculus.tex:831–855`. -/
def compositeOldReference (t : ℝ) : Space (n + q) :=
  Fin.append (T.ordinary.real_reference t) (branch (packetRealSourcePath T t))

end Hilbert16.CleanRoom
