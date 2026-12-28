import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawNativeLaterDemand
/-! # The ceilings of previously selected polynomial joins -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R U W : PacketRequest m n k b}

/-- Keep the previous requested ceiling at retained joins and use the
fresh source's ceiling at the other levels. The actual angle of a
previously selected join is a separate constraint on a source test.
Source: 03-separation.tex:106–109,142–147,191–205,1107–1115;
04-calculus.tex:34–77,494–537. -/
def requestWithRetainedCeilings (previous current : PacketRequest m n k b) : PacketRequest m n k b :=
  { current with
    maximumJoinEpsilon := fun j =>
      if j ∈ previous.retainedJoins then previous.maximumJoinEpsilon j else current.maximumJoinEpsilon j
    maximumJoinEpsilon_positive := fun j => by
      split
      · exact previous.maximumJoinEpsilon_positive j
      · exact current.maximumJoinEpsilon_positive j }

end Hilbert16.CleanRoom.JointGrowth
