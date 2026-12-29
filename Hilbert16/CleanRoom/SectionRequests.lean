import Hilbert16.Blueprint.PacketBounds
import Hilbert16.OrdinaryProducers.SectionEval
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorGerms
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftCompare
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthCompare
/-! # Restricted requests with named requirements of their own

A restricted request keeps every demand and control of the pulled-back request, with a list of named
ordinary requirements of its own. Tests and families read no named requirement, so a test of a
restricted request is a test of the pulled-back request, and it is pushed to the old request on the
zero section in the same way.
Source: `03-separation.tex:91–98`; `04-calculus.tex:46–57,1089–1105`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.OrdinaryProducers

variable {m n k : ℕ} {F : FlagSignature m k}

/-- The pulled-back request with given named requirements. -/
def sectionRequest (W : PacketRequest m (n + 1) k (0 : Space (n + 1))) (reqs : List (Set (ComplexSpace n))) :
    PacketRequest m n k (0 : Space n) :=
  { pullbackPacketRequest W with ordinaryDomainRequirements := reqs }

variable {W : PacketRequest m (n + 1) k (0 : Space (n + 1))} {reqs : List (Set (ComplexSpace n))}

end Hilbert16.CleanRoom
