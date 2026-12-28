import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.JointFrameLists
import Hilbert16.RawPackets.Pending.JointFrameListsFacts
import Hilbert16.RawPackets.Pending.JointFrameListsOpen
/-! # The core of a joint frame context

The context core with the members' item domains added to its item lists (`jointTransitionDomains`,
`jointLabelDomains`, `jointUseDomains`); its atlas, frame, real data and cutoffs are the context's.
A room that fits a request in this core fits it in the context core and in every member core.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77; 11-counting.tex:838–871. -/

noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The context core `C` with the item domains of the member cores `M i` in its item lists.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77; 11-counting.tex:838–871. -/
def jointFrameCore {β : Type} [Fintype β] (C : PacketCore Tag F n b)
    (M : β → PacketCore Tag F n b) : PacketCore Tag F n b :=
  { C with
    transitionDomains := jointTransitionDomains C M
    labelDomains := jointLabelDomains C M
    useDomains := jointUseDomains C M
    transitionDomains_nhds := (jointFrameLists_facts C M).1
    labelDomains_nhds := (jointFrameLists_facts C M).2.1
    useDomains_nhds := (jointFrameLists_facts C M).2.2.1
    transitionDomains_open := (jointFrameLists_open C M).1
    labelDomains_open := (jointFrameLists_open C M).2.1
    useDomains_open := (jointFrameLists_open C M).2.2
    transitionDomains_budget := (jointFrameLists_facts C M).2.2.2 }

end Hilbert16.RawPackets
