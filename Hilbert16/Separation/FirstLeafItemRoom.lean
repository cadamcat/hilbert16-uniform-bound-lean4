import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FirstLeafBackgroundDomains
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.TerminalRequestAt
/-!
# A room inside the item domains of the first-leaf chain

The requests of the first-leaf chain (the first-band request, the child requests at the bands
before the last, at the leaf's exponent and at the earlier children below it, and the terminal
request) add finitely many transitions and labels, each the same for every parent request. A
composite core evaluates them on finitely many base domains (`PacketCore.transitionDomains`,
`labelDomains`, `useDomains`), neighbourhoods of the germ; a room fitting the chain lies in all of
them and in the background atlas domains of the prescribed leaf visits.
Source: 03-separation.tex:91–98,1065–1116,1146–1162,1211–1224; 04-calculus.tex:46–77,280–313.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- `K` lies in every item domain that a request of the first-leaf chain of `ν` adds beyond its
parent request: the first-band request, the child request at each band before the last at the
leaf's exponent or at an earlier child below it (any parent request and join precision), and
the terminal request at the last band (any parent request and room).
Source: 03-separation.tex:91–98,1065–1116,1146–1162,1211–1224; 04-calculus.tex:46–77,280–313. -/
def FirstLeafItemRoom (C : PacketCore Tag F n b) (ν : Retest.FlagExponent m)
    (K : Set (ComplexSpace n)) : Prop :=
  (∀ (R : PacketRequest m n k b) (U : Set (ComplexSpace n)),
    PacketRequest.NewItemDomain C R (firstLeafRootRequest F R (exponentCoordinates m ν)) U →
      K ⊆ U) ∧
  (∀ (p : Fin m), p.val + 1 < m → ∀ c : ℝ,
    (c = exponentCoordinates m ν p ∨
      c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p)) →
    ∀ (R : PacketRequest m n k b) (ε : ℝ) (hε : 0 < ε) (U : Set (ComplexSpace n)),
      PacketRequest.NewItemDomain C R
        (childRequestAt C R p (exponentCoordinates m ν) c ε hε) U → K ⊆ U) ∧
  (∀ (R : PacketRequest m n k b) (room : OrdinaryRoom n b) (U : Set (ComplexSpace n)),
    PacketRequest.NewItemDomain C R
      (terminalRequestAt C R (packetLastBand C) (exponentCoordinates m ν)
        (exponentCoordinates m ν (packetLastBand C)) room) U → K ⊆ U) ∧
  Hilbert16.CleanRoom.PacketLeafBackgroundRoom C (exponentCoordinates m ν) K

end Hilbert16.Separation
