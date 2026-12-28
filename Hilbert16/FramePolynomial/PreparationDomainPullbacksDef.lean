import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Finite domain pullbacks of a request preparation

Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:34–77,245–354.
-/

set_option autoImplicit false

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b)

/-- Fixed finite domain lists pull back through a preparation before either
request is chosen. This records generated items, without a room-fit or
uniform return-time assertion. -/
def PreparationDomainPullbacks
    (prepare : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∀ Y : ItemDomainLists m n b, ∃ Z : ItemDomainLists m n b,
    ∀ (K L : PacketRequest m n k b) (U : Set (ComplexSpace n)),
      PacketRequest.NewBaseItemDomain C Y (prepare K) (prepare L) U →
      PacketRequest.NewBaseItemDomain C Z K L U

end Hilbert16.FramePolynomial
