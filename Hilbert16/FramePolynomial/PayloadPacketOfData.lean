import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Polynomial payload packets from selected data

Source: 03-separation.tex:149–204; 04-calculus.tex:245–313,407–429.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Retain the same payload core, complete data and selected path supply.
The polynomial's actual central operation and formal series are unchanged.
Source: 03-separation.tex:149–204; 04-calculus.tex:245–313,407–429. -/
def framePolyPayloadPacketOfData {C : PacketCore Tag F n b} (A : PacketTuple C s)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (data : PacketData (framePolyPayloadCore A p Z))
    (supply : PacketPathSupply (framePolyPayloadCore A p Z) data) : FramePolynomialPacket A p where
  core := framePolyPayloadCore A p Z
  data := data
  path_supply := supply
  backgroundAtlas := rfl
  background := rfl
  logarithm := rfl
  lift := rfl
  free_domain := polyOrdinaryTerminalCore_free_domain A p
  actual := { polyOrdinaryCentralOperation A p with
    restriction := { (polyOrdinaryCentralOperation A p).restriction with } }
  formal := polyOrdinaryTerminalCore_formal A p

end Hilbert16.FramePolynomial
