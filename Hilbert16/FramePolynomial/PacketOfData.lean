import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Frame polynomial packets from their selected data

Source: 03-separation.tex:149–204; 04-calculus.tex:245–313,407–429.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Keep the selected polynomial core, data and path supply as one packet.
Source: 03-separation.tex:149–204; 04-calculus.tex:245–313,407–429. -/
def framePolyPacketOfData {C : PacketCore Tag F n b} (A : PacketTuple C s)
    (p : PacketPolynomial s) (data : PacketData (framePolyCore A p))
    (supply : PacketPathSupply (framePolyCore A p) data) : FramePolynomialPacket A p where
  core := framePolyCore A p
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
