import Mathlib.Util.TermReduce
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems

/-!
# The statement of `packet_exponential_monomial`

The type of one declaration of `Hilbert16.Blueprint.FlagCalculus.Symbols`, for the modules below its proof that refer to it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace Packages

/-- The type of `Hilbert16.Blueprint.Packages.packet_exponential_monomial`. -/
def packet_exponential_monomial_wiredStatement : Prop :=
  ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (D : PacketData C)
    (V : PacketPathSupply C D) (γ : Space m),
    Nonempty (MonomialPacket C γ)
