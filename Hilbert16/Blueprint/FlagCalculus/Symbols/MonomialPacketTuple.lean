import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `monomialPacketTuple`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Symbols`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Packages

end Packages

/-- A constructed monomial is an input of the raw polynomial calculus on the
same actual free regime and the same current backgrounds. -/
def monomialPacketTuple (C : PacketCore Tag F n b) (D : PacketData C)
    (V : PacketPathSupply C D) {γ : Space m} (M : MonomialPacket C γ) : PacketTuple C 2 where
  core := Fin.cases C (fun _ => M.core)
  data := Fin.cases D (fun _ => M.data)
  path_supply := Fin.cases V (fun _ => M.path_supply)
  backgroundAtlas := Fin.cases rfl (fun _ => M.actual.restriction.backgroundAtlas)
  background := Fin.cases rfl (fun _ => M.actual.restriction.background)
  logarithm := Fin.cases rfl (fun _ => M.actual.restriction.logarithm)
  lift := Fin.cases rfl (fun _ => M.actual.restriction.lift)
  free_domain := Fin.cases rfl (fun _ => M.free_domain)
