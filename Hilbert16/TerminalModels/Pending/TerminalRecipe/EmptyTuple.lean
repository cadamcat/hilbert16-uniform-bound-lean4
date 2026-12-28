import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
/-! # Empty operand tuples on a retained packet core -/

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint

/-- The empty tuple retains the same context and has no operand choices.
Source: `04-calculus.tex:245–313`. -/
def emptyPacketTuple {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) : PacketTuple C 0 where
  core := Fin.elim0
  data := fun j => Fin.elim0 j
  path_supply := fun j => Fin.elim0 j
  backgroundAtlas := fun j => Fin.elim0 j
  background := fun j => Fin.elim0 j
  logarithm := fun j => Fin.elim0 j
  lift := fun j => Fin.elim0 j
  free_domain := fun j => Fin.elim0 j

end Hilbert16.TerminalModels.TerminalRecipe
