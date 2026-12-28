import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The later atlas of an actual zero-prefix operational tail -/

noncomputable section

namespace Hilbert16.InversePackets

open Hilbert16.Blueprint Hilbert16.OwningSymbols

/-- Keep the original tree, raws and ordinary coefficients at the actual
starting band. Earlier exponents vanish by the operational prefix support.
Source: 04-calculus.tex:95–127,245–313,356–402. -/
def operationalLaterTailAtlas {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {p : Fin m} {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p 0 g) : LaterTailAtlas Tag F n b p.castSucc where
  tree := T.atlas.tree
  raw := T.atlas.raw
  raw_independent := fun sign α _ => T.atlas.raw_independent sign α
  earlier_zero := by
    intro sign ν hν j hj
    simpa using T.prefix_support sign ν hν j hj
  coefficient := T.atlas.coefficient
  terminal_identity := fun sign ν r x _ => T.atlas.terminal_identity sign ν r x
  absent_raw := fun sign j α a _ => T.atlas.absent_raw sign j α a

end Hilbert16.InversePackets
