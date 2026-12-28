import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialPacket
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # A current monomial and its real field selected together -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A full-room canonical current monomial with the real field on its exact
packet core, data and selected histories.
Source: `04-calculus.tex:315–354`; `11-counting.tex:872–879`. -/
structure CanonicalMonomialSource {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (exponent : Space m) where
  packet : MonomialPacket P.core exponent
  full_room : packet.core.realDomain = P.core.realDomain
  taylor_unit : packet.formalUnit = Hilbert16.ExponentialMonomial.taylorUnit P.core exponent
  construction : MonomialFieldConstruction P exponent packet

/-- The canonical monomial packet and its actual real operand are constructed
from the original packet data in one selection. All later normalization steps
can retain this same packet and its Taylor unit.
Source: `04-calculus.tex:315–354`; `11-counting.tex:872–879`. -/
def canonicalMonomialSource {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (exponent : Space m) : CanonicalMonomialSource P exponent := by
  let supplied := Hilbert16.ExponentialMonomial.monomialPacket_full_room_taylorUnit
    P.core P.data exponent
  let M := Classical.choose supplied
  have hM := Classical.choose_spec supplied
  exact
    { packet := M
      full_room := hM.1
      taylor_unit := hM.2
      construction := canonicalMonomialConstruction P exponent M hM.2 }

end Hilbert16.TerminalModels.TerminalRecipe
