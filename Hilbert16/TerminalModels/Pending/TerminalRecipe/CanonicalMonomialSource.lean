import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.ExponentialMonomial.MonomialOutputBounds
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

end Hilbert16.TerminalModels.TerminalRecipe
