import Hilbert16.Blueprint.FlagCalculus.Differentiation
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Step
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.Tails
/-!
# Owning derivative symbols

For a free node the symbol `D log W_i` is a constant on every current room.
For a dependent node its tail is constructed by increasing total derivative
order and, at a fixed order, by descending band index, solving the highest
background derivatives with the positive-order inverse of `I - E_j`.
Source: 04-calculus.tex:356–390.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- Own-band tail trees of all logarithmic derivative symbols.
Source: 04-calculus.tex:356–390. -/
theorem packet_owning_derivative_symbols_proof
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (D : PacketData C) :
    PacketPathSupply C D → Nonempty (OwningDerivativeSymbols C) :=
  fun _ => ⟨fun i slot => (Hilbert16.OwningSymbols.symbolTail_all C D i slot).some.toSymbol⟩

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.Blueprint.Packages.packet_owning_derivative_symbols_proof
