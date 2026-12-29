import Hilbert16.ChartRoomContinuation.PayloadRawCopies
import Hilbert16.ChartRoomContinuation.SampleRawGerms
/-! # Payload raw germs at retained band marks -/

noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R S : PacketRequest m n k b}
  {old : PacketTest F n b R} {next : PacketTest F n b S}

/-- Ordinary terminal coefficients use the same local function at every mark.
Source: `04-calculus.tex:95–109,245–313`. -/
theorem framePolyPayload_terminal_rawCopies (A : PacketTuple C s) (p : PacketPolynomial s)
    (Z : ItemDomainLists m n b) (sign : Bool) (ν : Space m) :
    RawRepresentativeCopies ((framePolyPayloadCore A p Z).raw sign (PacketLabel.leaf m ν)) := by
  change RawRepresentativeCopies (polyOrdinaryTerminalRaw A p sign (PacketLabel.leaf m ν))
  rw [polyOrdinaryTerminalRaw_leaf]
  intro mark r
  exact ⟨mark, rfl, rfl, rfl⟩

end Hilbert16.FramePolynomial.ChartRoomAssembly
