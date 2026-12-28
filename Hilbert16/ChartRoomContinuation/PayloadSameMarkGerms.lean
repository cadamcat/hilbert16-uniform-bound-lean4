import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.PayloadRawCopies
import Hilbert16.ChartRoomContinuation.SampleRawGerms
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.Retest.FormalArray
/-! # Payload raw germs at retained band marks -/

set_option autoImplicit false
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

/-- Keeping the band marks identifies the nonterminal sample germs of any
payload. Its ordinary terminal raws do not require a fixed terminal mark.
Source: `04-calculus.tex:95–109,223–241,245–313,663–694`. -/
theorem framePolyPayload_rawSampleGerms_of_marks (A : PacketTuple C s) (p : PacketPolynomial s)
    (Z : ItemDomainLists m n b)
    (Ev : PacketEvaluation (framePolyPayloadCore A p Z) old)
    (base : PacketEvaluation (framePolyPayloadCore A p Z) next)
    (atoms : List (PacketAtom (framePolyPayloadCore A p Z))) (z : ℂ)
    (marks : Ev.lift = base.lift) : RawSampleGerms Ev base atoms z := by
  intro sign α
  rcases α with ⟨d, α⟩
  induction d using Fin.lastCases with
  | last =>
    intro _ _ _ r
    obtain ⟨copy, tag, domain, value⟩ := framePolyPayload_terminal_rawCopies A p Z sign α
      (base.raw sign (PacketLabel.leaf m α)).lift r.representative
    exact ⟨⟨copy, domain.symm ▸ r.contains, tag⟩, Filter.EventuallyEq.of_eq value.symm⟩
  | cast j =>
    intro _ _ _ r
    have same := (Ev.raw_lift sign j α).trans
      ((congrFun (congrFun marks sign) j).trans (base.raw_lift sign j α).symm)
    exact ⟨⟨r.representative, r.contains, r.same_lift.trans same⟩, Filter.EventuallyEq.rfl⟩

#print axioms framePolyPayload_rawSampleGerms_of_marks

end Hilbert16.FramePolynomial.ChartRoomAssembly
