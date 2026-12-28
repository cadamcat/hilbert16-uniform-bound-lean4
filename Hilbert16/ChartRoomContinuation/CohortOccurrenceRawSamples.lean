import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.CohortRecipeLocalGerm
import Hilbert16.ChartRoomContinuation.PayloadSameMarkGerms
import Hilbert16.ChartRoomContinuation.SampleRawGerms
import Hilbert16.CleanRoom.Tools.JointLawPolynomialOperandSampleGerms
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.SourceRequirements
/-! # The finite raw germs of a selected polynomial sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b}
  {T : PacketTest F n b Q} {U : PacketTest F n b R}

/-- Each occurring nonterminal raw uses the finite operand prefixes of
its polynomial formula. The terminal raws use their ordinary coefficient
at the same input. Source: `04-calculus.tex:95–109,223–241,245–313`. -/
theorem framePolyPayload_rawSampleGerms_of_occurring_operands
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (old : PacketEvaluation (framePolyPayloadCore A p Z) T)
    (base : PacketEvaluation (framePolyPayloadCore A p Z) U)
    (atoms : List (PacketAtom (framePolyPayloadCore A p Z))) {z : ℂ}
    (occurs : ∀ a ∈ atoms, a.OccursAt T z)
    (operands : ∀ sign (j : Fin m) (α : Space j.val),
      (PacketAtom.raw (C := framePolyPayloadCore A p Z) sign ⟨j.castSucc, α⟩).OccursAt T z →
      z ∈ old.domain sign ⟨j.castSucc, α⟩ →
      ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α, ∀ e,
        SampleGermCopies ((A.core e).raw sign ⟨j.castSucc, β⟩)
          (old.lift sign j) (base.lift sign j) (T.input z)) : RawSampleGerms old base atoms z := by
  intro sign label
  rcases label with ⟨d, α⟩
  induction d using Fin.lastCases with
  | last =>
    intro _ _ _ r
    obtain ⟨q, tag, domain, value⟩ := framePolyPayload_terminal_rawCopies A p Z sign α
      (base.raw sign (PacketLabel.leaf m α)).lift r.representative
    exact ⟨⟨q, domain.symm ▸ r.contains, tag⟩, EventuallyEq.of_eq value.symm⟩
  | cast j =>
    intro listed covered
    change SampleGermCopies ((framePolyPayloadCore A p Z).raw sign ⟨j.castSucc, α⟩)
      (old.raw sign ⟨j.castSucc, α⟩).lift (base.raw sign ⟨j.castSucc, α⟩).lift (T.input z)
    rw [old.raw_lift, base.raw_lift]
    exact framePoly_nonterminal_sampleGermCopies A p sign j α _ _ _
      (operands sign j α (occurs _ listed) covered)

#print axioms framePolyPayload_rawSampleGerms_of_occurring_operands

end Hilbert16.FramePolynomial.ChartRoomAssembly
