import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.CohortRecipeOccurrence
import Hilbert16.ChartRoomContinuation.SampleRawGerms
import Hilbert16.ChartRoomContinuation.SelectedPayloadHistories
import Hilbert16.CleanRoom.Tools.JointLawPolynomialOperandSampleGerms
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Local germs of selected cohort recipes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b}
  {T : PacketTest F n b Q} {U : PacketTest F n b R}

/-- The selected test reads one nonterminal recipe on its angular room.
Matching the operand germs on the finite source fiber gives the same raw
at the same independent input and at the selected mark. Existing
requested coverage is retained when the local representative is added.
Source: `04-calculus.tex:95–109,223–241,245–313,689–711,795–817`. -/
theorem framePolyPayload_localGerm_of_retained_operands
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (old : PacketEvaluation (framePolyPayloadCore A p Z) T)
    (base : PacketEvaluation (framePolyPayloadCore A p Z) U)
    (sign : Bool) (j : Fin m) (α : Space j.val) {z : ℂ}
    (occurrence : (PacketAtom.raw (C := framePolyPayloadCore A p Z) sign ⟨j.castSucc, α⟩).OccursAt T z)
    (rooms : ∀ side band, z ∈ (T.geometry.room side band).domain →
      z ∈ (U.geometry.room side band).domain)
    (input : T.input z = U.input z)
    (covered : z ∈ old.domain sign ⟨j.castSucc, α⟩)
    (operands : ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α, ∀ e,
      SampleGermCopies ((A.core e).raw sign ⟨j.castSucc, β⟩)
        (old.lift sign j) (base.lift sign j) (T.input z)) :
    ∃ selected : PacketEvaluation (framePolyPayloadCore A p Z) U,
      selected.lift = base.lift ∧ z ∈ selected.domain sign ⟨j.castSucc, α⟩ ∧
      ∀ (r : RepresentativeAt ((framePolyPayloadCore A p Z).raw sign ⟨j.castSucc, α⟩)
          (old.raw sign ⟨j.castSucc, α⟩).lift (T.input z))
        (q : RepresentativeAt ((framePolyPayloadCore A p Z).raw sign ⟨j.castSucc, α⟩)
          (selected.raw sign ⟨j.castSucc, α⟩).lift (U.input z)),
        ((framePolyPayloadCore A p Z).raw sign ⟨j.castSucc, α⟩).value r.representative
          =ᶠ[𝓝 (T.input z)]
        ((framePolyPayloadCore A p Z).raw sign ⟨j.castSucc, α⟩).value q.representative := by
  let core := framePolyPayloadCore A p Z
  let atom : PacketAtom core := .raw sign ⟨j.castSucc, α⟩
  obtain ⟨owner, _, room⟩ := rawSampleOccurrence_nonterminal_owner_room occurrence
  have inside := rooms sign owner room
  have tested : z ∈ U.ordinary.domain ∩ U.path.domain :=
    ⟨(U.room_ordinary_range inside).1, U.geometry.path_domain sign owner inside⟩
  have localCopies : SampleGermCopies (core.raw sign ⟨j.castSucc, α⟩)
      (old.raw sign ⟨j.castSucc, α⟩).lift (base.raw sign ⟨j.castSucc, α⟩).lift (T.input z) := by
    rw [old.raw_lift, base.raw_lift]
    exact framePoly_nonterminal_sampleGermCopies A p sign j α _ _ _ operands
  have copies : RawSampleGerms old base [atom] z := by
    intro side label present
    change PacketAtom.raw (C := core) side label ∈ [.raw sign ⟨j.castSucc, α⟩] at present
    simp only [List.mem_singleton, PacketAtom.raw.injEq] at present
    obtain ⟨rfl, rfl⟩ := present
    intro _
    exact localCopies
  obtain ⟨selected, lift, _, _, _, sample⟩ :=
    packetSample_extendRawAndCutoffs old base [atom] tested input copies
  exact ⟨selected, lift, sample atom (List.mem_singleton_self atom)
    (Or.inl ⟨sign, ⟨j.castSucc, α⟩, rfl⟩) covered⟩

variable {Core : PacketCore Tag F n b} {D : PacketData Core} {ι : Type}

/-- Registering a selected test and its band marks also registers its local
representative readback at those same marks.
Source: `03-separation.tex:91–112,1211–1287`; `04-calculus.tex:239–241,288–313`. -/
theorem selectedPayloadHistory_of_same_mark_evaluation
    {B : ControlledPacketTests F b (D.plan R).working ι}
    {base next : ∀ i, PacketEvaluation Core (B.test i)}
    (history : SelectedPayloadHistory D B base) (marks : ∀ i, (base i).lift = (next i).lift) :
    SelectedPayloadHistory D B next := by
  obtain ⟨supply, registered, growth, receipt⟩ := history
  exact ⟨supply, registered, growth, fun i =>
    ⟨(receipt i).1, (receipt i).2.1, (receipt i).2.2.trans (marks i)⟩⟩

#print axioms framePolyPayload_localGerm_of_retained_operands
#print axioms selectedPayloadHistory_of_same_mark_evaluation

end Hilbert16.FramePolynomial.ChartRoomAssembly
