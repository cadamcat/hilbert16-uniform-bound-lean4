import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.CohortRecipeLocalGerm
import Hilbert16.CleanRoom.Tools.JointLawPolynomialOperandSampleGerms
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Registered germ readback on a selected cohort test -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}

/-- Read one retained recipe on the selected family with its registered
history. The local raw representative is read at the same independent
input, and the evaluation keeps the history's working request and band
lifts. Source: `03-separation.tex:91–112,1211–1287`;
`04-calculus.tex:95–109,223–241,288–313,689–711,795–817`. -/
theorem framePolyPayload_registered_localGerm_of_retained_operands
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {D : PacketData (framePolyPayloadCore A p Z)}
    {B : ControlledPacketTests F b (D.plan R).working ι}
    (base : ∀ i, PacketEvaluation (framePolyPayloadCore A p Z) (B.test i))
    (registered : SelectedPayloadHistory D B base) (i : ι)
    {T : PacketTest F n b Q} (old : PacketEvaluation (framePolyPayloadCore A p Z) T)
    (sign : Bool) (j : Fin m) (α : Space j.val) {z : ℂ}
    (occurrence : (PacketAtom.raw (C := framePolyPayloadCore A p Z) sign ⟨j.castSucc, α⟩).OccursAt T z)
    (rooms : ∀ side band, z ∈ (T.geometry.room side band).domain →
      z ∈ ((B.test i).geometry.room side band).domain)
    (input : T.input z = (B.test i).input z)
    (covered : z ∈ old.domain sign ⟨j.castSucc, α⟩)
    (operands : ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α, ∀ e,
      SampleGermCopies ((A.core e).raw sign ⟨j.castSucc, β⟩)
        (old.lift sign j) ((base i).lift sign j) (T.input z)) :
    ∃ evaluation : ∀ t, PacketEvaluation (framePolyPayloadCore A p Z) (B.test t),
      SelectedPayloadHistory D B evaluation ∧ (∀ t, (evaluation t).lift = (base t).lift) ∧
      z ∈ (evaluation i).domain sign ⟨j.castSucc, α⟩ ∧
      ∀ r : RepresentativeAt ((framePolyPayloadCore A p Z).raw sign ⟨j.castSucc, α⟩)
          (old.raw sign ⟨j.castSucc, α⟩).lift (T.input z),
        ∃ q : RepresentativeAt ((framePolyPayloadCore A p Z).raw sign ⟨j.castSucc, α⟩)
            ((evaluation i).raw sign ⟨j.castSucc, α⟩).lift ((B.test i).input z),
          ((framePolyPayloadCore A p Z).raw sign ⟨j.castSucc, α⟩).value r.representative
            =ᶠ[𝓝 (T.input z)]
          ((framePolyPayloadCore A p Z).raw sign ⟨j.castSucc, α⟩).value q.representative := by
  classical
  obtain ⟨selected, lift, domain, germs⟩ :=
    framePolyPayload_localGerm_of_retained_operands A p Z old (base i) sign j α
      occurrence rooms input covered operands
  let evaluation := Function.update base i selected
  have atSample : evaluation i = selected := by
    simp only [evaluation, Function.update_self]
  have marks (t : ι) : (evaluation t).lift = (base t).lift := by
    by_cases h : t = i
    · subst t
      rw [atSample]
      exact lift
    · rw [show evaluation t = base t from Function.update_of_ne h selected base]
  refine ⟨evaluation, selectedPayloadHistory_of_same_mark_evaluation registered
    (fun t => (marks t).symm), marks, ?_⟩
  rw [atSample]
  refine ⟨domain, fun r => ?_⟩
  obtain ⟨q, _⟩ := (selected.raw sign ⟨j.castSucc, α⟩).sample_representative domain
  exact ⟨q, germs r q⟩

#print axioms framePolyPayload_registered_localGerm_of_retained_operands

end Hilbert16.FramePolynomial.ChartRoomAssembly
