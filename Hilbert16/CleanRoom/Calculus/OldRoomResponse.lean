import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Evaluating an old chart on its already prepared room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The trial functions, their flag determinations and quantitative
controls use a fixed working request and its prescribed comparisons.
Source: `04-calculus.tex:46–77,751–786,839–855`. -/
structure OldRoomTrials (C : PacketCore Tag F n b) (working : PacketRequest m n k b)
    (rates : List (RateExpression m)) (ι : Type) where
  tests : ControlledPacketTests F b working ι
  flags : ∀ i, PacketFlagEvaluation C (tests.test i)
  covers : tests.Covers rates
  taylor : OrdinaryTaylorControl tests working.taylorOrder

/-- The trial inputs use the selected law's exact prepared plan and
admitted room. The old datum chooses the full evaluation and its
differentiated bounds. Source: `04-calculus.tex:46–77,93–122,814–819,839–855`. -/
structure OldRoomRequest (law : ComplexDatumLaw C)
    (request prepared : PacketRequest m n k b) (ι : Type) where
  ready : law.choose_spec.1.some.ready request prepared
  source : OldRoomTrials C (law.choose.plan prepared).working (law.choose.plan prepared).comparisons ι
  rooms : law.choose_spec.1.some.rooms.familyRoom prepared ι source.tests

namespace OldRoomRequest

variable {law : ComplexDatumLaw C} {request prepared : PacketRequest m n k b} {ι : Type}
  (Q : OldRoomRequest law request prepared ι)

def tests := Q.source.tests

def flags := Q.source.flags

/-- The old law admits these explicitly controlled angular inputs in
the prepared room. Source: `04-calculus.tex:46–77,839–855`. -/
def ofAngular (ready : law.choose_spec.1.some.ready request prepared)
    (source : OldRoomTrials C (law.choose.plan prepared).working (law.choose.plan prepared).comparisons ι)
    (admission : law.choose.Admits prepared source.tests) : OldRoomRequest law request prepared ι :=
  ⟨ready, source, law.choose_spec.1.some.rooms.selected_angular prepared ι source.tests admission source.flags⟩

private def choices := law.choose_spec.1.some.controlled_response request prepared
  Q.ready ι Q.tests Q.flags Q.source.covers Q.rooms Q.source.taylor

/-- All members are read from this one response of the selected
datum's law. Source: `04-calculus.tex:46–77,93–122,839–855`. -/
def response : FlagPacketResponse Q.tests Q.flags := Q.choices.choose

theorem accepted :
    law.choose_spec.1.some.evaluations.accepts prepared ι Q.response.family Q.response.evaluation :=
  Q.choices.choose_spec.1

theorem ordinary (i : ι) : (Q.response.family.test i).ordinary = (Q.tests.test i).ordinary :=
  Q.choices.choose_spec.2.2.2.1 i

theorem cuts : PlannedCuts (law.choose.plan prepared) Q.response :=
  Q.choices.choose_spec.2.2.2.2.2.1

include Q in
theorem refines : request.Refines (law.choose.plan prepared).working :=
  law.choose_spec.1.some.refines request prepared Q.ready

/-- Restrict the actual family and its differentiated estimates
to the one member without changing its test or evaluation.
Source: `04-calculus.tex:46–77,839–855`. -/
def stateAt (i : ι) : PacketPathState C where
  request := (law.choose.plan prepared).working
  family := Q.response.family.reindex (fun _ : Unit => i)
  evaluation := fun _ => Q.response.evaluation i
  bounds := Q.response.bounds.reindex (fun _ : Unit => i)

end OldRoomRequest

#print axioms OldRoomRequest.response
#print axioms OldRoomRequest.accepted
#print axioms OldRoomRequest.ordinary
#print axioms OldRoomRequest.cuts
#print axioms OldRoomRequest.stateAt

end Hilbert16.CleanRoom
