import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Atoms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Continuation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.OperandSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Response
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # The polynomial datum law from its local map transport -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

open Filter Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
  Hilbert16.PacketCalculus.SourceDemand Hilbert16.CleanRoom
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (law : ComplexDatumLaw C)

/-- The captured source lift provides representatives, germs and the same
owning rooms for the local map's finite list of atoms.
Source: `04-calculus.tex:95–109,223–241,245–313`. -/
def RawSampleTransport.ofMap (M : MapSampleTransport (mapping X maps p)) :
    RawSampleTransport X maps p law where
  reads side j a := M.reads (.raw side ⟨j.castSucc,a⟩)
  occurs t side j a z occurrence := M.occurs t (.raw side ⟨j.castSucc,a⟩) z occurrence
  paid Q t E side j a z old :=
    M.paid (prepared X maps p law Q) E (.raw side ⟨j.castSucc,a⟩) z old
  matchRaw := by
    intro R Q ι A E items points cost L held q side j a old listed req
    cases L with
    | mk target family output cov order path history ask test marks freeLog
        jets input start ready bound small geometry poly buffer domains germs =>
      change target = demand X maps p law R at req
      subst target
      refine ⟨output q,HEq.rfl,?_⟩
      let raw : PacketAtom (polyOrdinaryTerminalCore X p) := .raw side ⟨j.castSucc,a⟩
      have inside := raw_owning_room X maps p law (E q) old
      have rooms := held.bands q
      have ordinary := ((family.test q).room_ordinary_range (rooms side j inside)).1
      have paired (c) (hc : c ∈ M.reads raw) : AtomSample (E q) (output q) (points q) c := by
        have ha := listed c hc
        obtain ⟨t,_⟩ := (c.evaluation (output q)).sample_representative (domains q c ha)
        refine ⟨domains q c ha,fun r => ?_⟩
        exact ⟨⟨t.representative,input q ▸ t.contains,t.same_lift⟩,germs q c ha r t⟩
      obtain ⟨there,transfer⟩ := M.matchSample (prepared X maps p law Q) (prepared X maps p law R)
        (E q) (output q) raw (points q) (input q) ordinary rooms old paired
      refine ⟨there,?_⟩
      intro v w
      obtain ⟨q',eq⟩ := transfer v
      exact eq.trans (q'.same_germ ⟨w.representative,input q ▸ w.contains,w.same_lift⟩)

/-- The selected maps and their local atom transport equip the exact
polynomial core with its complex and certified forward laws.
Source: `03-separation.tex:91–112,1211–1287`,
`04-calculus.tex:95–109,223–241,245–313`. -/
theorem core_law_of_map (law : ComplexDatumLaw C)
    (reads : ∀ i, PreparationReadsWords (maps i).prepare) (M : MapSampleTransport (mapping X maps p)) :
    ComplexDatumLaw (polyOrdinaryTerminalCore X p) :=
  core_law X maps p law reads (RawSampleTransport.ofMap X maps p law M)

#print axioms RawSampleTransport.ofMap
#print axioms core_law_of_map

end Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
