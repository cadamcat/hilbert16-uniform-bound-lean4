import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.FramePolynomial.Pending.OverlayMonoLeft
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Atoms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.GermCopies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Response
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyOccurrenceCoverage
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-! # The finite operands of each nonterminal polynomial sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

open Filter Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
  Hilbert16.PacketCalculus.SourceDemand Hilbert16.CleanRoom
open scoped Topology

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (law : ComplexDatumLaw C)

abbrev operand (R : PacketRequest m n k b) {t : PacketTest F n b (sourcePlan X maps p law R).working}
    (E : PacketEvaluation C t) (i : Fin s) :=
  polyOperandEvaluation X maps p (raised X maps p law R) (sourcePlan X maps p law R).working
    (prepared X maps p law R) E i

theorem operand_domain {R : PacketRequest m n k b}
    {t : PacketTest F n b (sourcePlan X maps p law R).working} (E : PacketEvaluation C t)
    {z : ℂ} {side : Bool} {j : Fin m} {α : Space j.val}
    (old : z ∈ (evaluate X maps p law R E).domain side ⟨j.castSucc, α⟩)
    (β : Space j.val) (used : β ∈ polyRawSourcePrefixes X side p j.castSucc α) (i : Fin s) :
    z ∈ (operand X maps p law R E i).domain side ⟨j.castSucc, β⟩ :=
  polyEvalOfBase_factor X maps p (prepared X maps p law R) E i β used old

theorem raw_owning_room {R : PacketRequest m n k b}
    {t : PacketTest F n b (sourcePlan X maps p law R).working} (E : PacketEvaluation C t)
    {z : ℂ} {side : Bool} {j : Fin m} {α : Space j.val}
    (old : z ∈ (evaluate X maps p law R E).domain side ⟨j.castSucc, α⟩) :
    z ∈ (t.geometry.room side j).domain := by
  have inside : z ∈ polyLabelRoom (t.weaken (to_source X maps p law R)) side ⟨j.castSucc, α⟩ :=
    old.1.1.2
  rw [polyLabelRoom_band, t.weaken_room_of_backstep (to_source X maps p law R) rfl side j] at inside
  exact inside

private theorem operandRegion_of_domains {W : PacketRequest m n k b}
    {t : PacketTest F n b W} (source : ∀ i, PacketEvaluation (X.core i) t)
    {z : ℂ} {side : Bool} {j : Fin m} {α : Space j.val}
    (domains : ∀ β ∈ polyRawSourcePrefixes X side p j.castSucc α, ∀ i,
      z ∈ (source i).domain side ⟨j.castSucc, β⟩) :
    z ∈ polyOperandRegion X p source side ⟨j.castSucc, α⟩ := by
  simp only [polyOperandRegion, Fin.val_castSucc, if_neg j.isLt.ne]
  exact mem_iInter.mpr fun i => mem_iInter.mpr fun β => mem_iInter.mpr fun used => domains β used i

/-- At the returned chart sample, the exact source prefixes supply the
convolution domain and transfer its germ at the original independent input.
Source: `04-calculus.tex:95–109,223–241,245–313`. -/
theorem matchRaw_of_operands {R Q : PacketRequest m n k b}
    {t : PacketTest F n b (sourcePlan X maps p law Q).working}
    {u : PacketTest F n b (sourcePlan X maps p law R).working}
    (E : PacketEvaluation C t) (G : PacketEvaluation C u) (side : Bool) (j : Fin m)
    (α : Space j.val) (z : ℂ)
    (old : z ∈ (evaluate X maps p law Q E).domain side ⟨j.castSucc, α⟩)
    (inside : z ∈ (u.geometry.room side j).domain) (input : u.input z = t.input z)
    (domains : ∀ β ∈ polyRawSourcePrefixes X side p j.castSucc α, ∀ i,
      z ∈ (operand X maps p law R G i).domain side ⟨j.castSucc, β⟩)
    (germs : ∀ β ∈ polyRawSourcePrefixes X side p j.castSucc α, ∀ i,
      Transfers ((X.core i).raw side ⟨j.castSucc, β⟩) (t.input z) (E.lift side j) (G.lift side j)) :
    let a : PacketAtom (polyOrdinaryTerminalCore X p) := .raw side ⟨j.castSucc, α⟩
    z ∈ a.domain (evaluate X maps p law R G) ∧
    ∀ (v : RepresentativeAt a.function (a.evaluation (evaluate X maps p law Q E)).lift (t.input z))
      (w : RepresentativeAt a.function (a.evaluation (evaluate X maps p law R G)).lift (u.input z)),
      a.function.value v.representative =ᶠ[𝓝 (t.input z)] a.function.value w.representative := by
  let V := evaluate X maps p law Q E
  let W := evaluate X maps p law R G
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have before : (V.raw side label).lift = E.lift side j :=
    (V.raw_lift side j α).trans (congrFun (congrFun
      ((mapping X maps p).evaluateOverlay_lift (prepared X maps p law Q) E) side) j)
  have after : (W.raw side label).lift = G.lift side j :=
    (W.raw_lift side j α).trans (congrFun (congrFun
      ((mapping X maps p).evaluateOverlay_lift (prepared X maps p law R) G) side) j)
  have copies := nonterminal_transfers X p side j α (E.lift side j) (G.lift side j) (t.input z) germs
  rw [← before, ← after] at copies
  obtain ⟨v,_⟩ := (V.raw side label).sample_representative old
  obtain ⟨w,eq⟩ := copies v
  have labelRoom : z ∈ polyLabelRoom (u.weaken (to_source X maps p law R)) side label := by
    rw [polyLabelRoom_band, u.weaken_room_of_backstep (to_source X maps p law R) rfl side j]
    exact inside
  refine ⟨⟨⟨⟨⟨(u.room_ordinary_range inside).1, u.geometry.path_domain side j inside⟩, labelRoom⟩,
    ⟨w.representative,input.symm ▸ w.contains,w.same_lift⟩⟩, ?_⟩, ?_⟩
  · apply operandRegion_of_domains X p
    exact domains
  · intro v' w'
    exact (v'.same_germ v).trans (eq.trans
      (w.same_germ ⟨w'.representative,input ▸ w'.contains,w'.same_lift⟩))

#print axioms operand_domain
#print axioms raw_owning_room
#print axioms matchRaw_of_operands

end Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
