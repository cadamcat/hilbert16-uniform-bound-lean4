import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.UnboundedFloorReplay
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The normalized scalar at the original directional hits -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y : Endpoint source}

/-- The division formula is exactly the original scalar divided by
its leading monomial, evaluated at the same independent inputs. -/
theorem Endpoint.division_value (X : Endpoint source) (i : Fin (X.d+1))
    (nz : ¬ (X.slots i).core.tree.array.IsZero) (x : Space (X.n+X.k)) :
    X.history.value (X.division i nz) x =
      (X.slots i).value x / X.field.monomial (X.firstExponent i nz) x := by
  apply (eq_div_iff (Real.exp_ne_zero _)).mpr
  simp only [StageHistory.value,PacketFormula.value,Endpoint.division,PacketFormula.eval,
    RealPacketField.monomial,Endpoint.field]
  rw [mul_assoc,← Real.exp_add]
  simp [Finset.sum_neg_distrib]

namespace InductionCases

/-- The parent in the normalized-direction receipt is the actual
ancestor just before the two directional instructions. -/
theorem axis.slotCount {i : Fin (X.d+1)} {p : ℕ} {z : Fin Y.n}
    (h : axis X i p Y z) : Y.d = X.d+1 := by
  obtain ⟨prior,_,norm,_,nz,c,L,steps⟩ := h
  obtain ⟨Tag,M,K,N,d,G,b,U,B,H,old,count,j,hn,c',L',parent,steps'⟩ := norm.1
  let X' := H.endpoint
  have length : X'.path.length = X.path.length := by
    have e := congrArg List.length (steps'.symm.trans steps)
    simp only [List.length_append,List.length_cons,List.length_nil,Endpoint.instructions,
      List.length_map] at e
    dsimp [X']
    omega
  have same : X' = X := by
    exact old.atStep_length.symm.trans ((congrArg Y.atStep length).trans prior.atStep_length)
  rw [← same]
  exact count

/-- Reading the last slot of the directional chart at a physical hit
gives the original sample divided by its own leading monomial. -/
theorem axis.normalized_samples {i : Fin (X.d+1)} {p : ℕ} {z : Fin Y.n}
    (h : axis X i p Y z) :
    ∃ nz : ¬ (X.slots i).core.tree.array.IsZero, ∀ a,
      Y.samples (Fin.last Y.d) a =
        X.samples i (X.indexAt Y h.1 a) / X.leadingSize i nz (X.indexAt Y h.1 a) := by
  have count := h.slotCount
  obtain ⟨B,plain,hits,_,_,_⟩ := axis_segment h
  obtain ⟨prior,_,_,_,nz,c,L,steps⟩ := h
  refine ⟨nz,fun a => ?_⟩
  have stored : Y.instructions[X.instructions.length]? = some (.absorb (X.division i nz)) := by
    rw [steps,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have read := prior.stored (X.division i nz) stored (Fin.last Y.d) count _
    (Y.anchors.admissible a)
  have anchor := hits.exact_hit a
  rw [plain.input,plain.index] at anchor
  change X.inputAt Y prior (Y.anchors.point a) = X.anchors.point (X.indexAt Y prior a) at anchor
  change (Y.slots (Fin.last Y.d)).value (Y.anchors.point a) = _
  rw [read,anchor,X.division_value]
  rfl

end InductionCases

#print axioms Endpoint.division_value
#print axioms InductionCases.axis.normalized_samples

end Hilbert16.CleanRoom
