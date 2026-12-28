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
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The original scalar on the normalized directional chart

The stored division and affine change retain the actual physical hit.
The normalized value there is exactly the original scalar divided
by its first monomial, on the same original clock.
Source: `05-elimination.tex:687–719,836–865`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y : Endpoint source} {i : Fin (X.d+1)} {z : Fin Y.n} {r : ℕ}

/-- The selected directional chart has precisely one more stored
slot than its parent. -/
theorem axis_count (h : axis X i r Y z) : Y.d = X.d+1 := by
  obtain ⟨prior,_,normalized,_,nz,c,L,steps⟩ := h
  apply Reached.elim normalized.1
  intro U hU
  obtain ⟨earlier,count,j,nz',c',L',parent,steps'⟩ := hU
  have len : U.instructions.length = X.instructions.length := by
    have e := congrArg List.length (steps'.symm.trans steps)
    simp only [List.length_append,List.length_cons,List.length_nil] at e
    omega
  have same : U = X := by
    have p := earlier.atStep_length
    have q := prior.atStep_length
    simp only [Endpoint.instructions,List.length_map] at len
    rw [len,q] at p
    exact p.symm
  exact same ▸ count

/-- The normalized directional value at its physical anchors has
exactly the original leading monomial as the outer factor. -/
theorem axis_factor (h : axis X i r Y z) :
    ∃ nz : ¬ (X.slots i).core.tree.array.IsZero, ∀ a,
      X.samples i (X.indexAt Y h.1 a) = X.leadingSize i nz (X.indexAt Y h.1 a) * Y.samples (Fin.last Y.d) a := by
  have count := axis_count h
  obtain ⟨B,plain,hits,_,_,_⟩ := axis_segment h
  obtain ⟨prior,_,_,_,nz,c,L,steps⟩ := h
  have anchors (a : ℕ) : X.inputAt Y prior (Y.anchors.point a) = X.anchors.point (X.indexAt Y prior a) := by
    have e := hits.exact_hit a
    rw [plain.input,plain.index] at e
    exact e
  refine ⟨nz,fun a => ?_⟩
  have read : Y.instructions[X.instructions.length]? = some (.absorb (X.division i nz)) := by
    rw [steps,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have value := prior.stored (X.division i nz) read (Fin.last Y.d) (by simpa using count)
    (Y.anchors.point a) (Y.anchors.admissible a)
  rw [anchors] at value
  change Y.samples (Fin.last Y.d) a = _ at value
  rw [value]
  let t := X.indexAt Y prior a
  let q := ∑ j, exponentCoordinates X.m (X.firstExponent i nz) j * X.field.scale (X.anchors.point t) j
  change X.samples i t = Real.exp (-q) * (X.samples i t * Real.exp (-(∑ j, (-exponentCoordinates X.m (X.firstExponent i nz)) j * X.field.scale (X.anchors.point t) j)))
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_neg]
  change X.samples i t = Real.exp (-q) * (X.samples i t * Real.exp q)
  rw [mul_left_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

#print axioms axis_count
#print axioms axis_factor

end Hilbert16.CleanRoom.InductionCases
