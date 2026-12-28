import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterTerms
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ProjectedCenterZero
import Hilbert16.CleanRoom.Tools.ProjectedDerivativeStore
import Hilbert16.CleanRoom.Tools.ProjectedNormalization
import Hilbert16.CleanRoom.Tools.PromotionCenterMemberBounds
import Hilbert16.CleanRoom.Tools.RecursionCenter
/-! # The normalized directional field at arbitrary admitted points

The original leading monomial factors the directional field on the
whole actual chart. On a measured projected member every lower
Taylor coefficient is bounded by the stored even sum and the
next-to-top derivative vanishes identically. Source:
`05-elimination.tex:710–748,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y Z I E : Endpoint source} {i : Fin (X.d+1)} {j : Fin (Z.d+1)} {r l : ℕ}
  {z : Fin Y.n} {s : ℕ → ℕ} {w : ℕ → ℝ}

/-- The factorization used for normalization is an identity at every
admitted directional input. -/
theorem axis_factor_on_chart (h : axis X i r Y z) :
    ∃ nz : ¬ (X.slots i).core.tree.array.IsZero, ∀ x ∈ Y.field.core.realDomain,
      (X.slots i).value (X.inputAt Y h.1 x) =
        monomialValue X.field (exponentCoordinates X.m (X.firstExponent i nz)) (X.inputAt Y h.1 x) *
          (Y.slots (Fin.last Y.d)).value x := by
  have count := axis_count h
  obtain ⟨prior,_,_,_,nz,c,L,steps⟩ := h
  refine ⟨nz,fun x hx => ?_⟩
  have read : Y.instructions[X.instructions.length]? = some (.absorb (X.division i nz)) := by
    rw [steps,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have value := prior.stored (X.division i nz) read (Fin.last Y.d) (by simpa using count) x hx
  rw [value]
  let t := X.inputAt Y prior x
  let q := ∑ j, exponentCoordinates X.m (X.firstExponent i nz) j * X.field.scale t j
  change (X.slots i).value t = Real.exp (-q) * ((X.slots i).value t *
    Real.exp (-(∑ j, (-exponentCoordinates X.m (X.firstExponent i nz)) j * X.field.scale t j)))
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_neg]
  change (X.slots i).value t = Real.exp (-q) * ((X.slots i).value t * Real.exp q)
  rw [mul_left_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

/-- On the measured member the lower Taylor coefficients have the
power bounds, including the actual solved coefficient which is zero. -/
theorem projected_member_all_lower_bounds (h : projected X i r Z j l s w) (hr : 0 < r)
    (C : Segment Z I E) (hits : C.Hits) (ρ : Space (E.n+E.k) → ℝ) (M : ℕ)
    (bound : ∀ x ∈ E.field.core.realDomain, 0 < ρ x ∧
      |(E.slots (C.outputSlot j hits.slots)).value x| ≤ ρ x ^ (M*(2*l))) :
    Reached source fun Y => ∃ (z : Fin Y.n) (earlier : Y.Earlier Z),
      axis X i r Y z ∧ ∀ x ∈ E.field.core.realDomain, ∀ q < r,
        |ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
          (Y.inputAt Z earlier (C.input x))| ≤ ρ x ^ (M*(r-q)) := by
  obtain ⟨_,_,_,lpos,multiple,_,raw⟩ := h
  apply Reached.elim raw
  intro Y hY
  apply Reached.elim hY
  intro W hW
  apply Reached.elim hW
  intro J hJ
  obtain ⟨z,j₀,a,b,u,start,step,pick,axis,center,dim,ambient,slot,slot',stored,sectionEq,⟨tail,tailEq,only⟩,read⟩ := hJ
  let earlier := (start.trans step).trans pick
  have allInstructions : Z.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)) ++ [.restrict a] ++ tail := by
    rw [tailEq,sectionEq,stored]
  have sumRead : Z.instructions[Y.instructions.length]? = some (.absorb
      ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))) := by
    rw [allInstructions]
    simp only [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,List.singleton_append]
    rfl
  have derivativeRead : Z.instructions[Y.instructions.length+1]? = some (.absorb
      ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) := by
    rw [allInstructions]
    simp only [List.append_assoc,List.getElem?_append_right (by omega : Y.instructions.length ≤ Y.instructions.length+1),Nat.add_sub_cancel_left]
    rfl
  obtain ⟨dslot,idx,zero⟩ := Endpoint.projected_center_derivative_zero b u step pick stored sectionEq
  have last : z.val = a := by have := axis.2.2.2.1; omega
  apply Y.reached
  refine ⟨z,earlier,axis,fun x hx q hq => ?_⟩
  by_cases small : q < r-1
  · have exactValue := hits.values j x hx
    have centerValue := earlier.stored ((PacketFormula.base (Fin.last Y.d)).centerSum z r l (r-1))
      sumRead j (slot'.trans slot) (C.input x) (hits.inside hx)
    have comparison := (le_abs_self _).trans (bound x hx).2
    rw [exactValue,centerValue] at comparison
    exact PacketFormula.derivative_le_of_coarse (.base (Fin.last Y.d)) z multiple lpos q small
      (Y.inputAt Z earlier (C.input x)) (bound x hx).1.le M comparison
  · obtain rfl : q = r-1 := by omega
    have eq := Endpoint.projected_derivative_store earlier ambient last sumRead derivativeRead dslot idx
      (C.input x) (hits.inside hx)
    rw [← eq,zero _ (hits.inside hx),abs_zero]
    exact pow_nonneg (bound x hx).1.le _

#print axioms axis_factor_on_chart
#print axioms projected_member_all_lower_bounds

end Hilbert16.CleanRoom.InductionCases
