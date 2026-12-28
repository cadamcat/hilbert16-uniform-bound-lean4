import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveInjection
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PromotionPositions
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ConsumedTraceLayout
/-! # The unique chronological assignment of the recorded residuals -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E}

private theorem equal_coordinate_on_open {n : ℕ} {O : Set (Space n)} (openO : IsOpen O) {x : Space n} (hx : x ∈ O)
    {i j : Fin n} (eq : ∀ y ∈ O, y i = y j) : i = j := by
  have dom : ∀ᶠ y in 𝓝 x, y ∈ O := openO.mem_nhds hx
  have germ : (fun y : Space n => y i) =ᶠ[𝓝 x] fun y => y j := dom.mono eq
  have deriv : fderiv ℝ (fun y : Space n => y i) x = fderiv ℝ (fun y : Space n => y j) x := germ.fderiv_eq
  rw [(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv,(hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv] at deriv
  by_contra ne
  have test := DFunLike.congr_fun deriv (Pi.single i (1:ℝ))
  simp [ContinuousLinearMap.proj_apply,Pi.single_eq_of_ne,ne,Ne.symm ne] at test

namespace Layout
variable (L : Layout C e r)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual consuming coordinate cannot be read from a record
before that very record's retained trace is consumed. Otherwise two
distinct independent coordinates would agree throughout the open
room preceding that earlier promotion. -/
theorem consumed_trace_le_read {a : Fin r} {j site l d : ℕ} {c : Space l} {p : Promotion l I.m I.k}
    {v : Option (PacketFormula d (l+1) I.m I.k)}
    (trace : C.ConsumedTrace j (L.records a))
    (atSite : C.changes[site]? = some (.promotion d c p v))
    (ξ : Fin ((C.stage site).n+(C.stage site).k)) (direct : HEq ξ p.directSlot)
    (read : ∀ x ∈ (C.stage site).field.core.realDomain,
      I.inputAt (C.stage site) (C.earlier_stage site) x (L.records a) = x ξ) : j ≤ site := by
  by_contra bad
  have early : site < j := by omega
  obtain ⟨l',d',b',p',v',_,through⟩ := trace
  have here : (C.changes.take j)[site]? = some (.promotion d c p v) := by
    rw [List.getElem?_take_of_lt early]
    exact atSite
  have split : C.changes.take j = (C.changes.take j).take site ++
      (.promotion d c p v :: (C.changes.take j).drop (site+1)) := by
    have read := List.take_append_drop (site+1) (C.changes.take j)
    rw [List.take_add_one,here,Option.toList_some,List.append_assoc,List.singleton_append] at read
    exact read.symm
  unfold Change.preserves at through
  rw [split,List.filterMap_append,follows_append] at through
  obtain ⟨mid,before,tail⟩ := through
  have nonconsumed : mid ≠ InputPlace.residual p.residual := by
    obtain ⟨_,keep,_⟩ := tail
    exact keep.2.1
  have priorList : Change.preserves (C.changes.take site) (InputPlace.ofIndex (L.records a)) mid := by
    change Follows Shape.keeps _ _ _
    rwa [List.take_take,Nat.min_eq_left early.le] at before
  obtain ⟨_,_,along⟩ := (C.atBoundary site).retained_changes
  obtain ⟨valid,eqMap⟩ := along _ _ priorList.instructions (InputPlace.valid_index (L.records a))
  obtain ⟨z,place⟩ := valid.index
  have dim := (C.promotion_origin atSite).1
  have free := (C.earlier_stage site).oldFree.choose
  have target : InputPlace.ofIndex ξ = InputPlace.residual p.residual := by
    have placeEq {N K : ℕ} (ξ : Fin (N+K)) (sz : N=l+1) (fr : K=I.k) (h : HEq ξ p.directSlot) :
        InputPlace.ofIndex ξ = InputPlace.residual p.residual := by
      subst N K
      obtain rfl := eq_of_heq h
      unfold Promotion.directSlot
      cases p.residual <;> simp [InputPlace.residual]
    exact placeEq ξ dim free.symm direct
  have coordinates (x : Space ((C.stage site).n+(C.stage site).k)) (hx : x ∈ (C.stage site).field.core.realDomain) : x z = x ξ := by
    have eq := eqMap x
    rw [InputPlace.read_index,place,InputPlace.read_index] at eq
    exact eq.symm.trans (read x hx)
  have equal := equal_coordinate_on_open (C.stage site).field.core.realDomain_open ((C.stage site).anchors.admissible 0) coordinates
  exact nonconsumed (place.trans ((congrArg InputPlace.ofIndex equal).trans target))

set_option maxHeartbeats 6000000 in
/-- Among distinct consuming promotion positions, the trace and the
actual reading of every record determine the same assignment. -/
theorem consumption_trace_order (indices : Fin r ↪ Fin C.changes.length)
    (assigned : ∀ a, ∃ (l d : ℕ) (c : Space l) (p : Promotion l I.m I.k)
      (v : Option (PacketFormula d (l+1) I.m I.k))
      (ξ : Fin ((C.stage (indices a).val).n+(C.stage (indices a).val).k)),
        C.changes[(indices a).val]? = some (.promotion d c p v) ∧ HEq ξ p.directSlot ∧
        ∀ x ∈ (C.stage (indices a).val).field.core.realDomain,
          I.inputAt (C.stage (indices a).val) (C.earlier_stage _) x (L.records a) = x ξ)
    (q : Fin r → Fin r) (inj : Function.Injective q)
    (trace : ∀ a, C.ConsumedTrace (indices a).val (L.records (q a))) : q = id := by
  have order (a : Fin r) : (indices a).val ≤ (indices (q a)).val := by
    obtain ⟨l,d,c,p,v,ξ,read,direct,values⟩ := assigned (q a)
    exact L.consumed_trace_le_read (trace a) read ξ direct values
  let perm := Equiv.ofBijective q ⟨inj,Finite.surjective_of_injective inj⟩
  have total : (∑ a, (indices a).val) = ∑ a, (indices (q a)).val := by
    exact Fintype.sum_equiv perm.symm _ _ fun a => by
      change (indices a).val = (indices (q (perm.symm a))).val
      rw [show q (perm.symm a) = a from perm.apply_symm_apply a]
  funext a
  by_contra ne
  have neIndex : (indices a).val ≠ (indices (q a)).val := fun e => ne ((indices.injective (Fin.ext e)).symm)
  exact (ne_of_lt (Finset.sum_lt_sum (fun i _ => order i) ⟨a,Finset.mem_univ _,lt_of_le_of_ne (order a) neIndex⟩)) total

#print axioms consumed_trace_le_read
#print axioms consumption_trace_order

end Layout
end Hilbert16.CleanRoom
