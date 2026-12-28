import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RetestCutReceipts
import Hilbert16.CleanRoom.Tools.RetestReselection
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Transport
/-! # Explicit free-room conditions after selecting a complete recipe -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source}

/-- The literal instruction and literal incoming fields determine its
free-slice condition, independently of the selected reference points. -/
theorem Position.AdmitsSlice.selected {N L K K' : ℕ} {old : Space K → Prop} {new : Space K' → Prop}
    {p : Position source N} {q : Position source L} {t : ℕ → ℕ}
    (h : p.AdmitsSlice old) (copy : p.before.SelectedFields q.before t)
    (instruction : p.instruction = q.instruction) (dim : K = K') (predicate : HEq old new) :
    q.AdmitsSlice new := by
  subst K'
  obtain rfl := eq_of_heq predicate
  rcases p with ⟨P₀,i,f,s⟩
  rcases q with ⟨Q₀,j,g,u⟩
  obtain ⟨B',H',rfl,_,_,_⟩ := copy
  cases instruction
  exact h

/-- Reusing the first selection or inserting a new first selection
keeps every explicit cut, on the very same incoming fields. -/
theorem Endpoint.cutsAdmit_selected_history (old : Space D.k → Prop) (new : Space J.k → Prop)
    (dim : D.k = J.k) (predicate : HEq old new)
    (cuts : D.history.chain.cutsAdmit old) (skip : ℕ) (bound : skip ≤ 1)
    (list : J.instructions = [.select] ++ D.instructions.drop skip)
    (copies : ∀ a ≤ D.path.length-skip, ∃ t,
      (D.atStep (a+skip)).SelectedFields (J.atStep (a+1)) t) : J.history.chain.cutsAdmit new := by
  apply (J.history.chain.cutsAdmit_iff_positions new).mpr
  intro q hq
  change q ∈ J.path at hq
  obtain ⟨a,ha⟩ := List.mem_iff_getElem?.mp hq
  have newInstr : J.instructions[a]? = some q.instruction := by
    rw [Endpoint.instructions,List.getElem?_map,ha]
    rfl
  by_cases zero : a = 0
  · subst a
    rw [list] at newInstr
    have eq : q.instruction = .select := (Option.some.inj newInstr).symm
    simp [Position.AdmitsSlice,eq]
  · have length : J.path.length = 1 + (D.path.length-skip) := by
      simpa only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton,List.length_drop] using congrArg List.length list
    have lt := (List.getElem?_eq_some_iff.mp ha).choose
    let c := a-1
    have hc : c < D.path.length-skip := by dsimp [c]; omega
    obtain ⟨t,copy⟩ := copies c hc.le
    have eq : c+1 = a := by dsimp [c]; omega
    have oldLt : c+skip < D.path.length := by omega
    let p := D.path[c+skip]'oldLt
    have oldGet : D.path[c+skip]? = some p := List.getElem?_eq_getElem oldLt
    have oldInstr : D.instructions[c+skip]? = some p.instruction := by
      rw [Endpoint.instructions,List.getElem?_map,oldGet]
      rfl
    have matchInstr : p.instruction = q.instruction := by
      rw [list,← eq,List.getElem?_append_right (by simp),List.length_singleton,Nat.add_sub_cancel,
        List.getElem?_drop,Nat.add_comm skip c,oldInstr] at newInstr
      exact Option.some.inj newInstr
    have oldBefore : D.atStep (c+skip) = p.before := by simp [Endpoint.atStep,oldGet]
    have newBefore : J.atStep (c+1) = q.before := by rw [eq]; simp [Endpoint.atStep,ha]
    rw [oldBefore,newBefore] at copy
    have base := (D.history.chain.cutsAdmit_iff_positions old).mp cuts p (List.getElem_mem oldLt)
    exact base.selected copy matchInstr dim predicate

/-- A correction keeps the root indices of the anchors. -/
theorem ActualStep.index_of_adjust {U V : Endpoint source} {i : Instruction} (st : ActualStep U V i)
    (hi : i = .adjust) : V.index = U.index := by
  have notMove : ∀ {l l' : ℕ} {c : Space l} {c' : Space l'} (M : Move c c'), M.instruction ≠ .adjust := by
    intro l l' c c' M
    cases M <;> simp [Move.instruction]
  cases st with
  | adjust => rfl
  | move =>
    rename_i M _ _
    exact (notMove M hi).elim
  | absorb => cases hi
  | solve => cases hi
  | narrow => cases hi
  | select => cases hi

/-- A chart which selects the anchors of every stage of an old chart
after one opening selection keeps the added inputs at its corrections
when the old chart does. Across a correction both charts keep their root
indices, so the two stages select the same anchors. -/
theorem Retention.CorrectionsKeepAdded.reselected {p : Retention E D} {q : Retention E J}
    (h : p.CorrectionsKeepAdded) {skip : ℕ}
    (list : J.instructions = [.select] ++ D.instructions.drop skip)
    (copies : ∀ a ≤ D.path.length-skip, ∃ t, (D.atStep (a+skip)).SelectedFields (J.atStep (a+1)) t)
    (dimN : J.n = D.n) (fresh : q.freshFree = p.freshFree) : q.CorrectionsKeepAdded := by
  intro c hc a
  rw [dimN,fresh]
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · rw [list] at hc
    simp at hc
  obtain ⟨c,rfl⟩ : ∃ c', c = c' + 1 := ⟨c-1,by omega⟩
  have hD : D.instructions[c+skip]? = some .adjust := by
    rw [list,List.getElem?_append_right (by simp)] at hc
    simpa [List.getElem?_drop,Nat.add_comm] using hc
  have lenI : D.instructions.length = D.path.length := by simp [Endpoint.instructions]
  have lt : c + skip < D.path.length := by
    have := (List.getElem?_eq_some_iff.mp hD).1
    omega
  obtain ⟨t₁,B₁,H₁,e₁,_,pt₁,ix₁⟩ := copies c (by omega)
  obtain ⟨t₂,B₂,H₂,e₂,_,pt₂,ix₂⟩ := copies (c+1) (by omega)
  have iD := (D.each_actual (c+skip) .adjust hD).index_of_adjust rfl
  have iJ := (J.each_actual (c+1) .adjust hc).index_of_adjust rfl
  have shift : c + skip + 1 = c + 1 + skip := by omega
  rw [shift] at iD
  have same : t₂ = t₁ := by
    funext x
    apply (D.atStep (c+skip)).history.strict.injective
    have k₁ := congrFun ix₁ x
    have k₂ := congrFun ix₂ x
    rw [iJ,iD] at k₂
    exact k₂.symm.trans k₁
  subst same
  have old := h (c+skip) hD (t₂ a)
  rw [shift] at old
  rw [← e₁,← e₂]
  have a₁ : H₁.endpoint.anchors.point = B₁.point := rfl
  have a₂ : H₂.endpoint.anchors.point = B₂.point := rfl
  refine ⟨fun l l' hl small => ?_,fun j j' hj fr => ?_⟩
  · rw [a₁,a₂,pt₁,pt₂]
    exact old.1 l l' hl small
  · rw [a₁,a₂,pt₁,pt₂]
    exact old.2 j j' hj fr

/-- Selection of a matched chronological recipe preserves the entire
preimage-cut condition on its original free coordinates. -/
theorem Retention.reselect_with_cuts (p : Retention E D) {sub : ℕ → ℕ}
    (chron : p.chronological sub)
    (primitive : ∃ (g : Retention E.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain))
    (t : ℕ → ℕ) (ht : StrictMono t) :
    ∃ (J : Endpoint source) (v : ℕ → ℕ) (q : Retention E J), StrictMono v ∧
      D.SelectedFields J (t ∘ v) ∧ q.chronological (sub ∘ t ∘ v) ∧
      J.first = D.first ∧ p.sameInsertion q ∧ HEq q.ordinary p.ordinary ∧
      J.history.chain.cutsAdmit (fun x : Space J.k => x ∘ q.free ∈ E.field.core.freeDomain) ∧
      (p.CorrectionsKeepAdded → q.CorrectionsKeepAdded) := by
  obtain ⟨J,v,q,hv,sel,now,node,free,ordinary,_,_,first,skip,bound,_,list,copies⟩ :=
    chron.reselect_with_first primitive t ht
  have dimN : J.n = D.n := by obtain ⟨_,H,rfl,_,_,_⟩ := sel; rfl
  have dimK : D.k = J.k := by obtain ⟨_,H,rfl,_,_,_⟩ := sel; rfl
  have pred : HEq (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain)
      (fun x : Space J.k => x ∘ q.free ∈ E.field.core.freeDomain) := by
    have transport {K K' : ℕ} (a : Fin E.k ↪o Fin K) (b : Fin E.k ↪o Fin K') (eq : K = K') (h : HEq a b) :
        HEq (fun x : Space K => x ∘ a ∈ E.field.core.freeDomain)
          (fun x : Space K' => x ∘ b ∈ E.field.core.freeDomain) := by
      subst K'
      rw [eq_of_heq h]
    exact transport p.free q.free dimK free.symm
  have keep := Endpoint.cutsAdmit_selected_history _ _ dimK pred cuts skip bound list copies
  have fresh : q.freshFree = p.freshFree := fresh_eq_of_heq rfl dimK.symm free
  exact ⟨J,v,q,hv,sel,now,first,⟨node,free,now.2.1,by rw [dimN]⟩,ordinary,keep,
    fun kept => kept.reselected list (fun a ha => copies a ha) dimN fresh⟩

#print axioms Position.AdmitsSlice.selected
#print axioms Endpoint.cutsAdmit_selected_history
#print axioms ActualStep.index_of_adjust
#print axioms Retention.CorrectionsKeepAdded.reselected
#print axioms Retention.reselect_with_cuts

end Hilbert16.CleanRoom
