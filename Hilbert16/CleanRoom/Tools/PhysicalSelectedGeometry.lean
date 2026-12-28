import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorFree
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CenterFormulaSlot
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.PhysicalReanchor
import Hilbert16.CleanRoom.Tools.PhysicalReplayModeration
import Hilbert16.CleanRoom.Tools.ProjectSelection
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalReference
import Hilbert16.CleanRoom.Tools.PromotionPhysicalBack
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLiterals
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RegularCenterCoordinate
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.RegularRetainedPlaces
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.SelectedCenterAnchors
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedReferenceSection
import Hilbert16.CleanRoom.TrackedRegime
/-! # The projected center at the original physical hits -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Z : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected projected center can be realized as the actual zero
section of a regular chart which hits the original physical points.
Its lower fields are identical and its lower anchors are the selected
anchors of the original projected center. The ambient history before
restriction is a structural segment with exact original hits. -/
theorem projected.physical_selected_section_with_geometry {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (hp : 0 < p) :
    Reached source fun U => Reached source fun K =>
      ∃ (C : Segment X X U) (t : ℕ → ℕ) (a : ℕ) (dim : U.n = a+1),
        ∃ sec : SectionOf U K, C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Structural) ∧ Nonempty (RegularPrefixReceipt C i p) ∧
        (∃ xs : List Instruction, (∀ q ∈ xs, q ≠ .adjust) ∧
          U.instructions = X.instructions ++ xs ++ [.select,.select,.adjust]) ∧
        (∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
          C.literalFactors = [-exponentCoordinates X.m (X.firstExponent i nz)]) ∧
        (∃ back : Space (X.n+X.k) → Space U.n,
          (∀ x ∈ U.field.core.realDomain, back (C.input x) = U.field.ordinaryInput x) ∧
          ∃ A : ℝ, 0 < A ∧ ∀ᶠ q in atTop,
            DifferentiableAt ℝ back (X.anchors.point (C.index q)) ∧
              ‖fderiv ℝ back (X.anchors.point (C.index q))‖ ≤ A) ∧
        StrictMono t ∧ C.index = s ∘ t ∧ Z.SelectedFields K t ∧
        (∀ M, Factors.named M K.instructions = Factors.named M Z.instructions) ∧
        (∀ q, U.anchors.point q (Fin.castAdd U.k (Fin.cast dim.symm (Fin.last a))) = w (t q)) ∧
        ∃ (Y : Endpoint source) (z : Fin Y.n) (prior : Y.Earlier U) (oldPrior : Y.Earlier Z),
          axis X i p Y z ∧
          (∀ q, Y.inputAt U prior (U.anchors.point q) =
            Y.anchors.point (Y.indexAt Z oldPrior (t q))) ∧
          (∀ x ∈ U.field.core.realDomain,
            ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
              (Y.inputAt U prior x) = x sec.transverseIndex) ∧
          (∀ i : Fin (Y.n+Y.k), i ≠ Fin.castAdd Y.k z →
            ∃ j : Fin (U.n+U.k), j ≠ sec.transverseIndex ∧
              InputPlace.ofIndex j = InputPlace.ofIndex i ∧ ∀ x, Y.inputAt U prior x i = x j) ∧
          ∃ j' : Fin (K.d+1), HEq j' j ∧ ∀ x ∈ K.field.core.realDomain,
            (K.slots j').value x =
              Y.history.value ((PacketFormula.base (Fin.last Y.d) : Y.Expression).centerSum z p l (p-1))
                (Y.inputAt U prior (U.inputAt K sec.2.2.2.1 x)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,HY,_,_,_,_,_,_,_,_,_,HW,_,_,_,_,_,_,_,_,_,HJ,
    z,a,dim,start,step,pick,axisH,B,sect,Bp,Bst,tick,tail,x,track,physical,unchanged,exactHits,b₀,u₀,dimY,regularSteps⟩ :=
    h.physical_reference_receipts_with_regular hp
  let Y := HY.endpoint
  let W := HW.endpoint
  let J := HJ.endpoint
  let later := step.trans pick
  change W.n = a+1 at dim
  have jn : J.n = a := by
    have e := sect.1
    change W.n = J.n+1 at e
    omega
  have sectionInstr : J.instructions = W.instructions ++ [.restrict a] := by
    rw [← jn]
    exact sect.2.2.2.2
  obtain ⟨tail,steps,all⟩ := tail
  have fixed : ∀ᶠ q in atTop, ∀ j, x q (Fin.natAdd W.n (W.oldFree j)) =
      W.anchors.point (W.indexAt Z later q) (Fin.natAdd W.n (W.oldFree j)) := by
    refine Eventually.of_forall fun q j => ?_
    have ne : Fin.natAdd W.n (W.oldFree j) ≠ Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a)) := by
      intro eq
      have val := congrArg Fin.val eq
      change W.n + (W.oldFree j).val = a at val
      omega
    exact (unchanged q _ ne).trans (Endpoint.Earlier.transported_fixed later q j)
  obtain ⟨t,B',H',S,ht,Sp,Ssteps,points,inp,idx,good⟩ :=
    Endpoint.Earlier.physical_reanchor later track (exactHits.mono fun _ eq => eq.1) fixed exactHits
  let U := H'.endpoint
  let tJ := J.indexAt Z pick ∘ t
  have htJ : StrictMono tJ := (Endpoint.indexAt_strictMono pick).comp ht
  have offAxis (q : ℕ) (j : Fin (W.n+W.k)) (ne : j.val ≠ a) :
      B'.point q j = W.inputAt J step (J.anchors.point (tJ q)) j := by
    have ne' : j ≠ Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a)) := by
      intro eq
      apply ne
      simpa only [Fin.val_castAdd,Fin.val_cast,Fin.val_last] using congrArg Fin.val eq
    rw [points,Function.comp_apply,unchanged (t q) j ne',Endpoint.inputAt_trans step pick,Function.comp_apply,
      pick.select_only_anchors tail steps all]
    rfl
  have free : H'.oldFree = W.oldFree := by
    obtain ⟨eq,read⟩ := S.earlier.oldFree
    ext j
    have h := read j
    change Fin.cast eq (W.oldFree j) = H'.oldFree j at h
    simpa using congrArg Fin.val h.symm
  have time : U.index = J.index ∘ tJ := by
    rw [S.earlier.index_eq,idx]
    funext q
    exact (congrFun later.index_eq (t q)).symm.trans (congrFun pick.index_eq (t q))
  obtain ⟨K,section',selected⟩ :=
    step.selected_section_at_reference sectionInstr step B' H' tJ htJ free time offAxis
  have lower := (pick.select_only_receipt tail steps all).cancel selected
  obtain ⟨C₀,C₀p,C₀h,_,_,C₀st⟩ := axis_segment axisH
  let C₁ := C₀.extend B
  let C := C₁.extend S
  have Cp : C.Plain := C₀p
  have C₁idx : C₁.index = X.indexAt Y axisH.1 ∘ Y.indexAt W start := by
    rw [Segment.extend_index,C₀p.index]
  have Cidx : C.index = s ∘ t := by
    rw [Segment.extend_index,C₁idx,idx]
    funext q
    exact tick (t q)
  have Ch : C.Hits := Cp.hits (fun q => by
    rw [Segment.extend_input,Segment.extend_input,C₀p.input,Cidx]
    change X.inputAt Y axisH.1 (Y.inputAt W start (W.inputAt U S.earlier (B'.point q))) = X.anchors.point (s (t q))
    rw [inp,id_eq,points,Function.comp_apply]
    exact (good q).2.2)
  have Cst : ∀ c ∈ C.changes, c.Structural := by
    intro c hc
    change c ∈ C₁.changes ++ S.changes.map (Change.cast C₁.sameFlag.symm C₁.sameFree.symm) at hc
    rcases List.mem_append.mp hc with left | right
    · change c ∈ C₀.changes ++ B.changes.map (Change.cast C₀.sameFlag.symm C₀.sameFree.symm) at left
      rcases List.mem_append.mp left with left | right
      · exact C₀st c left
      · obtain ⟨c',hc',rfl⟩ := List.mem_map.mp right
        exact Change.Structural.cast _ _ (Bst c' hc')
    · obtain ⟨c',hc',rfl⟩ := List.mem_map.mp right
      rw [Ssteps] at hc'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc'
      rcases hc' with rfl | rfl | rfl <;> exact Change.Structural.cast _ _ trivial
  have prefixReceipt : Nonempty (RegularPrefixReceipt C i p) := by
    have dimV : U.n=a+1 := dim
    have lastIndex : section'.transverseIndex =
        Fin.castAdd U.k (Fin.cast dimV.symm (Fin.last a)) := by
      unfold SectionOf.transverseIndex
      apply congrArg (Fin.castAdd U.k)
      apply Fin.ext
      have eq := section'.1
      change U.n = K.n+1 at eq
      simp only [Fin.val_cast,Fin.val_last]
      omega
    have Wsteps : U.instructions = W.instructions ++ [.select,.select,.adjust] := by
      rw [← S.expands,Ssteps]
      rfl
    apply regular_prefix_receipt C Cp Ch Cst axisH start S.earlier section' b₀ u₀ dimY dimV regularSteps
      [.select,.select,.adjust] Wsteps
    · intro ins mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl
      all_goals first | exact Or.inl rfl | exact Or.inr rfl
    · intro y hy
      have read := center_coordinate b₀ u₀ dimY axisH.2.2.2.1 start S.earlier regularSteps y hy
      rw [inp,id_eq] at read
      have hwDim : HW.endpoint.n=a+1 := dim
      rw [InputPlace.read,dite_eq_left (by omega : a < HW.endpoint.n)] at read
      rw [lastIndex]
      exact read
  apply H'.endpoint.reached
  apply K.reached
  refine ⟨C,t,a,dim,section',Cp,Ch,Cst,prefixReceipt,?_,?_,?_,ht,Cidx,lower,?_,?_,?_⟩
  · have hXW : X.Earlier HW.endpoint := axisH.1.trans start
    obtain ⟨_,_,_,_,nz,c,L,axisSteps⟩ := axisH
    have moved : U.instructions = HW.endpoint.instructions ++ [.select,.select,.adjust] := by
      rw [← S.expands,Ssteps]
      rfl
    have lenX : X.instructions.length = X.path.length := by simp [Endpoint.instructions]
    refine ⟨HW.endpoint.instructions.drop X.path.length,?_,?_⟩
    · intro q hq
      rw [← lenX,regularSteps,axisSteps] at hq
      simp only [List.append_assoc,List.drop_left,List.mem_append,List.mem_cons,List.not_mem_nil,
        or_false,or_assoc] at hq
      rcases hq with rfl | rfl | rfl | hq
      · intro h
        cases h
      · intro h
        cases h
      · intro h
        cases h
      · exact Change.instructions_ne_adjust (.regular _ _ _ _) trivial q hq
    · rw [moved]
      conv_lhs => rw [← List.take_append_drop X.path.length HW.endpoint.instructions,hXW.instructions_eq]
  · intro nz
    have moved : U.instructions = W.instructions ++ [.select,.select,.adjust] := by
      rw [← S.expands,Ssteps]
      rfl
    obtain ⟨_,lits⟩ := physical_prefix_literals C axisH b₀ u₀ regularSteps moved
    exact lits
  · obtain ⟨back,backRead,A,hA,backBound⟩ := physical_back_reading axisH b₀ u₀ dimY dim start H' S.earlier inp
      regularSteps
    refine ⟨back,?_,A,hA,?_⟩
    · intro x hx
      rw [Cp.input]
      exact backRead x hx
    · filter_upwards [backBound] with q hq
      have hit : X.anchors.point (C.index q) = X.inputAt H'.endpoint ((axisH.1.trans start).trans S.earlier)
          (B'.point q) := by
        rw [← Ch.exact_hit q,Cp.input]
        rfl
      rw [hit]
      exact hq
  · intro M
    have moved : U.instructions = W.instructions ++ [.select,.select,.adjust] := by
      rw [← S.expands,Ssteps]
      rfl
    rw [section'.2.2.2.2,moved,steps,sectionInstr,List.append_assoc,
      Factors.named_select_tail _ _ all,Factors.named_section]
    simp [Factors.named_append,Factors.remember]
  · intro q
    change B'.point q (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a))) = w (t q)
    rw [points,Function.comp_apply,physical]
  · let prior := start.trans S.earlier
    let oldPrior := start.trans later
    have dimV : U.n=a+1 := dim
    have lastIndex : section'.transverseIndex =
        Fin.castAdd U.k (Fin.cast dimV.symm (Fin.last a)) := by
      unfold SectionOf.transverseIndex
      apply congrArg (Fin.castAdd U.k)
      apply Fin.ext
      have eq := section'.1
      change U.n = K.n+1 at eq
      simp only [Fin.val_cast,Fin.val_last]
      omega
    have Wsteps : U.instructions = W.instructions ++ [.select,.select,.adjust] := by
      rw [← S.expands,Ssteps]
      rfl
    refine ⟨Y,z,prior,oldPrior,axisH,?_,?_,?_,?_⟩
    · intro q
      change Y.inputAt U prior (B'.point q) = _
      rw [Endpoint.inputAt_trans start S.earlier,inp,Function.comp_id,points]
      exact (good q).2.1
    · intro y hy
      have read := center_coordinate b₀ u₀ dimY axisH.2.2.2.1 start S.earlier regularSteps y hy
      rw [inp,id_eq] at read
      have hwDim : HW.endpoint.n = a+1 := dim
      rw [InputPlace.read,dite_eq_left (by omega : a < HW.endpoint.n)] at read
      rw [lastIndex]
      exact read
    · rw [lastIndex]
      apply Endpoint.regular_retained_other_places b₀ u₀ axisH.2.2.2.1 dimY dimV start S.earlier regularSteps
      intro c hc place
      rw [Wsteps,List.drop_left] at hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl <;> rfl
    · obtain ⟨_,_,_,_,_,_,_,_,_,Hbase,zbase,basePrior,baseAxis,slotVal,_⟩ := h.center_formula_slot
      let Ybase := Hbase.endpoint
      have sameY : Ybase=Y := by
        obtain ⟨_,_,_,_,_,_,_,one⟩ := baseAxis
        obtain ⟨_,_,_,_,_,_,_,two⟩ := axisH
        have h₁ := congrArg List.length one
        have h₂ := congrArg List.length two
        simp [Endpoint.instructions] at h₁ h₂
        exact basePrior.atStep_length.symm.trans ((congrArg Z.atStep
          (by change Hbase.endpoint.path.length=HY.endpoint.path.length; omega : Ybase.path.length=Y.path.length)).trans oldPrior.atStep_length)
      have val : j.val = Y.d+1 := by rw [← sameY]; exact slotVal
      have dEq : K.d=Z.d := by
        obtain ⟨B,H,e,_,_,_⟩ := lower
        rw [← e]
        rfl
      let j' := Fin.cast (congrArg Nat.succ dEq.symm) j
      have castHEq (a b : ℕ) (h : a=b) (j : Fin a) : HEq (Fin.cast h j) j := by
        cases h
        rfl
      refine ⟨j',castHEq _ _ _ _,?_⟩
      intro x hx
      let f : Y.Expression := (PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)
      have stored : K.instructions[Y.instructions.length]? = some (.absorb f) := by
        change K.instructions[HY.endpoint.instructions.length]? = some (.absorb f)
        rw [section'.2.2.2.2,Wsteps,regularSteps]
        simp only [f,Y,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,
          List.cons_append,List.nil_append,List.getElem?_cons_zero]
      have read := (prior.trans section'.2.2.2.1).stored f stored j' val x hx
      rw [Endpoint.inputAt_trans prior section'.2.2.2.1,Function.comp_apply] at read
      exact read

#print axioms projected.physical_selected_section_with_geometry

end Hilbert16.CleanRoom.InductionCases
