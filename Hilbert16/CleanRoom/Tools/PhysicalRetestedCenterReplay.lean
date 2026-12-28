import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CenterFormulaSlot
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.PhysicalMatchedSections
import Hilbert16.CleanRoom.Tools.PhysicalReplayGeometry
import Hilbert16.CleanRoom.Tools.PhysicalRetestedLowerReplay
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalReference
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RegularCenterCoordinate
import Hilbert16.CleanRoom.Tools.RegularCurveGeometry
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.TrackedRegime
/-! # The completed retested center at the original physical hits -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Z I E : Endpoint source}

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay an already completed retested lower calculation at the
actual physical transverse references. The ambient structural
prefix has exact hits of the original field, and its enlarged
counterpart and their direct sections carry genuine matched starts.
The whole lower active list is reproduced on these sections. -/
theorem projected.physical_retested_replay_with_ordinary_geometry {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (hp : 0 < p)
    (S : Segment Z I E) (Sh : S.Hits)
    (retest : S.retention.chronological S.clock)
    (primitive : ∃ (g : Retention Z.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ S.retention.sameInsertion g)
    (calculus : Packages.FormulaPacketClosure source)
    (refs : Fin r ↪ Fin (I.n+I.k)) (added : References S refs)
    (basePick : ℕ → ℕ) (hbase : StrictMono basePick) :
    Reached source fun W' => Reached source fun U' => Reached source fun Z' => Reached source fun I' =>
      Reached source fun D =>
      ∃ (C : Segment X X W') (V : Segment Z' I' D) (q : Retention W' U')
        (t v : ℕ → ℕ) (refs' : Fin r ↪ Fin (I'.n+I'.k))
        (secW : SectionOf W' Z') (secU : SectionOf U' I'),
        C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Structural) ∧
        Nonempty (RegularPrefixReceipt C i p) ∧
        q.LiteralStart id ∧ q.chronological id ∧ V.retention.LiteralStart id ∧ q.sameInsertion V.retention ∧
        V.Hits ∧ StrictMono t ∧ StrictMono v ∧ (∃ extra : ℕ → ℕ, StrictMono extra ∧ t = basePick ∘ extra) ∧
        C.index = s ∘ S.index ∘ t ∧ V.clock = id ∧ V.index = v ∧
        Z.SelectedFields Z' (S.index ∘ t) ∧
        I.FieldsAt I' (S.atStart ∘ E.anchors.point ∘ t) (I.indexAt E S.earlier ∘ t) ∧
        E.SelectedFields D (t ∘ v) ∧ I'.AnchorsKept D V.earlier ∧
        HEq V.input S.input ∧ HEq V.atStart S.atStart ∧ HEq V.changes S.changes ∧
        HEq V.retention.position S.retention.position ∧ HEq V.oldFree S.oldFree ∧
        HEq V.retention.node S.retention.node ∧ HEq V.retention.free S.retention.free ∧
        HEq refs' refs ∧ References V refs' ∧
        (∀ M, Factors.named M I'.instructions = Factors.named M I.instructions) ∧
        (∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
          (E.atStep (I.path.length+j)).FieldsAt (D.atStep (I'.path.length+j))
            ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
            ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ s) ∧
            ∃ (old : I.Earlier (E.atStep (I.path.length+j))) (new : I'.Earlier (D.atStep (I'.path.length+j))),
              HEq (I'.inputAt _ new) (I.inputAt _ old)) ∧
        (∀ a, W'.anchors.point a (Fin.castAdd W'.k (Fin.cast secW.1.symm (Fin.last Z'.n))) = w (S.index (t a))) ∧ S.ReplayGeometry V ∧
        ∃ (Y : Endpoint source) (z : Fin Y.n) (prior : Y.Earlier W') (oldPrior : Y.Earlier Z),
          axis X i p Y z ∧
          (∀ a, Y.inputAt W' prior (W'.anchors.point a) =
            Y.anchors.point (Y.indexAt Z oldPrior (S.index (t a)))) ∧
          (∀ x ∈ W'.field.core.realDomain,
            ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
              (Y.inputAt W' prior x) = x secW.transverseIndex) ∧
          (∀ i : Fin (Y.n+Y.k), i ≠ Fin.castAdd Y.k z →
            ∃ j : Fin (W'.n+W'.k), j ≠ secW.transverseIndex ∧ ∀ x, Y.inputAt W' prior x i = x j) ∧
          ∃ j' : Fin (Z'.d+1), HEq j' j ∧ ∀ x ∈ Z'.field.core.realDomain,
            (Z'.slots j').value x =
              Y.history.value ((PacketFormula.base (Fin.last Y.d) : Y.Expression).centerSum z p l (p-1))
                (Y.inputAt W' prior (W'.inputAt Z' secW.2.2.2.1 x)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,HY,_,_,_,_,_,_,_,_,_,HW,_,_,_,_,_,_,_,_,_,HJ,
    z,a,dim,start,step,pick,axisH,B,sect,Bp,Bst,tick,tail,x,track,physical,unchanged,exactHits,b₀,u₀,dimY,regularSteps⟩ :=
    h.physical_reference_receipts_with_regular hp
  let Y := HY.endpoint
  let W := HW.endpoint
  let J := HJ.endpoint
  let old := sect.2.2.2.1.trans pick
  have jn : J.n = a := by
    have eq : W.n = J.n+1 := sect.1
    change W.n = a+1 at dim
    omega
  have slot : Fin.cast sect.1.symm (Fin.last J.n) = Fin.cast dim.symm (Fin.last a) := Fin.ext jn
  obtain ⟨tail,steps,all⟩ := tail
  have physical' : ∀ i, x i (Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J.n))) = w i := by
    simpa only [slot] using physical
  have unchanged' : ∀ i (l : Fin (W.n+W.k)), l ≠ Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J.n)) →
      x i l = W.inputAt Z old (Z.anchors.point i) l := by
    simpa only [slot] using unchanged
  have small := h.2.2.2.2.2.1
  obtain ⟨W',U',Z',I',q,r,hW,t,secW,secU,ht,chosen,qstart,qchron,rstart,rchron,ins,refW,refZ,refI,
    node,free,ordinary,Wmap,Wtime,Wsteps,named,regimes,good⟩ :=
    S.matched_physical_sections Sh retest primitive sect pick tail steps all x w small track physical' unchanged'
      (exactHits.mono fun _ eq => eq.1) exactHits basePick hbase
  have names := Segment.paired_slots refZ refI S.retention r retest.count rchron.count
  obtain ⟨D,V,v,refs',hv,Vh,Vret,Vclock,Vindex,changes,input,map,positions,free',refsEq,added',selected,keep,stages,geometry⟩ :=
    S.replay_on_paired_references_with_geometry Sh calculus t ht regimes refZ refI r rstart.starts node free ordinary names refs added
  obtain ⟨BW',HW',rfl,_,readW',_⟩ := refW
  let moved : Segment W W HW'.endpoint :=
    { retention := Retention.identity W
      clock := id
      initial := Or.inl ⟨rfl,HEq.rfl,rfl⟩
      earlier := hW
      sameFlag := rfl
      sameFree := rfl
      changes := [.select,.adjust]
      expands := Wsteps.symm }
  have movedPlain : moved.Plain := ⟨rfl,rfl⟩
  obtain ⟨C₀,C₀p,C₀h,_,_,C₀st⟩ := axis_segment axisH
  let C₁ := C₀.extend B
  let C := C₁.extend moved
  have Cp : C.Plain := C₀p
  have C₁idx : C₁.index = X.indexAt Y axisH.1 ∘ Y.indexAt W start := by
    rw [Segment.extend_index,C₀p.index]
  have Cidx : C.index = s ∘ S.index ∘ t := by
    rw [Segment.extend_index,C₁idx]
    change (X.indexAt Y axisH.1 ∘ Y.indexAt W start) ∘ W.indexAt HW'.endpoint hW = _
    rw [Wtime]
    funext a
    exact tick (S.index (t a))
  have Ch : C.Hits := Cp.hits (fun a => by
    rw [Segment.extend_input,Segment.extend_input,C₀p.input,Cidx]
    change X.inputAt Y axisH.1 (Y.inputAt W start (W.inputAt HW'.endpoint hW (BW'.point a))) =
      X.anchors.point (s (S.index (t a)))
    rw [eq_of_heq Wmap,id_eq,readW']
    exact (good a).2.2)
  have Cst : ∀ c ∈ C.changes, c.Structural := by
    intro c hc
    change c ∈ C₁.changes ++ moved.changes.map (Change.cast C₁.sameFlag.symm C₁.sameFree.symm) at hc
    rcases List.mem_append.mp hc with left | right
    · change c ∈ C₀.changes ++ B.changes.map (Change.cast C₀.sameFlag.symm C₀.sameFree.symm) at left
      rcases List.mem_append.mp left with left | right
      · exact C₀st c left
      · obtain ⟨c',hc',rfl⟩ := List.mem_map.mp right
        exact Change.Structural.cast _ _ (Bst c' hc')
    · obtain ⟨c',hc',rfl⟩ := List.mem_map.mp right
      change c' ∈ [.select,.adjust] at hc'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc'
      rcases hc' with rfl | rfl <;> exact Change.Structural.cast _ _ trivial
  have transverse (a : ℕ) : HW'.endpoint.anchors.point a
      (Fin.castAdd HW'.endpoint.k (Fin.cast secW.1.symm (Fin.last Z'.n))) = w (S.index (t a)) := by
    have size : Z'.n = J.n := by
      have read := secW.1
      change W.n = Z'.n+1 at read
      have eq : W.n = J.n+1 := sect.1
      omega
    change BW'.point a (Fin.castAdd W.k (Fin.cast secW.1.symm (Fin.last Z'.n))) = _
    rw [readW']
    have eq : Fin.cast secW.1.symm (Fin.last Z'.n) = Fin.cast sect.1.symm (Fin.last J.n) := Fin.ext size
    rw [eq]
    exact physical' (S.index (t a))
  have prefixReceipt : Nonempty (RegularPrefixReceipt C i p) := by
    have dimV : HW'.endpoint.n = a+1 := dim
    have lastIndex : secW.transverseIndex =
        Fin.castAdd HW'.endpoint.k (Fin.cast dimV.symm (Fin.last a)) := by
      unfold SectionOf.transverseIndex
      apply congrArg (Fin.castAdd HW'.endpoint.k)
      apply Fin.ext
      have eq := secW.1
      change HW'.endpoint.n = Z'.n+1 at eq
      simp only [Fin.val_cast,Fin.val_last]
      omega
    apply regular_prefix_receipt C Cp Ch Cst axisH start hW secW b₀ u₀ dimY dimV regularSteps
      [.select,.adjust] Wsteps
    · intro ins mem
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using mem
    · intro y hy
      have read := center_coordinate b₀ u₀ dimY axisH.2.2.2.1 start hW regularSteps y hy
      rw [eq_of_heq Wmap,id_eq] at read
      have hwDim : HW.endpoint.n=a+1 := dim
      rw [InputPlace.read,dite_eq_left (by omega : a < HW.endpoint.n)] at read
      rw [lastIndex]
      exact read
  apply HW'.endpoint.reached
  apply U'.reached
  apply Z'.reached
  apply I'.reached
  apply D.reached
  refine ⟨C,V,q,t,v,refs',secW,secU,Cp,Ch,Cst,prefixReceipt,qstart,qchron,?_,?_,Vh,ht,hv,chosen,Cidx,Vclock,Vindex,
    refZ,refI,selected,keep,input,map,changes,positions,free',?_,?_,refsEq,added',named,stages,transverse,geometry,?_⟩
  · rw [Vret]; exact rstart
  · rw [Vret]; exact ins
  · rw [Vret]; exact node
  · rw [Vret]; exact free

  · let prior := start.trans hW
    let oldPrior := start.trans old
    have dimV : HW'.endpoint.n = a+1 := dim
    have lastIndex : secW.transverseIndex =
        Fin.castAdd HW'.endpoint.k (Fin.cast dimV.symm (Fin.last a)) := by
      unfold SectionOf.transverseIndex
      apply congrArg (Fin.castAdd HW'.endpoint.k)
      apply Fin.ext
      have eq := secW.1
      change HW'.endpoint.n = Z'.n+1 at eq
      simp only [Fin.val_cast,Fin.val_last]
      omega
    refine ⟨Y,z,prior,oldPrior,axisH,?_,?_,?_,?_⟩
    · intro a
      change Y.inputAt HW'.endpoint (start.trans hW) (BW'.point a) = _
      rw [Endpoint.inputAt_trans start hW,eq_of_heq Wmap,Function.comp_id,readW']
      exact (good a).2.1
    · intro y hy
      have read := center_coordinate b₀ u₀ dimY axisH.2.2.2.1 start hW regularSteps y hy
      rw [eq_of_heq Wmap,id_eq] at read
      rw [InputPlace.read,dite_eq_left (by omega : a < HW.endpoint.n)] at read
      rw [lastIndex]
      exact read
    · rw [lastIndex]
      exact Endpoint.regular_retained_other b₀ u₀ axisH.2.2.2.1 dimY dimV start hW regularSteps Wsteps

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
      have dEq : Z'.d = Z.d := by
        obtain ⟨B,H,e,_,_,_⟩ := refZ
        rw [← e]
        rfl
      let j' := Fin.cast (congrArg Nat.succ dEq.symm) j
      have castHEq (a b : ℕ) (h : a=b) (j : Fin a) : HEq (Fin.cast h j) j := by
        cases h
        rfl
      refine ⟨j',castHEq _ _ _ _,?_⟩
      intro x hx
      let f : Y.Expression := (PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)
      have stored : Z'.instructions[Y.instructions.length]? = some (.absorb f) := by
        change Z'.instructions[HY.endpoint.instructions.length]? = some (.absorb f)
        rw [secW.2.2.2.2,Wsteps,regularSteps]
        simp only [f,Y,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,
          List.cons_append,List.nil_append,List.getElem?_cons_zero]
      have read := (prior.trans secW.2.2.2.1).stored f stored j' val x hx
      rw [Endpoint.inputAt_trans prior secW.2.2.2.1,Function.comp_apply] at read
      exact read


set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
theorem projected.physical_retested_replay_with_regular_geometry {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (hp : 0 < p)
    (S : Segment Z I E) (Sh : S.Hits)
    (retest : S.retention.chronological S.clock)
    (primitive : ∃ (g : Retention Z.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ S.retention.sameInsertion g)
    (calculus : Packages.FormulaPacketClosure source)
    (refs : Fin r ↪ Fin (I.n+I.k)) (added : References S refs)
    (basePick : ℕ → ℕ) (hbase : StrictMono basePick) :
    Reached source fun W' => Reached source fun U' => Reached source fun Z' => Reached source fun I' =>
      Reached source fun D =>
      ∃ (C : Segment X X W') (V : Segment Z' I' D) (q : Retention W' U')
        (t v : ℕ → ℕ) (refs' : Fin r ↪ Fin (I'.n+I'.k))
        (secW : SectionOf W' Z') (secU : SectionOf U' I'),
        C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Structural) ∧
        q.LiteralStart id ∧ q.chronological id ∧ V.retention.LiteralStart id ∧ q.sameInsertion V.retention ∧
        V.Hits ∧ StrictMono t ∧ StrictMono v ∧ (∃ extra : ℕ → ℕ, StrictMono extra ∧ t = basePick ∘ extra) ∧
        C.index = s ∘ S.index ∘ t ∧ V.clock = id ∧ V.index = v ∧
        Z.SelectedFields Z' (S.index ∘ t) ∧
        I.FieldsAt I' (S.atStart ∘ E.anchors.point ∘ t) (I.indexAt E S.earlier ∘ t) ∧
        E.SelectedFields D (t ∘ v) ∧ I'.AnchorsKept D V.earlier ∧
        HEq V.input S.input ∧ HEq V.atStart S.atStart ∧ HEq V.changes S.changes ∧
        HEq V.retention.position S.retention.position ∧ HEq V.oldFree S.oldFree ∧
        HEq V.retention.node S.retention.node ∧ HEq V.retention.free S.retention.free ∧
        HEq refs' refs ∧ References V refs' ∧
        (∀ M, Factors.named M I'.instructions = Factors.named M I.instructions) ∧
        (∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
          (E.atStep (I.path.length+j)).FieldsAt (D.atStep (I'.path.length+j))
            ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
            ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ s) ∧
            ∃ (old : I.Earlier (E.atStep (I.path.length+j))) (new : I'.Earlier (D.atStep (I'.path.length+j))),
              HEq (I'.inputAt _ new) (I.inputAt _ old)) ∧
        (∀ a, W'.anchors.point a (Fin.castAdd W'.k (Fin.cast secW.1.symm (Fin.last Z'.n))) = w (S.index (t a))) ∧ S.ReplayGeometry V ∧
        ∃ (Y : Endpoint source) (z : Fin Y.n) (prior : Y.Earlier W') (oldPrior : Y.Earlier Z),
          axis X i p Y z ∧
          (∀ a, Y.inputAt W' prior (W'.anchors.point a) =
            Y.anchors.point (Y.indexAt Z oldPrior (S.index (t a)))) ∧
          (∀ x ∈ W'.field.core.realDomain,
            ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
              (Y.inputAt W' prior x) = x secW.transverseIndex) ∧
          (∀ i : Fin (Y.n+Y.k), i ≠ Fin.castAdd Y.k z →
            ∃ j : Fin (W'.n+W'.k), j ≠ secW.transverseIndex ∧ ∀ x, Y.inputAt W' prior x i = x j) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,HW,_,_,_,_,_,_,_,_,_,HU,_,_,_,_,_,_,_,_,_,HZ,_,_,_,_,_,_,_,_,_,HI,
    _,_,_,_,_,_,_,_,_,HD,C,V,q,t,v,refs',secW,secU,Cp,Ch,Cst,_,qstart,qchron,Vstart,qins,Vh,ht,hv,
    chosen,Cidx,Vclock,Vindex,refZ,refI,refE,kept,input,map,changes,position,oldFree,node,free,
    refsEq,added',names,stages,physical,geo,Y,z,prior,oldPrior,axisH,anchors,eqCenter,retained,centerRead⟩ :=
    h.physical_retested_replay_with_ordinary_geometry hp S Sh retest primitive calculus refs added basePick hbase
  apply HW.endpoint.reached
  apply HU.endpoint.reached
  apply HZ.endpoint.reached
  apply HI.endpoint.reached
  apply HD.endpoint.reached
  exact ⟨C,V,q,t,v,refs',secW,secU,Cp,Ch,Cst,qstart,qchron,Vstart,qins,Vh,ht,hv,chosen,Cidx,Vclock,Vindex,
    refZ,refI,refE,kept,input,map,changes,position,oldFree,node,free,refsEq,added',names,stages,physical,geo,
    Y,z,prior,oldPrior,axisH,anchors,eqCenter,retained⟩


set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay an already completed retested lower calculation at the
actual physical transverse references. The ambient structural
prefix has exact hits of the original field, and its enlarged
counterpart and their direct sections carry genuine matched starts.
The whole lower active list is reproduced on these sections. -/
theorem projected.physical_retested_replay_with_geometry {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (hp : 0 < p)
    (S : Segment Z I E) (Sh : S.Hits)
    (retest : S.retention.chronological S.clock)
    (primitive : ∃ (g : Retention Z.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ S.retention.sameInsertion g)
    (calculus : Packages.FormulaPacketClosure source)
    (refs : Fin r ↪ Fin (I.n+I.k)) (added : References S refs)
    (basePick : ℕ → ℕ) (hbase : StrictMono basePick) :
    Reached source fun W' => Reached source fun U' => Reached source fun Z' => Reached source fun I' =>
      Reached source fun D =>
      ∃ (C : Segment X X W') (V : Segment Z' I' D) (q : Retention W' U')
        (t v : ℕ → ℕ) (refs' : Fin r ↪ Fin (I'.n+I'.k))
        (secW : SectionOf W' Z') (secU : SectionOf U' I'),
        C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Structural) ∧
        q.LiteralStart id ∧ q.chronological id ∧ V.retention.LiteralStart id ∧ q.sameInsertion V.retention ∧
        V.Hits ∧ StrictMono t ∧ StrictMono v ∧ (∃ extra : ℕ → ℕ, StrictMono extra ∧ t = basePick ∘ extra) ∧
        C.index = s ∘ S.index ∘ t ∧ V.clock = id ∧ V.index = v ∧
        Z.SelectedFields Z' (S.index ∘ t) ∧
        I.FieldsAt I' (S.atStart ∘ E.anchors.point ∘ t) (I.indexAt E S.earlier ∘ t) ∧
        E.SelectedFields D (t ∘ v) ∧ I'.AnchorsKept D V.earlier ∧
        HEq V.input S.input ∧ HEq V.atStart S.atStart ∧ HEq V.changes S.changes ∧
        HEq V.retention.position S.retention.position ∧ HEq V.oldFree S.oldFree ∧
        HEq V.retention.node S.retention.node ∧ HEq V.retention.free S.retention.free ∧
        HEq refs' refs ∧ References V refs' ∧
        (∀ M, Factors.named M I'.instructions = Factors.named M I.instructions) ∧
        (∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
          (E.atStep (I.path.length+j)).FieldsAt (D.atStep (I'.path.length+j))
            ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
            ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ s) ∧
            ∃ (old : I.Earlier (E.atStep (I.path.length+j))) (new : I'.Earlier (D.atStep (I'.path.length+j))),
              HEq (I'.inputAt _ new) (I.inputAt _ old)) ∧
        (∀ a, W'.anchors.point a (Fin.castAdd W'.k (Fin.cast secW.1.symm (Fin.last Z'.n))) = w (S.index (t a))) ∧ S.ReplayGeometry V := by
  obtain ⟨_,_,_,_,_,_,_,_,_,HW,_,_,_,_,_,_,_,_,_,HU,_,_,_,_,_,_,_,_,_,HZ,_,_,_,_,_,_,_,_,_,HI,
    _,_,_,_,_,_,_,_,_,HD,C,V,q,t,v,refs',secW,secU,Cp,Ch,Cst,qstart,qchron,Vstart,qins,Vh,ht,hv,
    chosen,Cidx,Vclock,Vindex,refZ,refI,refE,kept,input,map,changes,position,oldFree,node,free,
    refsEq,added',names,stages,physical,geometry,_⟩ :=
    h.physical_retested_replay_with_regular_geometry hp S Sh retest primitive calculus refs added basePick hbase
  apply HW.endpoint.reached
  apply HU.endpoint.reached
  apply HZ.endpoint.reached
  apply HI.endpoint.reached
  apply HD.endpoint.reached
  exact ⟨C,V,q,t,v,refs',secW,secU,Cp,Ch,Cst,qstart,qchron,Vstart,qins,Vh,ht,hv,chosen,Cidx,Vclock,Vindex,
    refZ,refI,refE,kept,input,map,changes,position,oldFree,node,free,refsEq,added',names,stages,physical,geometry⟩


set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay an already completed retested lower calculation at the
actual physical transverse references. The ambient structural
prefix has exact hits of the original field, and its enlarged
counterpart and their direct sections carry genuine matched starts.
The whole lower active list is reproduced on these sections. -/
theorem projected.physical_retested_replay {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (hp : 0 < p)
    (S : Segment Z I E) (Sh : S.Hits)
    (retest : S.retention.chronological S.clock)
    (primitive : ∃ (g : Retention Z.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ S.retention.sameInsertion g)
    (calculus : Packages.FormulaPacketClosure source)
    (refs : Fin r ↪ Fin (I.n+I.k)) (added : References S refs)
    (basePick : ℕ → ℕ) (hbase : StrictMono basePick) :
    Reached source fun W' => Reached source fun U' => Reached source fun Z' => Reached source fun I' =>
      Reached source fun D =>
      ∃ (C : Segment X X W') (V : Segment Z' I' D) (q : Retention W' U')
        (t v : ℕ → ℕ) (refs' : Fin r ↪ Fin (I'.n+I'.k))
        (secW : SectionOf W' Z') (secU : SectionOf U' I'),
        C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Structural) ∧
        q.LiteralStart id ∧ q.chronological id ∧ V.retention.LiteralStart id ∧ q.sameInsertion V.retention ∧
        V.Hits ∧ StrictMono t ∧ StrictMono v ∧ (∃ extra : ℕ → ℕ, StrictMono extra ∧ t = basePick ∘ extra) ∧
        C.index = s ∘ S.index ∘ t ∧ V.clock = id ∧ V.index = v ∧
        Z.SelectedFields Z' (S.index ∘ t) ∧
        I.FieldsAt I' (S.atStart ∘ E.anchors.point ∘ t) (I.indexAt E S.earlier ∘ t) ∧
        E.SelectedFields D (t ∘ v) ∧ I'.AnchorsKept D V.earlier ∧
        HEq V.input S.input ∧ HEq V.atStart S.atStart ∧ HEq V.changes S.changes ∧
        HEq V.retention.position S.retention.position ∧ HEq V.oldFree S.oldFree ∧
        HEq V.retention.node S.retention.node ∧ HEq V.retention.free S.retention.free ∧
        HEq refs' refs ∧ References V refs' ∧
        (∀ M, Factors.named M I'.instructions = Factors.named M I.instructions) ∧
        (∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
          (E.atStep (I.path.length+j)).FieldsAt (D.atStep (I'.path.length+j))
            ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
            ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ s) ∧
            ∃ (old : I.Earlier (E.atStep (I.path.length+j))) (new : I'.Earlier (D.atStep (I'.path.length+j))),
              HEq (I'.inputAt _ new) (I.inputAt _ old)) ∧
        (∀ a, W'.anchors.point a (Fin.castAdd W'.k (Fin.cast secW.1.symm (Fin.last Z'.n))) = w (S.index (t a))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,HW,_,_,_,_,_,_,_,_,_,HU,_,_,_,_,_,_,_,_,_,HZ,_,_,_,_,_,_,_,_,_,HI,
    _,_,_,_,_,_,_,_,_,HD,C,V,q,t,v,refs',secW,secU,Cp,Ch,Cst,qstart,qchron,Vstart,qins,Vh,ht,hv,
    chosen,Cidx,Vclock,Vindex,refZ,refI,refE,kept,input,map,changes,position,oldFree,node,free,
    refsEq,added',names,stages,physical,_⟩ := h.physical_retested_replay_with_geometry hp S Sh retest primitive calculus refs added basePick hbase
  apply HW.endpoint.reached
  apply HU.endpoint.reached
  apply HZ.endpoint.reached
  apply HI.endpoint.reached
  apply HD.endpoint.reached
  exact ⟨C,V,q,t,v,refs',secW,secU,Cp,Ch,Cst,qstart,qchron,Vstart,qins,Vh,ht,hv,chosen,Cidx,Vclock,Vindex,
    refZ,refI,refE,kept,input,map,changes,position,oldFree,node,free,refsEq,added',names,stages,physical⟩

#print axioms projected.physical_retested_replay_with_ordinary_geometry
#print axioms projected.physical_retested_replay_with_regular_geometry
#print axioms projected.physical_retested_replay_with_geometry
#print axioms projected.physical_retested_replay

end Hilbert16.CleanRoom.InductionCases
