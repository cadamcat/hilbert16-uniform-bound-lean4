import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CoalescedReferenceClock
import Hilbert16.CleanRoom.Tools.CompletedAnchorRecovery
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedReferenceRoom
import Hilbert16.CleanRoom.Tools.SelectedRetentionStage
import Hilbert16.CleanRoom.Tools.SelectedStageReceipts
/-! # A selected initial chart with its actual regular continuation

Coalesce the initial reference selection of a completed regular
retest. Its selected continuation keeps the earlier and final
matched fields, the exact completed references and the chronological
comparison. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:636–649,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K : Endpoint source} {p : Retention W K} {q : Retention X J} {s t : ℕ → ℕ}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected whole retest and its actual matching ancestor
retain the specified completed-clock selection at every anchor. -/
theorem selected_completed_retest (old : X.Earlier W) (earlier : J.Earlier K)
    (chron : p.chronological s) (before : q.chronological t) (ins : p.sameInsertion q)
    (align : J.path.length + W.path.length = K.path.length + X.path.length)
    (primitive : ∃ (g : Retention W.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (kept : J.AnchorsKept K earlier) (a : ℕ → ℕ) (ha : StrictMono a) :
    ∃ (J' K' : Endpoint source) (q' : Retention X J') (p' : Retention W K')
      (h : J'.Earlier K') (u v : ℕ → ℕ), StrictMono u ∧ StrictMono v ∧ K'.first = K.first ∧
      J.SelectedFields J' (J.indexAt K earlier ∘ a ∘ u) ∧ K.SelectedFields K' (a ∘ v) ∧
      HEq q'.node q.node ∧ HEq q'.free q.free ∧ HEq q'.ordinary q.ordinary ∧
      HEq p'.node p.node ∧ HEq p'.free p.free ∧ HEq p'.ordinary p.ordinary ∧
      q'.LiteralStart (t ∘ J.indexAt K earlier ∘ a ∘ u) ∧
      q'.chronological (t ∘ J.indexAt K earlier ∘ a ∘ u) ∧ p'.chronological (s ∘ a ∘ v) ∧ p'.sameInsertion q' ∧
      (∃ (g : Retention W.first K'.first) (r : ℕ → ℕ), g.Primitive r ∧ p'.sameInsertion g) ∧
      J'.path.length + W.path.length = K'.path.length + X.path.length ∧ J'.AnchorsKept K' h ∧
      u ∘ J'.indexAt K' h = v := by
  obtain ⟨skip,bound,selected,receipts⟩ := chron.stageReceipts
  have len : K.path.length = W.path.length+skip := by
    have eq := receipts.length_eq
    rw [List.length_drop] at eq
    by_cases small : skip ≤ K.path.length
    · omega
    · have hskip : skip = 1 := by omega
      have lt := (List.getElem?_eq_some_iff.mp (selected hskip)).choose
      simp [Endpoint.instructions] at lt
      omega
  obtain ⟨K',v,hv,base,list,final,root,node,stages⟩ := K.coalesced_reference_clock skip bound (by omega) selected a ha
  have size : K'.path.length = W.path.length+1 := by
    have eq := congrArg List.length list
    simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton,List.length_drop] at eq
    omega
  have lenX : X.path.length ≤ W.path.length := by
    have eq := congrArg List.length old.instructions_eq
    simp only [Endpoint.instructions,List.length_map,List.length_take] at eq
    omega
  let J' := K'.atStep (X.path.length+1)
  let h : J'.Earlier K' := K'.atStep_earlier _
  have jLen : J'.path.length = X.path.length+1 := K'.atStep_path_length (by omega)
  obtain ⟨u,hu,oldSel,oldRoot,oldNode,oldMap⟩ := stages X.path.length (by omega)
  have initialLen : J.path.length = X.path.length+skip := by omega
  have oldEq : K.atStep (X.path.length+skip) = J := by rw [← initialLen,earlier.atStep_length]
  have transfer {A : Endpoint source} (eq : A=J) (prior : A.Earlier K)
      (selected : A.SelectedFields J' (A.indexAt K prior ∘ a ∘ u))
      (root : HEq J'.input A.input) (node : HEq J'.oldNode A.oldNode)
      (maps : HEq (J'.inputAt K' h) (A.inputAt K prior)) :
      J.SelectedFields J' (J.indexAt K earlier ∘ a ∘ u) ∧ HEq J'.input J.input ∧
        HEq J'.oldNode J.oldNode ∧ HEq (J'.inputAt K' h) (J.inputAt K earlier) := by
    subst A
    exact ⟨selected,root,node,maps⟩
  obtain ⟨initial,initialRoot,initialNode,maps⟩ := transfer oldEq (K.atStep_earlier (X.path.length+skip))
    oldSel oldRoot oldNode oldMap
  obtain ⟨p',pn,pf,po,_,stage,pass,_⟩ := chron.1.selectedCopy final (ha.comp hv) root node
  obtain ⟨q',qn,qf,qo,_,start,pass',_⟩ := before.1.selectedCopy initial ((Endpoint.indexAt_strictMono earlier).comp (ha.comp hu)) initialRoot initialNode
  have dimension : K'.n = K.n := by
    obtain ⟨_,H,eq,_,_,_⟩ := final
    exact (congrArg Endpoint.n eq).symm
  have dimension' : J'.n = J.n := by
    obtain ⟨_,H,eq,_,_,_⟩ := initial
    exact (congrArg Endpoint.n eq).symm
  have drop : K'.instructions.drop 1 = K.instructions.drop skip := by rw [list]; rfl
  have newReceipt := receipts.selectedTemplate size drop dimension pn pf (fun i hi => by
    obtain ⟨r,hr,sel,root,node,_⟩ := stages i (by omega)
    exact ⟨_,(Endpoint.indexAt_strictMono (K.atStep_earlier (i+skip))).comp (ha.comp hr),sel,root,node⟩)
  have insertion : p'.sameInsertion q' := ⟨qn.trans (ins.1.trans pn.symm),qf.trans (ins.2.1.trans pf.symm),
    pass' ins.2.2.1,by rw [dimension,dimension']; exact ins.2.2.2⟩
  obtain ⟨g,r,prim,primitiveIns⟩ := primitive
  have ins' : p'.sameInsertion g := ⟨primitiveIns.1.trans pn.symm,primitiveIns.2.1.trans pf.symm,
    primitiveIns.2.2.1,by rw [dimension]; exact primitiveIns.2.2.2⟩
  have primitive' : ∃ (g' : Retention W.first K'.first) (z : ℕ → ℕ), g'.Primitive z ∧ p'.sameInsertion g' := by
    rw [base]
    exact ⟨g,r,prim,ins'⟩
  obtain ⟨g',r',prim',ins''⟩ := primitive'
  have pchron := newReceipt.chronological_of_primitive stage (pass chron.2.1) (by omega) (fun _ => by rw [list]; rfl) prim' ins''
  have prefixReceipt := newReceipt.prefix old h insertion jLen
  have selJ : (1 : ℕ) = 1 → J'.instructions[0]? = some .select := by
    intro _
    rw [← h.instructions_eq,List.getElem?_take_of_lt (by omega : 0 < J'.path.length),list]
    rfl
  have primitiveQ : ∃ (g : Retention X.first J'.first) (z : ℕ → ℕ), g.Primitive z ∧ q'.sameInsertion g := by
    rw [old.first_eq_RestrictionAncestorFields,h.first_eq_RestrictionAncestorFields]
    exact ⟨g',r',prim',ins''.1.trans insertion.1.symm,ins''.2.1.trans insertion.2.1.symm,
      ins''.2.2.1,ins''.2.2.2.trans insertion.2.2.2.symm⟩
  obtain ⟨gQ,rQ,primQ,insQ⟩ := primitiveQ
  have qchron := prefixReceipt.chronological_of_primitive start (pass' before.2.1) (by omega) selJ primQ insQ
  have qstart : q'.LiteralStart (t ∘ J.indexAt K earlier ∘ a ∘ u) :=
    Or.inr ⟨qchron,start.formulas,start.leading,gQ,rQ,primQ,insQ⟩
  have kept' := initial.anchors_kept final (ha.comp hv) earlier h maps kept
  have clock : u ∘ J'.indexAt K' h = v := by
    funext j
    apply ha.injective
    apply K.history.strict.injective
    have time := congrFun h.index_eq j
    rw [initial.root_times,final.root_times] at time
    calc K.index (a (u (J'.indexAt K' h j))) = J.index (J.indexAt K earlier (a (u (J'.indexAt K' h j)))) :=
          congrFun earlier.index_eq _
      _ = K.index (a (v j)) := time.symm
  exact ⟨J',K',q',p',h,u,v,hu,hv,base,initial,final,qn,qf,qo,pn,pf,po,qstart,qchron,pchron,insertion,
    ⟨g',r',prim',ins''⟩,by omega,kept',clock⟩

#print axioms selected_completed_retest

end Hilbert16.CleanRoom.Retention
