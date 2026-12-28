import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedCount
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.EndSlotCopy
import Hilbert16.CleanRoom.Tools.ExactSlotReplay
import Hilbert16.CleanRoom.Tools.PaddedQuietCopy
import Hilbert16.CleanRoom.Tools.PairwiseReplay
import Hilbert16.CleanRoom.Tools.PhysicalReplayGeometry
import Hilbert16.CleanRoom.Tools.ProjectedAxisData
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalReference
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SlottedMatchedSections
import Hilbert16.CleanRoom.TrackedRegime
/-! # The copy of a closed block on the physical section of the center

A block on a strict closed start of the center chart, whose start ends with its
section followed by selections, is copied onto the physical section of the
center. The parent before the section of the center is selected, selected again
and corrected to the physical points along the hits of the block, which gives
the physical center. The parent before the section of the start is selected,
selected again and corrected to the readings of the final anchors with the
physical transverse value, so its section carries the fields of the start at
the readings. The two sections are compared by a closed comparison on the
identity clock, and the changes of the block are replayed at the readings. The
copy reads the old maps along a selection of the old hits, and its start is
anchored at the readings of its final anchors.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:233–262,383–401,636–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A closed block of the center chart, whose start ends with its section and
selections, has a copy on the physical section of the center, selected along
its hits: the start of the copy is the section of the physical parent of the
start, moved to the readings of the final anchors, and the copy is anchored at
the readings of its final anchors. -/
theorem projected.closed_slotted_copy
    {X Z I V : Endpoint source} {i : Fin (X.d+1)} {r : ℕ} {j : Fin (Z.d+1)} {l : ℕ}
    {clock : ℕ → ℕ} {w : ℕ → ℝ} (projection : projected X i r Z j l clock w)
    (positive : 0 < r) (calculus : Packages.FormulaPacketClosure source)
    (Bk : Segment Z I V) (hits : Bk.Hits) (closed : Bk.retention.Closed Bk.clock)
    (quiet : Bk.retention.NoQuietStores) (tailI : Instruction.SelectTail I.instructions)
    (reference : ℕ → ℕ) (href : StrictMono reference) :
    ∃ (H : ProjectedPhysicalCenter X Z clock w) (v : ℕ → ℕ) (G D V' : Endpoint source)
      (sd : SectionOf G D) (g : Retention H.ambient G) (B' : Segment H.lower D V') (τ : ℕ → ℕ),
      H.HasAxis i r j l ∧ StrictMono v ∧ (∃ a : ℕ → ℕ, StrictMono a ∧ v = reference ∘ a) ∧
      H.selection = Bk.index ∘ v ∧ g.Closed id ∧ Bk.retention.sameInsertion g ∧ H.ambient.d = G.d ∧
      (∀ a, g.project (G.anchors.point a) = H.ambient.anchors.point a) ∧
      (∀ a, G.anchors.point a sd.transverseIndex = w (Bk.index (v a))) ∧
      I.FieldsAt D (I.inputAt V Bk.earlier ∘ V.anchors.point ∘ v) (I.indexAt V Bk.earlier ∘ v) ∧
      (∃ (U K : Endpoint source) (before : K.Earlier I) (sec : SectionOf U K) (hU : U.Earlier G)
        (rest : List Instruction),
        I.instructions = K.instructions ++ rest ∧ (∀ c ∈ rest, c = .select) ∧
        U.SameCalculatedFields G ∧ G.instructions = U.instructions ++ [.select,.select,.adjust] ∧
        HEq (U.inputAt G hU) (id : Space (U.n+U.k) → Space (U.n+U.k)) ∧
        U.indexAt G hU = U.indexAt V ((sec.2.2.2.1.trans before).trans Bk.earlier) ∘ v ∧
        ∀ a, HEq (G.anchors.point a) (Function.update (U.inputAt V ((sec.2.2.2.1.trans before).trans Bk.earlier)
          (V.anchors.point (v a))) sec.transverseIndex (w (Bk.index (v a))))) ∧
      B'.retention.Closed B'.clock ∧ B'.clock = id ∧ g.sameInsertion B'.retention ∧ H.lower.d = D.d ∧
      StrictMono τ ∧ Bk.QuietCopy B' H.selection τ ∧ HEq B'.changes Bk.changes ∧
      Bk.ReplayGeometry B' ∧
      (∀ j ≤ (V.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (V.atStep (I.path.length+j)).FieldsAt (V'.atStep (D.path.length+j))
          ((V.atStep (I.path.length+j)).inputAt V (V.atStep_earlier _) ∘ V.anchors.point ∘ s)
          ((V.atStep (I.path.length+j)).indexAt V (V.atStep_earlier _) ∘ s) ∧
          ∃ (old : I.Earlier (V.atStep (I.path.length+j))) (new : D.Earlier (V'.atStep (D.path.length+j))),
            HEq (D.inputAt _ new) (I.inputAt _ old)) ∧
      ∀ a, D.inputAt V' B'.earlier (V'.anchors.point a) = D.anchors.point (D.indexAt V' B'.earlier a) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,HY,_,_,_,_,_,_,_,_,_,HW,_,_,_,_,_,_,_,_,_,HJ,
    z,a,dim,start,step,pick,axisH,Bc,sect,Bp,Bst,tick,tail,x,track,physical,unchanged,exactHits⟩ :=
    projection.physical_reference_receipts positive
  let Y := HY.endpoint
  let W := HW.endpoint
  let J := HJ.endpoint
  obtain ⟨tail,steps,only⟩ := tail
  have small : Tendsto w atTop (𝓝 0) := by
    obtain ⟨_,_,_,_,_,small,_⟩ := projection
    exact small
  have trans : sect.transverseIndex = Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a)) := by
    apply Fin.ext
    change J.n = a
    have h := sect.1
    change W.n = a+1 at dim
    change W.n = J.n+1 at h
    omega
  have physical' : ∀ q, x q (Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J.n))) = w q := by
    intro q
    change x q sect.transverseIndex = w q
    rw [trans]
    exact physical q
  have unchanged' : ∀ q l, l ≠ Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J.n)) →
      x q l = W.inputAt Z (sect.2.2.2.1.trans pick) (Z.anchors.point q) l := by
    intro q l ne
    have ne' : l ≠ Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a)) := by
      rw [← trans]
      exact ne
    exact unchanged q l ne'
  have admitted : ∀ᶠ q in atTop, x q ∈ W.field.core.realDomain := exactHits.mono fun _ h => h.1
  obtain ⟨U,K,before,sec,W',U',Z',K',q,r',hW,hU,v,secW,secU,hv,chosen,⟨rest,restSteps,restOnly⟩,
    qcl,rcl,insQ,rins,names,rd,qhits,rhits,Wref,Uref,selectZ,selectI,rnode,rfree,Wmap,Wtime,Umap,Utime,
    Wsteps,Usteps,commonRegs,goodTest⟩ :=
    Bk.closed_slotted_sections hits closed quiet tailI sect pick tail steps only x w small track physical'
      unchanged' admitted exactHits reference href
  -- the physical parent of the center and its section
  have WrefCopy := Wref
  obtain ⟨BA,HA,hA,_,pointsA,_⟩ := WrefCopy
  subst hA
  have selectZCopy := selectZ
  obtain ⟨BZ,HZ,hZ,_,_,_⟩ := selectZCopy
  subst hZ
  have selectICopy := selectI
  obtain ⟨BI,HI,hI,_,_,_⟩ := selectICopy
  subst hI
  have UrefCopy := Uref
  obtain ⟨BU,HU,hUe,_,pointsU,_⟩ := UrefCopy
  subst hUe
  let SW : Segment W W HA.endpoint :=
    { retention := Retention.identity W
      clock := id
      initial := Or.inl ⟨rfl, HEq.rfl, rfl⟩
      earlier := hW
      sameFlag := rfl
      sameFree := rfl
      changes := [.select, .select, .adjust]
      expands := by rw [Wsteps]; rfl }
  have Sinput : W.inputAt HA.endpoint SW.earlier = id := eq_of_heq Wmap
  have index : W.indexAt HA.endpoint SW.earlier = W.indexAt Z (sect.2.2.2.1.trans pick) ∘ Bk.index ∘ v := Wtime
  have exactPhysical (q : ℕ) : X.inputAt Y axisH.1 (Y.inputAt W start (x (Bk.index (v q)))) =
      X.anchors.point (clock (Bk.index (v q))) := (goodTest q).2.2
  obtain ⟨C₀,C₀p,C₀h,_,_,C₀st⟩ := axis_segment axisH
  let C₁ := C₀.extend Bc
  let C := C₁.extend SW
  have Cp : C.Plain := C₀p
  have C₁idx : C₁.index = X.indexAt Y axisH.1 ∘ Y.indexAt W start := by
    rw [Segment.extend_index,C₀p.index]
  have Cidx : C.index = clock ∘ (Bk.index ∘ v) := by
    rw [Segment.extend_index,C₁idx,index]
    funext q
    exact tick (Bk.index (v q))
  have Ch : C.Hits := Cp.hits (fun q => by
    rw [Segment.extend_input,Segment.extend_input,C₀p.input,Cidx]
    change X.inputAt Y axisH.1 (Y.inputAt W start (W.inputAt HA.endpoint SW.earlier (BA.point q))) =
      X.anchors.point (clock (Bk.index (v q)))
    rw [Sinput,id_eq,pointsA]
    exact exactPhysical q)
  have Cst : ∀ c ∈ C.changes, c.Structural := by
    intro c hc
    change c ∈ C₁.changes ++ SW.changes.map (Change.cast C₁.sameFlag.symm C₁.sameFree.symm) at hc
    rcases List.mem_append.mp hc with left | right
    · change c ∈ C₀.changes ++ Bc.changes.map (Change.cast C₀.sameFlag.symm C₀.sameFree.symm) at left
      rcases List.mem_append.mp left with left | right
      · exact C₀st c left
      · obtain ⟨c',hc',rfl⟩ := List.mem_map.mp right
        exact Change.Structural.cast _ _ (Bst c' hc')
    · obtain ⟨c',hc',rfl⟩ := List.mem_map.mp right
      change c' ∈ [Change.select, Change.select, Change.adjust] at hc'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc'
      rcases hc' with rfl | rfl | rfl <;> exact Change.Structural.cast _ _ trivial
  have width (q : ℕ) : HA.endpoint.anchors.point q secW.transverseIndex = w ((Bk.index ∘ v) q) := by
    have e : secW.transverseIndex = Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a)) := by
      apply Fin.ext
      change HZ.endpoint.n = a
      have h1 := secW.1
      change W.n = HZ.endpoint.n+1 at h1
      change W.n = a+1 at dim
      omega
    rw [e]
    change BA.point q _ = _
    rw [pointsA]
    exact physical _
  let H : ProjectedPhysicalCenter X Z clock w :=
    ⟨HA.endpoint,HZ.endpoint,C,secW,Cp,Ch,Cst,Bk.index ∘ v,hits.strict.comp hv,Cidx,selectZ,width⟩
  let Z₁ := Z.select id strictMono_id
  have sel : Z.SelectedFields Z₁ id := Endpoint.selectedFields_select Z id strictMono_id
  have fields : Z₁.SelectedFields HZ.endpoint (Bk.index ∘ v) := sel.cancel selectZ
  let pick' : J.Earlier Z₁ := pick.trans (Z.history.subsequence_earlier id strictMono_id)
  have baseSteps : Z₁.instructions = Z.instructions ++ [.select] :=
    Z.history.subsequence_instructions id strictMono_id
  have steps' : Z₁.instructions = J.instructions ++ (tail ++ [.select]) := by
    rw [baseSteps,steps,List.append_assoc]
  have only' : ∀ c ∈ tail ++ [.select], c = .select := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact only c h
    · simpa using h
  obtain ⟨bb,uu,dimY,slot,stored⟩ := projection.axis_data_at_section axisH start step pick sect tail steps only
  have axisReceipt : H.HasAxis i r j l := by
    refine ⟨id,Bk.index ∘ v,strictMono_id,hits.strict.comp hv,rfl,fields,Y,W,J,z,start,step,pick',SW.earlier,
      axisH,sect,⟨BA,HA,rfl⟩,heq_of_eq Sinput,⟨tail ++ [.select],steps',only'⟩,bb,uu,dimY,slot,stored,Wsteps⟩
  -- the block replayed at the readings
  obtain ⟨V',g',v',hv',finalF,list,maps,tick',stages,pairwise⟩ :=
    Bk.earlier.replay_completed_on_regime_pairwise calculus V.anchors id v hv commonRegs selectI
  obtain ⟨BE,HE,hE,freeE,pointsE,indexE⟩ := finalF
  subst hE
  have tailV : V.instructions.drop I.path.length = Bk.changes.flatMap Change.instructions := by
    rw [← Bk.expands]
    have hl : I.path.length = I.instructions.length := by simp [Endpoint.instructions]
    rw [hl, List.drop_left]
  let B' : Segment HZ.endpoint HI.endpoint HE.endpoint :=
    { retention := r'
      clock := id
      initial := rcl.starts
      earlier := g'
      sameFlag := Bk.sameFlag
      sameFree := Bk.sameFree
      changes := Bk.changes
      expands := by rw [list, tailV] }
  have mapEq := eq_of_heq maps
  have rfree' : r'.free = Bk.retention.free := eq_of_heq rfree
  have rord : r'.ordinary = Bk.retention.ordinary := by
    ext c
    exact (rcl.passive.1 c).trans (closed.passive.1 c).symm
  have rproj : r'.project (𝕜 := ℝ) = Bk.retention.project := by
    unfold Retention.project
    rw [rord, rfree']
    rfl
  have rpos : r'.position = Bk.retention.position := by
    unfold Retention.position
    rw [rord, rfree']
    rfl
  have rslot : r'.slot = Bk.retention.slot := by
    ext c
    exact congrArg Fin.val ((r'.slot_eq_cast rd c).trans (Bk.retention.slot_eq_cast (closed.count quiet) c).symm)
  have copy : Bk.QuietCopy B' (Bk.index ∘ v) (v ∘ v') := by
    refine ⟨selectZ, ⟨BE, HE, rfl, freeE, pointsE, indexE⟩, hv.comp hv', rfl, rfl, rfl, rfl, HEq.rfl,
      ?_, ?_, maps, ?_, heq_of_eq rpos, rnode, rfree, heq_of_eq rslot⟩
    · funext c
      show Bk.index (v (id (HI.endpoint.indexAt HE.endpoint g' c))) = Bk.index (v (v' c))
      rw [tick']
      rfl
    · apply heq_of_eq
      funext y
      show r'.project (HI.endpoint.inputAt HE.endpoint g' y) = Bk.retention.project (I.inputAt V Bk.earlier y)
      rw [mapEq, rproj]
    · rw [Change.map_cast_rfl]
      exact Change.QuietlyExtends.refl _
  have aligned : ∀ c, HI.endpoint.inputAt HE.endpoint g' (HE.endpoint.anchors.point c) =
      HI.endpoint.anchors.point (HI.endpoint.indexAt HE.endpoint g' c) :=
    fun c => (Endpoint.reading_of_fields Bk.earlier g' selectI ⟨BE, HE, rfl, freeE, pointsE, indexE⟩ maps c).symm
  have geo : Bk.ReplayGeometry B' :=
    ⟨fun c hc => by
      obtain ⟨s, _, receipt, _⟩ := stages c hc
      exact ⟨_, _, receipt⟩, pairwise⟩
  have tIdx : secU.transverseIndex = sec.transverseIndex := by
    apply Fin.ext
    change HI.endpoint.n = K.n
    have h1 := secU.1
    have h2 := sec.1
    change U.n = HI.endpoint.n+1 at h1
    omega
  have height (c : ℕ) : HU.endpoint.anchors.point c secU.transverseIndex = w (Bk.index (v c)) := by
    rw [tIdx]
    change BU.point c sec.transverseIndex = _
    rw [pointsU]
    exact Function.update_self _ _ _
  refine ⟨H,v,HU.endpoint,HI.endpoint,HE.endpoint,secU,q,B',v ∘ v',axisReceipt,hv,chosen,rfl,qcl,insQ,names,
    qhits,height,selectI,⟨U,K,before,sec,hU,rest,restSteps,restOnly,⟨BU,HU,rfl⟩,Usteps,Umap,Utime,
    fun c => heq_of_eq (congrFun pointsU c)⟩,rcl,rfl,rins,rd,hv.comp hv',copy,HEq.rfl,geo,stages,aligned⟩

#print axioms projected.closed_slotted_copy

end Hilbert16.CleanRoom.InductionCases
