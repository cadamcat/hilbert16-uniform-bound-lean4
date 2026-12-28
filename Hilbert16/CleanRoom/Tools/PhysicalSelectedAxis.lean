import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PhysicalReanchor
import Hilbert16.CleanRoom.Tools.ProjectSelection
import Hilbert16.CleanRoom.Tools.ProjectedAxisData
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalReference
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.SelectedCenterAnchors
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedReferenceSection
import Hilbert16.CleanRoom.TrackedRegime
/-! # The original normalized direction in the physical zero section -/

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
theorem projected.physical_selected_section_axis_receipt {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (hp : 0 < p) :
    Reached source fun U => Reached source fun K =>
      ∃ (C : Segment X X U) (t : ℕ → ℕ) (a : ℕ) (dim : U.n = a+1),
        SectionOf U K ∧ C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Structural) ∧
        StrictMono t ∧ C.index = s ∘ t ∧ Z.SelectedFields K t ∧
        (∀ q, U.anchors.point q (Fin.castAdd U.k (Fin.cast dim.symm (Fin.last a))) = w (t q)) ∧
        ∃ (Y W J : Endpoint source) (z : Fin Y.n) (start : Y.Earlier W)
          (step : W.Earlier J) (pick : J.Earlier Z) (physical : W.Earlier U),
          axis X i p Y z ∧ SectionOf W J ∧ W.SameCalculatedFields U ∧
          HEq (W.inputAt U physical) (id : Space (W.n+W.k) → Space (W.n+W.k)) ∧
          (∃ tail : List Instruction, Z.instructions = J.instructions ++ tail ∧ ∀ c ∈ tail, c = .select) ∧
          ∃ (b : Space J.n) (u : Space 1), Y.n = J.n+1 ∧ j.val = Y.d+1 ∧
            W.instructions = Y.instructions ++
              [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
              Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last J.n))^[p-1]
                (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J.n+1) Y.m Y.k)) ∧
            U.instructions = W.instructions ++ [.select,.select,.adjust] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,HY,_,_,_,_,_,_,_,_,_,HW,_,_,_,_,_,_,_,_,_,HJ,
    z,a,dim,start,step,pick,axisH,B,sect,Bp,Bst,tick,tail,x,track,physical,unchanged,exactHits⟩ :=
    h.physical_reference_receipts hp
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
  apply H'.endpoint.reached
  apply K.reached
  refine ⟨C,t,a,dim,section',Cp,Ch,Cst,ht,Cidx,lower,?_,Y,W,J,z,start,step,pick,S.earlier,
    axisH,sect,⟨B',H',rfl⟩,heq_of_eq inp,⟨tail,steps,all⟩,?_⟩
  · intro q
    change B'.point q (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a))) = w (t q)
    rw [points,Function.comp_apply,physical]
  · obtain ⟨b,u,dimY,slot,stored⟩ := h.axis_data_at_section axisH start step pick sect tail steps all
    refine ⟨b,u,dimY,slot,stored,?_⟩
    rw [← S.expands,Ssteps]
    rfl

/-- The selected physical section also retains its derivative coordinate. -/
theorem projected.physical_selected_section_axis {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (hp : 0 < p) :
    Reached source fun U => Reached source fun K =>
      ∃ (C : Segment X X U) (t : ℕ → ℕ) (a : ℕ) (dim : U.n = a+1),
        SectionOf U K ∧ C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Structural) ∧
        StrictMono t ∧ C.index = s ∘ t ∧ Z.SelectedFields K t ∧
        (∀ q, U.anchors.point q (Fin.castAdd U.k (Fin.cast dim.symm (Fin.last a))) = w (t q)) ∧
        ∃ (Y W J : Endpoint source) (z : Fin Y.n) (start : Y.Earlier W)
          (step : W.Earlier J) (pick : J.Earlier Z) (physical : W.Earlier U),
          axis X i p Y z ∧ SectionOf W J ∧ W.SameCalculatedFields U ∧
          HEq (W.inputAt U physical) (id : Space (W.n+W.k) → Space (W.n+W.k)) ∧
          (∃ tail : List Instruction, Z.instructions = J.instructions ++ tail ∧ ∀ c ∈ tail, c = .select) ∧
          ∃ (b : Space J.n) (u : Space 1), Y.n = J.n+1 ∧ j.val = Y.d+1 ∧
            W.instructions = Y.instructions ++
              [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
              Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last J.n))^[p-1]
                (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J.n+1) Y.m Y.k)) := by
  apply Reached.elim (h.physical_selected_section_axis_receipt hp)
  intro U data
  apply U.reached
  apply Reached.elim data
  intro K data
  apply K.reached
  obtain ⟨C,t,a,dim,sect,plain,hits,structural,strict,time,fields,width,Y,W,J,z,start,step,pick,physical,axisH,sectionW,frame,input,tail,b,u,dimY,slot,stored,_⟩ := data
  exact ⟨C,t,a,dim,sect,plain,hits,structural,strict,time,fields,width,Y,W,J,z,start,step,pick,physical,axisH,sectionW,frame,input,tail,b,u,dimY,slot,stored⟩

#print axioms projected.physical_selected_section_axis_receipt
#print axioms projected.physical_selected_section_axis

end Hilbert16.CleanRoom.InductionCases
