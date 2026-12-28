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
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PhysicalAxisOnClock
import Hilbert16.CleanRoom.Tools.ProjectedAxisData
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalReference
import Hilbert16.CleanRoom.Tools.PromotionCompletedPhysicalParentOnClock
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.TrackedRegime
/-! # The physical reference of a projected center after retesting

The selected retest determines both physical parents on the same
clock, with the original derivative axis and the same retained input
coordinates. Source: `05-elimination.tex:383–401,710–748,818–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected active lower calculation has a matching physical
parent at the original desired transverse input. Both immediate
sections retain the exact selected old and active lower fields,
and the original physical parent has its complete derivative axis
and exact original hits. -/
theorem projected.physical_reference_of_retested_lower
    {X Z I : Endpoint source} {i : Fin (X.d+1)} {r : ℕ} {j : Fin (Z.d+1)} {l : ℕ}
    {clock : ℕ → ℕ} {w : ℕ → ℝ} (projection : projected X i r Z j l clock w)
    (positive : 0 < r) (p : Retention Z I) {s : ℕ → ℕ} (chron : p.chronological s)
    (primitive : ∃ (g : Retention Z.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (reference : ℕ → ℕ) (href : StrictMono reference) :
    ∃ (H : ProjectedPhysicalCenter X Z clock w) (v : ℕ → ℕ) (G D : Endpoint source)
      (sd : SectionOf G D) (g : Retention H.ambient G),
      H.HasAxis i r j l ∧ StrictMono v ∧ (∃ a : ℕ → ℕ, StrictMono a ∧ v = reference ∘ a) ∧
      H.selection = s ∘ v ∧ I.SelectedFields D v ∧ g.LiteralStart id ∧ p.sameInsertion g ∧
      (g.ordinary (Fin.cast H.zeroSection.1.symm (Fin.last H.lower.n))).val = D.n ∧
      (∀ a, G.anchors.point a sd.transverseIndex = w (s (v a))) ∧
      ∃ (U K : Endpoint source) (before : K.Earlier I) (sec : SectionOf U K)
        (R : Segment U U G) (tail : List Instruction),
        I.instructions = K.instructions ++ tail ∧ (∀ i ∈ tail, i = .select) ∧
        U.SameCalculatedFields G ∧ G.instructions = U.instructions ++ [.select,.select,.adjust] ∧ HEq (U.inputAt G R.earlier) (id : Space (U.n+U.k) → Space (U.n+U.k)) ∧
        U.indexAt G R.earlier = U.indexAt I (sec.2.2.2.1.trans before) ∘ v ∧
        ∀ a, HEq (G.anchors.point a) (Function.update (U.inputAt I (sec.2.2.2.1.trans before) (I.anchors.point (v a))) sec.transverseIndex (w (s (v a)))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,HY,_,_,_,_,_,_,_,_,_,HW,_,_,_,_,_,_,_,_,_,HJ,
    z,a,dim,start,step,pick,axisH,B,sect,Bp,Bst,tick,tail,x,track,physical,unchanged,exactHits⟩ :=
    projection.physical_reference_receipts positive
  let Y := HY.endpoint
  let W := HW.endpoint
  let J := HJ.endpoint
  let later := step.trans pick
  obtain ⟨tail,steps,only⟩ := tail
  have small : Tendsto w atTop (𝓝 0) := by
    obtain ⟨_,_,_,_,_,small,_⟩ := projection
    exact small
  obtain ⟨N,good⟩ := eventually_atTop.mp ((chron.1.1.comp href).tendsto_atTop.eventually exactHits)
  let shift (i : ℕ) := i+N
  have hshift : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h _
  let u := reference ∘ shift
  have hu : StrictMono u := href.comp hshift
  obtain ⟨U,v,BA,HA,BG,HG,S,R,E,D,se,sd,g,hv,chosen,oldFields,newFields,Sp,Rp,Ssteps,Rsteps,Sinput,Rinput,index,starts,ins,pos,width,height,
    oldPoint,K,before,sec,rest,restSteps,restOnly,newIndex,newPoint⟩ :=
      p.completed_physical_parent_receipt_on_clock chron primitive sect pick tail steps only u hu small
  obtain ⟨k,hk,eq⟩ := chosen
  have selected : ∃ t : ℕ → ℕ, StrictMono t ∧ v = reference ∘ t := ⟨shift ∘ k,hshift.comp hk,eq⟩
  have exactPhysical (i : ℕ) : X.inputAt Y axisH.1 (Y.inputAt W start (x (s (v i)))) = X.anchors.point (clock (s (v i))) := by
    rw [eq]
    exact (good (shift (k i)) (Nat.le_add_left _ _)).2.2
  have trans : sect.transverseIndex = Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a)) := by
    apply Fin.ext
    change J.n = a
    have h := sect.1
    change W.n = a+1 at dim
    change W.n = J.n+1 at h
    omega
  have points (i : ℕ) : BA.point i = x (s (v i)) := by
    rw [oldPoint,trans]
    funext j
    by_cases atAxis : j = Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a))
    · subst j
      rw [Function.update_self,physical]
    · rw [Function.update_of_ne atAxis,unchanged (s (v i)) j atAxis]
  obtain ⟨C₀,C₀p,C₀h,_,_,C₀st⟩ := axis_segment axisH
  let C₁ := C₀.extend B
  let C := C₁.extend S
  have Cp : C.Plain := C₀p
  have C₁idx : C₁.index = X.indexAt Y axisH.1 ∘ Y.indexAt W start := by
    rw [Segment.extend_index,C₀p.index]
  have Cidx : C.index = clock ∘ (s ∘ v) := by
    rw [Segment.extend_index,C₁idx,index]
    funext i
    exact tick (s (v i))
  have Ch : C.Hits := Cp.hits (fun i => by
    rw [Segment.extend_input,Segment.extend_input,C₀p.input,Cidx]
    change X.inputAt Y axisH.1 (Y.inputAt W start (W.inputAt HA.endpoint S.earlier (BA.point i))) = X.anchors.point (clock (s (v i)))
    rw [Sinput,id_eq,points]
    exact exactPhysical i)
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
  let H : ProjectedPhysicalCenter X Z clock w := ⟨HA.endpoint,E,C,se,Cp,Ch,Cst,s ∘ v,chron.1.1.comp hv,Cidx,oldFields,width⟩
  let Z' := Z.select id strictMono_id
  have sel : Z.SelectedFields Z' id := Endpoint.selectedFields_select Z id strictMono_id
  have fields : Z'.SelectedFields E (s ∘ v) := sel.cancel oldFields
  let pick' : J.Earlier Z' := pick.trans (Z.history.subsequence_earlier id strictMono_id)
  have baseSteps : Z'.instructions = Z.instructions ++ [.select] := Z.history.subsequence_instructions id strictMono_id
  have steps' : Z'.instructions = J.instructions ++ (tail ++ [.select]) := by rw [baseSteps,steps,List.append_assoc]
  have only' : ∀ i ∈ tail ++ [.select], i = .select := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact only i h
    · simpa using h
  obtain ⟨b,u,dimY,slot,stored⟩ := projection.axis_data_at_section axisH start step pick sect tail steps only
  have adjusted : HA.endpoint.instructions = W.instructions ++ [.select,.select,.adjust] := by
    rw [← S.expands,Ssteps]
    rfl
  have axisReceipt : H.HasAxis i r j l := by
    refine ⟨id,s ∘ v,strictMono_id,chron.1.1.comp hv,rfl,fields,Y,W,J,z,start,step,pick',S.earlier,axisH,sect,
      ⟨BA,HA,rfl⟩,heq_of_eq Sinput,⟨tail ++ [.select],steps',only'⟩,b,u,dimY,slot,stored,adjusted⟩
  have adjustedNew : HG.endpoint.instructions = U.instructions ++ [.select,.select,.adjust] := by
    rw [← R.expands,Rsteps]
    rfl
  exact ⟨H,v,HG.endpoint,D,sd,g,axisReceipt,hv,selected,rfl,newFields,starts,ins,pos,height,U,K,before,sec,R,rest,
    restSteps,restOnly,⟨BG,HG,rfl⟩,adjustedNew,heq_of_eq Rinput,newIndex,fun i => heq_of_eq (newPoint i)⟩

#print axioms projected.physical_reference_of_retested_lower

end Hilbert16.CleanRoom.InductionCases
