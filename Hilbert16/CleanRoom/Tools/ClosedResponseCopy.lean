import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedMatchedSections
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.PhysicalReplayGeometry
import Hilbert16.CleanRoom.Tools.PhysicalRetestedLowerReplay
import Hilbert16.CleanRoom.Tools.SectionResponseVisible
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.TrackedRegime
/-! # The copy of the response seen from the section of the parent

A response on a closed start is read on a selected cut, and seen from the
section of the ambient parent. The paired sections of the two moved charts are
matched along a common clock, and the response seen from the section is copied
onto the matched section with the same fields, the same changes and the same
input maps. The section of the matched sections is the section of the response,
since a calculation has only one section after which it makes only selections
and cuts.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:233–262,383–401,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem emb_heq {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (f : Fin a ↪ Fin b) (g : Fin a' ↪ Fin b')
    (h : ∀ i i', i.val = i'.val → (f i).val = (g i').val) : HEq f g := by
  subst ha hb
  apply heq_of_eq
  apply Function.Embedding.ext
  intro i
  exact Fin.ext (h i i rfl)

namespace Segment

variable {W J Z I E : Endpoint source}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The copy of the response seen from the section of the parent onto the
matched section. Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:233–262,383–401,636–659`. -/
theorem closed_response_copy (calculus : Packages.FormulaPacketClosure source)
    (S : Segment Z I E) (hits : S.Hits) (closed : S.retention.Closed S.clock) (quiet : S.retention.NoQuietStores)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select)
    (x : ℕ → Space (W.n+W.k)) (w : ℕ → ℝ) (small : Tendsto w atTop (𝓝 0))
    (track : Tracks W.anchors.point W.b x (W.indexAt Z (sect.2.2.2.1.trans pick)))
    (physical : ∀ i, x i (Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J.n))) = w i)
    (unchanged : ∀ i l, l ≠ Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J.n)) →
      x i l = W.inputAt Z (sect.2.2.2.1.trans pick) (Z.anchors.point i) l)
    (admitted : ∀ᶠ i in atTop, x i ∈ W.field.core.realDomain)
    {test : ℕ → Prop} (condition : ∀ᶠ i in atTop, test i)
    (basePick : ℕ → ℕ) (hbase : StrictMono basePick)
    {K U₁ E' : Endpoint source} (before : K.Earlier I) (sec₁ : SectionOf U₁ K) {rest : List Instruction}
    (restSteps : I.instructions = K.instructions ++ rest) (restFront : ∀ i ∈ rest, i.Front)
    (T : Segment E E E') (plainT : T.Plain) (hitsT : T.Hits)
    (B : Segment J J Z) (plainB : B.Plain)
    (Wr : Segment J K E') (hitsWr : Wr.Hits) (ins : S.retention.sameInsertion Wr.retention)
    (count : J.d = K.d) (clock : Wr.index = B.index ∘ (S.extend T).index)
    {r₀ : ℕ} (refs : Fin r₀ ↪ Fin (K.n+K.k)) (added : References Wr refs) :
    ∃ (W' U' Z' K' D : Endpoint source) (q : Retention W' U') (r : Retention Z' K')
      (hW : W.Earlier W') (v : ℕ → ℕ) (secW : SectionOf W' Z') (secU : SectionOf U' K')
      (V : Segment Z' K' D) (v₁ : ℕ → ℕ) (refs' : Fin r₀ ↪ Fin (K'.n+K'.k)),
      StrictMono v ∧ (∃ extra : ℕ → ℕ, StrictMono extra ∧ v = basePick ∘ extra) ∧
      q.Closed id ∧ r.Closed id ∧ q.sameInsertion r ∧ Z'.d = K'.d ∧
      W.FieldsAt W' (x ∘ (S.extend T).index ∘ v)
        (W.indexAt Z (sect.2.2.2.1.trans pick) ∘ (S.extend T).index ∘ v) ∧
      HEq (W.inputAt W' hW) (@id (Space (W.n+W.k))) ∧
      W.indexAt W' hW = W.indexAt Z (sect.2.2.2.1.trans pick) ∘ (S.extend T).index ∘ v ∧
      W'.instructions = W.instructions ++ [.select,.adjust] ∧
      (∀ M, Factors.named M K'.instructions = Factors.named M K.instructions) ∧
      (∀ a, test ((S.extend T).index (v a))) ∧
      J.SelectedFields Z' (Wr.index ∘ v) ∧
      K.FieldsAt K' (Wr.atStart ∘ E'.anchors.point ∘ v) (K.indexAt E' Wr.earlier ∘ v) ∧
      StrictMono v₁ ∧ V.Hits ∧ V.retention = r ∧ V.clock = id ∧ V.index = v₁ ∧
      HEq V.changes Wr.changes ∧ HEq V.input Wr.input ∧ HEq V.atStart Wr.atStart ∧
      HEq V.retention.position Wr.retention.position ∧ HEq V.oldFree Wr.oldFree ∧
      HEq V.retention.node Wr.retention.node ∧ HEq V.retention.free Wr.retention.free ∧
      HEq refs' refs ∧ References V refs' ∧
      E'.SelectedFields D (v ∘ v₁) ∧ K'.AnchorsKept D V.earlier ∧
      (∀ j ≤ (E'.instructions.drop K.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E'.atStep (K.path.length+j)).FieldsAt (D.atStep (K'.path.length+j))
          ((E'.atStep (K.path.length+j)).inputAt E' (E'.atStep_earlier _) ∘ E'.anchors.point ∘ s)
          ((E'.atStep (K.path.length+j)).indexAt E' (E'.atStep_earlier _) ∘ s) ∧
        ∃ (old : K.Earlier (E'.atStep (K.path.length+j))) (new : K'.Earlier (D.atStep (K'.path.length+j))),
          HEq (K'.inputAt _ new) (K.inputAt _ old)) ∧
      Wr.ReplayGeometry V := by
  have hitsS' : (S.extend T).Hits := hits.extend hitsT plainT
  obtain ⟨K₂,before₂,rest₂,restSteps₂,restFront₂,⟨U₂,sec₂⟩,W',U',Z',K',q,r,hW,v,secW,secU,hv,extraReceipt,
    qcl,rcl,rins,rd,_,Wref,selectZ,selectK,node,free,Wmap,Wtime,Wsteps,named,commonRegs,goodTest⟩ :=
    (S.extend T).closed_matched_sections hitsS' closed quiet sect pick tail steps only x w small track physical
      unchanged admitted condition basePick hbase
  have hK : K₂ = K :=
    Endpoint.front_section_unique before₂ before sec₂ sec₁ restSteps₂ restSteps restFront₂ restFront
  subst K₂
  -- the base of the response seen from the section
  have selJ : J.SelectedFields Z (J.indexAt Z pick) := pick.select_only_receipt tail steps only
  have physical' : J.SelectedFields Z' (Wr.index ∘ v) := by
    have e : Wr.index ∘ v = J.indexAt Z pick ∘ ((S.extend T).index ∘ v) := by
      rw [clock, plainB.index]
      rfl
    rw [e]
    exact selJ.trans selectZ
  -- the retained indices of the copy
  obtain ⟨dZn, _⟩ := pick.select_only_dims tail steps only
  have dZ' : Z'.n = Z.n := by
    obtain ⟨_,_,e,_,_,_⟩ := selectZ
    rw [← e]
    rfl
  have dK' : K'.n = K.n := by
    obtain ⟨_,_,e,_,_,_⟩ := selectK
    rw [← e]
    rfl
  have node' : HEq r.node Wr.retention.node := node.trans ins.1.symm
  have free' : HEq r.free Wr.retention.free := free.trans ins.2.1.symm
  have ordinary' : HEq r.ordinary Wr.retention.ordinary := by
    apply emb_heq (dZ'.trans dZn) dK' r.ordinary Wr.retention.ordinary
    intro a a' h
    rw [rcl.passive.1 a, ins.2.2.1.1 a']
    omega
  have slot' : HEq r.slot Wr.retention.slot :=
    Segment.paired_slots physical' selectK Wr.retention r count rd
  obtain ⟨D,V,v₁,refs',hv₁,Vh,Vret,Vclock,Vindex,changes,input,map,positions,oldFree,refsEq,added',selected,
    keep,stages,geometry⟩ :=
    Segment.replay_on_paired_references_with_geometry Wr hitsWr calculus v hv commonRegs physical' selectK r
      rcl.starts node' free' ordinary' slot' refs added
  refine ⟨W',U',Z',K',D,q,r,hW,v,secW,secU,V,v₁,refs',hv,extraReceipt,qcl,rcl,rins,rd,Wref,Wmap,Wtime,Wsteps,
    named,goodTest,physical',selectK,hv₁,Vh,Vret,Vclock,Vindex,changes,input,map,positions,oldFree,?_,?_,
    refsEq,added',selected,keep,stages,geometry⟩
  · rw [Vret]
    exact node'
  · rw [Vret]
    exact free'

#print axioms closed_response_copy

end Segment

end Hilbert16.CleanRoom
