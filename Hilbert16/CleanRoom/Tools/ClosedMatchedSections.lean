import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedLiftParent
import Hilbert16.CleanRoom.Tools.ClosedLiftSections
import Hilbert16.CleanRoom.Tools.ClosedPairedReferences
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedComparedSection
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedPullbackRegimes
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.PhysicalMatchedRegimes
import Hilbert16.CleanRoom.Tools.PhysicalMatchedSections
import Hilbert16.CleanRoom.Tools.PhysicalReplayModeration
import Hilbert16.CleanRoom.Tools.PhysicalSectionThroughSelection
import Hilbert16.CleanRoom.Tools.PhysicalTransverseReference
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SelectedCenterAnchors
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedReferenceSection
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.Transport
/-! # The matched sections of a closed start

The lower chart of a calculation on a closed start is read before its zero
section from an ambient parent compared by a closed comparison. At the completed
lower references both ambient charts restore the physical transverse value, and
their direct sections are compared by a closed comparison on the identity clock.
The section of the parent is reached from the lower start by selections and
product cuts; the matched section is taken at the section of the parent.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:138–155,233–262,383–401,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The direct zero section of a chart is unique. -/
theorem sectionOf_unique {W J K : Endpoint source} (hJ : SectionOf W J) (hK : SectionOf W K) : J = K := by
  have aux {W U J K : Endpoint source} {i j : Instruction} (left : ActualStep W J i)
      (right : ActualStep U K j) (same : W = U) (oi : i = .restrict J.n) (nj : j = .restrict K.n) :
      J = K := by
    cases left <;> cases right
    all_goals try (cases oi)
    all_goals try (cases nj)
    case move.move =>
      rename_i l₁ c M ok points l₂ c' N ok' points'
      subst U
      rcases W with ⟨T₀,M₀,K₀,n₀,d₀,G₀,b₀,Y₀,B₀,H₀⟩
      cases M <;> cases N
      all_goals try (cases oi)
      all_goals try (cases nj)
      case section.section => rfl
  exact aux (hJ.2.2.2.1.actual_single hJ.2.2.2.2) (hK.2.2.2.1.actual_single hK.2.2.2.2) rfl rfl rfl

namespace Retention

private theorem identity_sameInsertion_of_counts {X Y : Endpoint source} (hm : Y.m = X.m) (hk : Y.k = X.k) :
    (Retention.identity X).sameInsertion (Retention.identity Y) := by
  have node : ∀ a b : ℕ, a = b →
      HEq (OrderIso.refl (Fin a)).toOrderEmbedding (OrderIso.refl (Fin b)).toOrderEmbedding := by
    rintro a _ rfl
    rfl
  refine ⟨node _ _ hm,node _ _ hk,⟨fun i => by simp [Retention.identity],fun j hj => (hj ⟨j,rfl⟩).elim⟩,
    by simp⟩

/-- A closed comparison of either strength hits the old anchors eventually. -/
theorem Closed.hits {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.Closed s strict) : ∀ᶠ a in atTop, p.project (D.anchors.point a) = X.anchors.point (s a) := by
  cases h with
  | unchanged _ => exact Eventually.of_forall fun a => Retention.identity_project _ _
  | stage here _ => exact here.1.2.1

set_option backward.isDefEq.respectTransparency false in
/-- The direct zero sections of two charts compared by a closed comparison with
hits are compared by a closed comparison on the same clock. An unchanged
comparison has one section on both sides.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,636–659`. -/
theorem Closed.section_pair {W U J K : Endpoint source} {p : Retention W U} {sub : ℕ → ℕ}
    (cl : p.Closed sub) (names : W.d = U.d)
    (hit : ∀ᶠ a in atTop, p.project (U.anchors.point a) = W.anchors.point (sub a))
    (old : SectionOf W J) (new : SectionOf U K) :
    ∃ q : Retention J K, q.Closed sub ∧ p.sameInsertion q ∧ J.d = K.d ∧
      ∀ᶠ a in atTop, q.project (K.anchors.point a) = J.anchors.point (sub a) := by
  cases cl with
  | unchanged X =>
    obtain rfl := sectionOf_unique old new
    have frame := old.2.2.2.1.frame_eq
    refine ⟨Retention.identity _, .unchanged _, ?_, rfl, Eventually.of_forall fun a => Retention.identity_project _ _⟩
    exact identity_sameInsertion_of_counts (congrArg Sigma.fst frame).symm
      (congrArg (fun x : Σ a b : ℕ, FlagSignature a b => x.2.1) frame).symm
  | stage here pairs => exact p.closed_section_pair here pairs names hit old new

end Retention

namespace Segment

variable {W J Z I E : Endpoint source}

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The matched sections of a closed start. The lower start is read from an
ambient parent through a closed comparison; at the completed lower references
both ambient charts restore the physical transverse value, and the direct
sections of the moved charts are compared by a closed comparison on the identity
clock. The lower side is matched at the section of the parent, from which the
lower start is reached by selections and product cuts.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:138–155,233–262,383–401,636–659`. -/
theorem closed_matched_sections (S : Segment Z I E) (hits : S.Hits)
    (closed : S.retention.Closed S.clock) (quiet : S.retention.NoQuietStores)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select)
    (x : ℕ → Space (W.n+W.k)) (w : ℕ → ℝ) (small : Tendsto w atTop (𝓝 0))
    (track : Tracks W.anchors.point W.b x (W.indexAt Z (sect.2.2.2.1.trans pick)))
    (physical : ∀ i, x i (Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J.n))) = w i)
    (unchanged : ∀ i l, l ≠ Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J.n)) →
      x i l = W.inputAt Z (sect.2.2.2.1.trans pick) (Z.anchors.point i) l)
    (admitted : ∀ᶠ i in atTop, x i ∈ W.field.core.realDomain)
    {test : ℕ → Prop} (condition : ∀ᶠ i in atTop, test i)
    (basePick : ℕ → ℕ) (hbase : StrictMono basePick) :
    ∃ (K : Endpoint source) (before : K.Earlier I) (rest : List Instruction),
      I.instructions = K.instructions ++ rest ∧ (∀ i ∈ rest, i.Front) ∧
      (∃ U₀ : Endpoint source, SectionOf U₀ K) ∧
    ∃ (W' U' Z' K' : Endpoint source) (q : Retention W' U') (r : Retention Z' K')
      (hW : W.Earlier W') (v : ℕ → ℕ) (_ : SectionOf W' Z') (_ : SectionOf U' K'),
      StrictMono v ∧ (∃ extra : ℕ → ℕ, StrictMono extra ∧ v = basePick ∘ extra) ∧
      q.Closed id ∧ r.Closed id ∧ q.sameInsertion r ∧ Z'.d = K'.d ∧
      (∀ᶠ a in atTop, r.project (K'.anchors.point a) = Z'.anchors.point a) ∧
      W.FieldsAt W' (x ∘ S.index ∘ v) (W.indexAt Z (sect.2.2.2.1.trans pick) ∘ S.index ∘ v) ∧
      Z.SelectedFields Z' (S.index ∘ v) ∧
      K.FieldsAt K' (K.inputAt E (before.trans S.earlier) ∘ E.anchors.point ∘ v)
        (K.indexAt E (before.trans S.earlier) ∘ v) ∧
      HEq r.node S.retention.node ∧ HEq r.free S.retention.free ∧
      HEq (W.inputAt W' hW) (@id (Space (W.n+W.k))) ∧
      W.indexAt W' hW = W.indexAt Z (sect.2.2.2.1.trans pick) ∘ S.index ∘ v ∧
      W'.instructions = W.instructions ++ [.select,.adjust] ∧
      (∀ M, Factors.named M K'.instructions = Factors.named M K.instructions) ∧
      (∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
        ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ v)) ∧
      ∀ a, test (S.index (v a)) := by
  let old := sect.2.2.2.1.trans pick
  obtain ⟨U,K,before,q,sub,sec,qcl,ins,_,names,last,clock,map,rest,restSteps,restFront⟩ :=
    closed.parent_before_section quiet sect pick tail steps only
  let new := sec.2.2.2.1.trans before
  let h := new.trans S.earlier
  let t := U.indexAt E h
  let j := Fin.cast sect.1.symm (Fin.last J.n)
  have last' : (q.ordinary j).val = K.n := last
  have zero : U.b (q.ordinary j) = 0 := by
    have read := U.restrict_base sec.2.2.2.1 sec.2.2.2.2
    have zeros {a d : ℕ} (eq : a=d) : HEq (0 : Space a) (0 : Space d) := by
      subst d
      rfl
    exact congrFun (eq_of_heq (read.1.trans (zeros sec.1.symm))) _
  let y a := Function.update (U.inputAt E h (E.anchors.point a)) (Fin.castAdd U.k (q.ordinary j)) (w (S.index a))
  obtain ⟨v₀,hv₀,⟨extra,hExtra,readExtra⟩,trW,trU,regW,regU,fixedW,fixedU,project⟩ :=
    S.paired_physical_regimes hits old new q qcl.strictMono clock map j zero x w small track physical
      unchanged admitted basePick hbase
  have clock' : ∀ᶠ a in atTop, sub (t (v₀ a)) = W.indexAt Z old (S.index (v₀ a)) := by
    filter_upwards [(hv₀.tendsto_atTop).eventually
      ((Endpoint.indexAt_strictMono S.earlier).tendsto_atTop.eventually clock)] with a ha
    change sub (U.indexAt E h (v₀ a)) = W.indexAt Z old (S.clock (I.indexAt E S.earlier (v₀ a)))
    rw [Endpoint.indexAt_trans new S.earlier]
    exact ha
  obtain ⟨N,good⟩ := eventually_atTop.mp
    (clock'.and ((hits.strict.comp hv₀).tendsto_atTop.eventually condition))
  let a₀ (a : ℕ) := a+N
  have ha₀ : StrictMono a₀ := fun _ _ h => Nat.add_lt_add_right h _
  let v₁ := v₀ ∘ a₀
  have hv₁ := hv₀.comp ha₀
  obtain ⟨u,hu,regs⟩ := E.common_pullback_regimes (reindex E.anchors v₁ hv₁)
  let v := v₁ ∘ u
  have hv := hv₁.comp hu
  let f := a₀ ∘ u
  have hf := ha₀.comp hu
  have exactTime (a : ℕ) : sub (t (v a)) = W.indexAt Z old (S.index (v a)) :=
    (good _ (Nat.le_add_left N (u a))).1
  have goodTest (a : ℕ) : test (S.index (v a)) := (good _ (Nat.le_add_left N (u a))).2
  obtain ⟨BW,readW⟩ := regW
  obtain ⟨BU,readU⟩ := regU
  have rw' : RegimeAt W.field.core (x ∘ S.index ∘ v) := ⟨reindex BW f hf,congrArg (· ∘ f) readW⟩
  have ru' : RegimeAt U.field.core (y ∘ v) := ⟨reindex BU f hf,congrArg (· ∘ f) readU⟩
  obtain ⟨W',U',q',hW,_,qcl',names',Wref,Uref,qhits,qnode,qfree,_,_,Wmap,_,Wtime,_,Wsteps,Usteps⟩ :=
    qcl.paired_references names (t ∘ v) ((Endpoint.indexAt_strictMono h).comp hv)
      (x ∘ S.index ∘ v) (y ∘ v) (trW.selected hf) (trU.selected hf)
      (fun a => fixedW (f a)) (fun a => fixedU (f a)) rw' ru' (fun a => project (f a))
  have eqClock : sub ∘ (t ∘ v) = W.indexAt Z old ∘ S.index ∘ v := funext exactTime
  rw [eqClock] at Wref Wtime
  have commonRegs : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ v) :=
    fun j hj => regs j hj
  let eK : K.Earlier E := before.trans S.earlier
  have startReg : RegimeAt K.field.core (K.inputAt E eK ∘ E.anchors.point ∘ v) := by
    have transport {D : Endpoint source} (eq : D = K) (hD : D.Earlier E)
        (R : RegimeAt D.field.core (D.inputAt E hD ∘ E.anchors.point ∘ v)) :
        RegimeAt K.field.core (K.inputAt E eK ∘ E.anchors.point ∘ v) := by
      subst D
      exact R
    have le : K.path.length ≤ E.path.length := by
      have eq := congrArg List.length eK.instructions_eq
      simp [Endpoint.instructions,List.length_take] at eq
      omega
    exact transport eK.atStep_length (E.atStep_earlier _) (commonRegs _ le)
  have sameOld := Wref
  obtain ⟨BW',HW',rfl,freeW,readW',timeW'⟩ := sameOld
  let sJ := J.indexAt Z pick ∘ S.index ∘ v
  have hsJ := (Endpoint.indexAt_strictMono pick).comp (hits.strict.comp hv)
  have timeW : HW'.endpoint.index = J.index ∘ sJ := by
    rw [timeW']
    funext a
    exact (congrFun old.index_eq (S.index (v a))).symm.trans (congrFun pick.index_eq (S.index (v a)))
  have offAxis (a : ℕ) (l : Fin (W.n+W.k)) (ne : l.val ≠ J.n) :
      BW'.point a l = W.inputAt J sect.2.2.2.1 (J.anchors.point (sJ a)) l := by
    have ne' : l ≠ Fin.castAdd W.k j := by
      intro eq
      apply ne
      simpa only [j,Fin.val_castAdd,Fin.val_cast,Fin.val_last] using congrArg Fin.val eq
    rw [readW',Function.comp_apply,Function.comp_apply,unchanged _ _ ne',
      Endpoint.inputAt_trans sect.2.2.2.1 pick,Function.comp_apply,pick.select_only_anchors tail steps only]
    rfl
  obtain ⟨Z',secW,selectJ⟩ := sect.2.2.2.1.selected_section_at_reference sect.2.2.2.2
    sect.2.2.2.1 BW' HW' sJ hsJ freeW timeW offAxis
  have selectZ : Z.SelectedFields Z' (S.index ∘ v) := (pick.select_only_receipt tail steps only).cancel selectJ
  have offAxisU (a : ℕ) (l : Fin (U.n+U.k)) (ne : l.val ≠ K.n) :
      (y ∘ v) a l = U.inputAt E h (E.anchors.point (v a)) l := by
    have ine : l ≠ Fin.castAdd U.k (q.ordinary j) := by
      intro eq
      apply ne
      simpa only [Fin.val_castAdd,last'] using congrArg Fin.val eq
    exact Function.update_of_ne ine _ _
  obtain ⟨K',secU,selectK⟩ := Endpoint.section_through_selection_at_regime sec (Or.inl rfl) []
    (by simp) (by simp) eK v (y ∘ v) Uref startReg offAxisU
  obtain ⟨r,rcl,rins,rd,rhits⟩ := qcl'.section_pair names' (Eventually.of_forall qhits) secW secU
  have node : HEq r.node S.retention.node := rins.1.trans (qnode.trans ins.1)
  have free : HEq r.free S.retention.free := rins.2.1.trans (qfree.trans ins.2.1)
  have named (M : ℕ) : Factors.named M K'.instructions = Factors.named M K.instructions := by
    rw [secU.2.2.2.2,Usteps,List.append_assoc]
    change Factors.named M (U.instructions ++ [.select,.adjust,.restrict K'.n]) = Factors.named M K.instructions
    rw [Factors.named_section_correction,sec.2.2.2.2,Factors.named_section]
  have extraReceipt : ∃ t : ℕ → ℕ, StrictMono t ∧ v = basePick ∘ t := by
    refine ⟨extra ∘ a₀ ∘ u,(hExtra.comp ha₀).comp hu,?_⟩
    change v₀ ∘ a₀ ∘ u = _
    rw [readExtra]
    rfl
  exact ⟨K,before,rest,restSteps,restFront,⟨U,sec⟩,HW'.endpoint,U',Z',K',q',r,hW,v,secW,secU,hv,extraReceipt,
    qcl',rcl,rins,rd,rhits,Wref,selectZ,selectK,node,free,Wmap,Wtime,Wsteps,named,commonRegs,goodTest⟩

#print axioms sectionOf_unique
#print axioms Retention.Closed.hits
#print axioms Retention.Closed.section_pair
#print axioms closed_matched_sections

end Segment

end Hilbert16.CleanRoom
