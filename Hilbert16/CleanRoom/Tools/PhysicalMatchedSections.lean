import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedPairedReferences
import Hilbert16.CleanRoom.Tools.CompletedPairedSectionEndpoints
import Hilbert16.CleanRoom.Tools.CompletedPullbackRegimes
import Hilbert16.CleanRoom.Tools.MatchedSectionGeometry
import Hilbert16.CleanRoom.Tools.PhysicalMatchedParent
import Hilbert16.CleanRoom.Tools.PhysicalMatchedRegimes
import Hilbert16.CleanRoom.Tools.PhysicalReplayModeration
import Hilbert16.CleanRoom.Tools.PhysicalSectionThroughSelection
import Hilbert16.CleanRoom.Tools.PhysicalTransverseReference
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.SelectedCenterAnchors
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedReferenceSection
import Hilbert16.CleanRoom.TrackedRegime
/-! # The corresponding actual ambient and lower charts at the physical hits -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W J Z I E : Endpoint source}

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual matched lower history determines a corresponding
ambient history before its zero section. At the completed lower
references both ambient charts can restore the physical transverse
value, and their direct sections become a genuine matched start
on exactly the selected physical clock. -/
theorem matched_physical_sections (S : Segment Z I E) (hits : S.Hits)
    (retest : S.retention.chronological S.clock)
    (primitive : ∃ (g : Retention Z.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ S.retention.sameInsertion g)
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
    ∃ (W' U' Z' I' : Endpoint source) (q : Retention W' U') (r : Retention Z' I')
      (hW : W.Earlier W') (v : ℕ → ℕ)
      (secW : SectionOf W' Z') (secU : SectionOf U' I'),
      StrictMono v ∧ (∃ extra : ℕ → ℕ, StrictMono extra ∧ v = basePick ∘ extra) ∧ q.LiteralStart id ∧ q.chronological id ∧ r.LiteralStart id ∧ r.chronological id ∧
      q.sameInsertion r ∧
      W.FieldsAt W' (x ∘ S.index ∘ v) (W.indexAt Z (sect.2.2.2.1.trans pick) ∘ S.index ∘ v) ∧
      Z.SelectedFields Z' (S.index ∘ v) ∧
      I.FieldsAt I' (S.atStart ∘ E.anchors.point ∘ v) (I.indexAt E S.earlier ∘ v) ∧
      HEq r.node S.retention.node ∧ HEq r.free S.retention.free ∧ HEq r.ordinary S.retention.ordinary ∧
      HEq (W.inputAt W' hW) (@id (Space (W.n+W.k))) ∧
      W.indexAt W' hW = W.indexAt Z (sect.2.2.2.1.trans pick) ∘ S.index ∘ v ∧
      W'.instructions = W.instructions ++ [.select,.adjust] ∧
      (∀ M, Factors.named M I'.instructions = Factors.named M I.instructions) ∧
      (∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
        ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ v)) ∧
      ∀ a, test (S.index (v a)) := by
  let old := sect.2.2.2.1.trans pick
  obtain ⟨U,K,before,q,sub,sec,_,chron,prim,ins,last,clock,map,rest,restSteps,restOnly⟩ :=
    S.retention.physical_parent_before_section retest primitive sect pick tail steps only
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
    S.paired_physical_regimes hits old new q chron.1.1 clock map j zero x w small track physical unchanged admitted basePick hbase
  have clock' : ∀ᶠ a in atTop, sub (t (v₀ a)) = W.indexAt Z old (S.index (v₀ a)) := by
    filter_upwards [(hv₀.tendsto_atTop).eventually ((Endpoint.indexAt_strictMono S.earlier).tendsto_atTop.eventually clock)] with a ha
    change sub (U.indexAt E h (v₀ a)) = W.indexAt Z old (S.clock (I.indexAt E S.earlier (v₀ a)))
    rw [Endpoint.indexAt_trans new S.earlier]
    exact ha
  obtain ⟨N,good⟩ := eventually_atTop.mp (clock'.and ((hits.strict.comp hv₀).tendsto_atTop.eventually condition))
  let a₀ (a : ℕ) := a+N
  have ha₀ : StrictMono a₀ := fun _ _ h => Nat.add_lt_add_right h _
  let v₁ := v₀ ∘ a₀
  have hv₁ := hv₀.comp ha₀
  obtain ⟨u,hu,regs⟩ := E.common_pullback_regimes (reindex E.anchors v₁ hv₁)
  let v := v₁ ∘ u
  have hv := hv₁.comp hu
  let f := a₀ ∘ u
  have hf := ha₀.comp hu
  have exactTime (a : ℕ) : sub (t (v a)) = W.indexAt Z old (S.index (v a)) := (good _ (Nat.le_add_left N (u a))).1
  have goodTest (a : ℕ) : test (S.index (v a)) := (good _ (Nat.le_add_left N (u a))).2
  obtain ⟨g,u₀,gprim,gins⟩ := prim
  obtain ⟨BW,readW⟩ := regW
  obtain ⟨BU,readU⟩ := regU
  have rw' : RegimeAt W.field.core (x ∘ S.index ∘ v) := ⟨reindex BW f hf,congrArg (· ∘ f) readW⟩
  have ru' : RegimeAt U.field.core (y ∘ v) := ⟨reindex BU f hf,congrArg (· ∘ f) readU⟩
  obtain ⟨W',U',q',hW,hU,qstart,qchron,qprim,Wref,Uref,qnode,qfree,qord,Wmap,Umap,Wtime,Utime,Wsteps,Usteps⟩ :=
    chron.paired_references gprim gins (t ∘ v) ((Endpoint.indexAt_strictMono h).comp hv)
      (x ∘ S.index ∘ v) (y ∘ v) (trW.selected hf) (trU.selected hf)
      (fun a => fixedW (f a)) (fun a => fixedU (f a)) rw' ru'
      (Eventually.of_forall fun a => project (f a))
  have eqClock : sub ∘ (t ∘ v) = W.indexAt Z old ∘ S.index ∘ v := funext exactTime
  rw [eqClock] at Wref Wtime
  have commonRegs : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ v) :=
    fun j hj => regs j hj
  have startReg : RegimeAt I.field.core (S.atStart ∘ E.anchors.point ∘ v) := by
    have transport {D : Endpoint source} (eq : D = I) (hD : D.Earlier E)
        (R : RegimeAt D.field.core (D.inputAt E hD ∘ E.anchors.point ∘ v)) :
        RegimeAt I.field.core (S.atStart ∘ E.anchors.point ∘ v) := by
      subst D
      exact R
    have le : I.path.length ≤ E.path.length := by
      have eq := congrArg List.length S.earlier.instructions_eq
      simp [Endpoint.instructions,List.length_take] at eq
      omega
    exact transport S.earlier.atStep_length (E.atStep_earlier _) (commonRegs _ le)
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
      (y ∘ v) a l = U.inputAt E ((sec.2.2.2.1.trans before).trans S.earlier) (E.anchors.point (v a)) l := by
    have ine : l ≠ Fin.castAdd U.k (q.ordinary j) := by
      intro eq
      apply ne
      simpa only [Fin.val_castAdd,last'] using congrArg Fin.val eq
    exact Function.update_of_ne ine _ _
  obtain ⟨I',secU,selectI⟩ := Endpoint.section_through_selection_at_regime sec before rest restSteps restOnly
    S.earlier v (y ∘ v) Uref startReg offAxisU
  obtain ⟨r,rstart,rchron,rins⟩ := q'.paired_section_endpoints qchron qprim secW secU
  have node : HEq r.node S.retention.node := rins.1.trans (qnode.trans ins.1)
  have free : HEq r.free S.retention.free := rins.2.1.trans (qfree.trans ins.2.1)
  have ordinary := S.retention.ordinary_on_literal_copies r selectZ selectI retest.2.1 rchron.2.1
  have named (M : ℕ) : Factors.named M I'.instructions = Factors.named M I.instructions := by
    rw [secU.2.2.2.2,Usteps,List.append_assoc,restSteps]
    change Factors.named M (U.instructions ++ [.select,.adjust,.restrict I'.n]) = Factors.named M (K.instructions ++ rest)
    rw [Factors.named_section_correction,Factors.named_select_tail _ _ restOnly,sec.2.2.2.2,Factors.named_section]
  have extraReceipt : ∃ t : ℕ → ℕ, StrictMono t ∧ v = basePick ∘ t := by
    refine ⟨extra ∘ a₀ ∘ u,(hExtra.comp ha₀).comp hu,?_⟩
    change v₀ ∘ a₀ ∘ u = _
    rw [readExtra]
    rfl
  exact ⟨HW'.endpoint,U',Z',I',q',r,hW,v,secW,secU,hv,extraReceipt,qstart,qchron,rstart,rchron,rins,
    Wref,selectZ,selectI,node,free,ordinary,Wmap,Wtime,Wsteps,named,commonRegs,goodTest⟩

#print axioms matched_physical_sections

end Hilbert16.CleanRoom.Segment
