import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.BlockLiteralFactors
import Hilbert16.CleanRoom.Tools.BlockSelections
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RetestsStagesFront
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.StageBlock
import Hilbert16.CleanRoom.Tools.StageStarts
import Hilbert16.CleanRoom.Tools.StageTrace
import Hilbert16.CleanRoom.Tools.TraceChangeLift
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.FlagSequences.ExponentTransport
/-! # The stages of a retest whose comparisons have their quiet cuts in front

The comparison of a retest at an earlier stage of the old chart starts the
retest of that stage, and the part of the start between two earlier stages is
an active block of the first one. When every paired comparison of the retest
is a closed start whose quiet cuts stand in the front run, so are the stage
comparison and the paired comparisons of the stage: they are the comparisons
of the retest, read on the stage.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:233–262,302–318,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Z I : Endpoint source}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison of a retest with quiet cuts in front at an earlier stage
of the old chart starts
the retest of that stage: after the same selections, every operation of the
stage is paired with its replay, with the stage comparisons, the clocks of
the stage and the actual input maps near the anchors of the stage. -/
theorem stage_starts_front {Z I : Endpoint source} (p : Retention Z I) (clock : ℕ → ℕ) {skip : ℕ}
    (within : p.FrontWithin skip)
    (selected : ∀ y ∈ I.path.take skip, y.instruction = .select)
    (steps : List.Forall₂ (p.EmbeddedStep clock) Z.path ((I.path.drop skip).take Z.path.length))
    {Y : Endpoint source} (h : Y.Earlier Z) (lt : Y.path.length < Z.path.length) :
    ∃ (W : Endpoint source) (hW : W.Earlier I) (g : Retention Y W) (t : ℕ → ℕ),
      g.Starts t ∧ g.ClosedFront t ∧ g.FrontWithin skip ∧ p.sameInsertion g ∧ W.path.length = Y.path.length + skip ∧
      (∀ y ∈ W.path.take skip, y.instruction = .select) ∧
      List.Forall₂ (g.EmbeddedStep t) Y.path (W.path.drop skip) ∧
      (∀ j : Fin (Y.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧ (p.slot j').val = (g.slot j).val) ∧
      ∀ᶠ a in atTop, t (W.indexAt I hW a) = Y.indexAt Z h (clock a) := by
  rcases h with rfl | ⟨old,mem,rfl⟩
  · exact (lt.ne rfl).elim
  obtain ⟨i,hi,hold⟩ := List.mem_iff_getElem.mp mem
  have rel := List.forall₂_iff_get.mp steps
  have hi' : i < ((I.path.drop skip).take Z.path.length).length := rel.1 ▸ hi
  have pairI := rel.2 i hi hi'
  rw [show Z.path.get ⟨i,hi⟩ = old from hold] at pairI
  generalize hnew : ((I.path.drop skip).take Z.path.length).get ⟨i,hi'⟩ = new at pairI
  obtain ⟨g,t,stage,insertion,_,slots,_,clk,_,closedG⟩ := pairI
  have getOld : Z.path[i]? = some old := by
    rw [List.getElem?_eq_getElem hi,hold]
  have dropLen : i < (I.path.drop skip).length := by
    have h2 := hi'
    simp only [List.length_take] at h2
    exact lt_of_lt_of_le h2 (min_le_right _ _)
  have newEq : new = (I.path.drop skip)[i]'dropLen := by
    rw [← hnew]
    simp
  have getNew : I.path[skip+i]? = some new := by
    rw [newEq,← List.getElem?_drop,List.getElem?_eq_getElem dropLen]
  have present : new ∈ I.path := List.mem_of_getElem? getNew
  let hW := Endpoint.before_earlier present
  have oldBefore := Endpoint.before_earlier mem
  have oldLen : old.before.path.length = i := Z.ordered _ _ getOld
  have newLen : new.before.path.length = skip+i := I.ordered _ _ getNew
  have len : new.before.path.length = old.before.path.length + skip := by omega
  -- the paired steps of the stage, re-read on the two stages
  have cut := List.forall₂_take old.before.path.length steps
  have left : ((I.path.drop skip).take Z.path.length).take old.before.path.length =
      (I.path.take new.before.path.length).drop skip := by
    rw [List.take_take,List.drop_take,newLen,oldLen,Nat.add_sub_cancel_left]
    congr 1
    omega
  rw [oldBefore.path_take_eq,left,hW.path_take_eq,← List.map_drop] at cut
  have pairs := List.forall₂_map_right_iff.mp (List.forall₂_map_left_iff.mp cut)
  have passive : g.Passive := insertion.2.2.1
  have receipts : g.StageReceipts skip := by
    unfold StageReceipts
    apply List.Forall₂.imp _ pairs
    rintro o w ⟨g',s',stage',ins',step',_⟩
    exact ⟨g',s',stage',⟨ins'.1.trans insertion.1.symm,ins'.2.1.trans insertion.2.1.symm,
      ins'.2.2.1,ins'.2.2.2.trans insertion.2.2.2.symm⟩,step'⟩
  have selectedW : ∀ y ∈ new.before.path.take skip, y.instruction = .select := by
    intro y hy
    have image := List.mem_map_of_mem (f := fun q : Position source (new.before.n+new.before.k) =>
      (⟨q.before,q.instruction,q.input ∘ new.before.inputAt I hW,
        q.index ∘ new.before.indexAt I hW⟩ : Position source (I.n+I.k))) hy
    rw [List.map_take,← hW.path_take_eq,List.take_take,
      show min skip new.before.path.length = skip by omega] at image
    exact selected _ image
  have counts := receipts.count_of_selections selectedW
  have frontW : g.FrontWithin skip := by
    obtain ⟨Q,g₀,hQ,le,cmp₀,ins₀⟩ := within
    have atQ : new.before.atStep Q.path.length = Q := by
      rw [← hW.atStep_le (by omega)]
      exact hQ.1.atStep_length
    have hQW : Q.Earlier new.before := by
      rw [← atQ]
      exact new.before.atStep_earlier _
    unfold Retention.FrontWithin
    rw [oldBefore.first_eq]
    exact ⟨Q,g₀,⟨hQW,hQ.2⟩,le,cmp₀,⟨ins₀.1.trans insertion.1.symm,ins₀.2.1.trans insertion.2.1.symm,
      ins₀.2.2.1,ins₀.2.2.2.trans insertion.2.2.2.symm⟩⟩
  have base := initial_matchesAlongFree_of_front (p := g) frontW receipts selectedW
  have admitted : ∀ᶠ a in atTop, g.FreeAdmitted (new.before.anchors.point a) :=
    stage.2.1.mono fun a hit => by
      unfold FreeAdmitted
      rw [hit]
      exact ((old.before.field.core.real_domain_product _).mp (old.before.anchors.admissible (t a))).2
  have lenDrop : (new.before.path.drop skip).length = old.before.path.length := by
    rw [List.length_drop]
    omega
  -- the step relation of the stage, with the old relation read on the stage positions
  have clean : List.Forall₂ (fun (o : Position source (old.before.n+old.before.k))
      (w : Position source (new.before.n+new.before.k)) =>
      ∃ (g' : Retention o.before w.before) (s' : ℕ → ℕ), g'.SameStage s' ∧ p.sameInsertion g' ∧
        g'.step o.instruction w.instruction ∧
        (∀ i' : Fin (o.before.d+1), ∃ j : Fin (Z.d+1), j.val = i'.val ∧ (p.slot j).val = (g'.slot i').val) ∧
        (match o.instruction with
         | .absorb _ => ∃ j : Fin (Z.d+1), j.val = o.before.d+1 ∧ (p.slot j).val = w.before.d+1
         | _ => True) ∧ g'.ClosedFront s')
      old.before.path (new.before.path.drop skip) :=
    pairs.imp fun _ _ hp => by
      obtain ⟨g',s',st,ins,stp,sl,sto,_,_,cl⟩ := hp
      exact ⟨g',s',st,ins,stp,sl,sto,cl⟩
  have embedded : List.Forall₂ (g.EmbeddedStep t) old.before.path (new.before.path.drop skip) := by
    have idx := List.forall₂_iff_get.mp clean
    apply List.forall₂_of_length_eq_of_get idx.1
    intro c hc hc'
    have data := idx.2 c hc hc'
    have oMem : old.before.path.get ⟨c,hc⟩ ∈ old.before.path := List.get_mem _ _
    have wMem' : (new.before.path.drop skip).get ⟨c,hc'⟩ ∈ new.before.path.drop skip := List.get_mem _ _
    have oGet : old.before.path[c]? = some (old.before.path.get ⟨c,hc⟩) := List.getElem?_eq_getElem hc
    have wGet : new.before.path[skip+c]? = some ((new.before.path.drop skip).get ⟨c,hc'⟩) := by
      rw [← List.getElem?_drop,List.getElem?_eq_getElem hc'] <;> rfl
    generalize old.before.path.get ⟨c,hc⟩ = o at data oMem oGet ⊢
    generalize (new.before.path.drop skip).get ⟨c,hc'⟩ = w at data wMem' wGet ⊢
    have wMem : w ∈ new.before.path := List.mem_of_mem_drop wMem'
    obtain ⟨g',s',stage',ins',step',slots',store',closed'⟩ := data
    have oAt : o.before = old.before.atStep c := by
      simp [Endpoint.atStep,oGet]
    have wAt : w.before = new.before.atStep (c+skip) := by
      simp [Endpoint.atStep,Nat.add_comm c skip,wGet]
    have same' : g.sameInsertion g' :=
      ⟨ins'.1.trans insertion.1.symm,ins'.2.1.trans insertion.2.1.symm,
        ins'.2.2.1,ins'.2.2.2.trans insertion.2.2.2.symm⟩
    have oEarly := Endpoint.before_earlier oMem
    have wEarly := Endpoint.before_earlier wMem
    refine ⟨g',s',stage',same',step',?_,?_,?_,?_,closed'⟩
    · intro i'
      have bound : i'.val < old.before.d+1 := lt_of_lt_of_le i'.isLt (Nat.succ_le_succ oEarly.d_le)
      obtain ⟨j₀,hj₀,ej₀⟩ := slots' i'
      obtain ⟨j₁,hj₁,ej₁⟩ := slots ⟨i'.val,bound⟩
      refine ⟨⟨i'.val,bound⟩,rfl,?_⟩
      have e : j₀ = j₁ := Fin.ext (hj₀.trans hj₁.symm)
      rw [← ej₁,← e,ej₀]
    · revert store'
      change (match o.instruction with
        | .absorb _ => ∃ j : Fin (Z.d+1), j.val = o.before.d+1 ∧ (p.slot j).val = w.before.d+1
        | _ => True) →
        (match o.instruction with
        | .absorb _ => ∃ j : Fin (old.before.d+1), j.val = o.before.d+1 ∧ (g.slot j).val = w.before.d+1
        | _ => True)
      have stored : ∀ {d' n' m' k' : ℕ} {f : PacketFormula d' n' m' k'},
          o.instruction = .absorb f → o.before.d + 1 ≤ old.before.d :=
        fun hf => absorb_before_lt oGet hf
      generalize o.instruction = ins at stored ⊢
      cases ins with
      | absorb f =>
        intro hp
        obtain ⟨j₀,hj₀,ej₀⟩ := hp
        have bound : o.before.d+1 < old.before.d+1 := Nat.lt_succ_of_le (stored rfl)
        obtain ⟨j₁,hj₁,ej₁⟩ := slots ⟨o.before.d+1,bound⟩
        refine ⟨⟨o.before.d+1,bound⟩,rfl,?_⟩
        have e : j₀ = j₁ := Fin.ext (hj₀.trans hj₁.symm)
        rw [← ej₁,← e,ej₀]
      | _ => intro _; trivial
    · have ref := SameStage.ancestor_clock stage' stage oEarly wEarly
      rw [Endpoint.indexAt_before oMem,Endpoint.indexAt_before wMem] at ref
      exact ref
    · have along := receipts.maps_along_endpoints (by omega) passive counts base
        (show c ≤ old.before.path.length by omega) oAt wAt oEarly wEarly g' same'
      have near := along new.before.anchors
      filter_upwards [near,admitted] with a hn ha
      have local' := hn ha
      rw [Endpoint.inputAt_before oMem,Endpoint.inputAt_before wMem] at local'
      exact local'
  have quietFront : ∀ y ∈ new.before.path.take skip, g.quietWithNames y.instruction := by
    intro y hy
    show g.quietWithNames y.instruction
    rw [selectedW y hy]
    exact ⟨trivial,trivial⟩
  have chron : g.EmbeddedSteps t := by
    unfold EmbeddedSteps
    rw [← List.take_append_drop skip new.before.path]
    exact pairedPaths_of_front (fun y hy => .inl (quietFront y hy))
      (embedded.imp fun _ _ ⟨g',s',a,b,c,d,e,f,h,_⟩ => ⟨g',s',a,b,c,d,e,f,h⟩)
  refine ⟨new.before,hW,g,t,Or.inr ⟨⟨stage,passive,Or.inr chron⟩,stage.formulas,stage.leading,
    frontW.firstCompared⟩,closedG,frontW,insertion,len,selectedW,embedded,slots,?_⟩
  have e₁ : new.before.indexAt I hW = new.index := Endpoint.indexAt_before present
  have e₂ : ∀ h' : old.before.Earlier Z, old.before.indexAt Z h' = old.index :=
    fun _ => Endpoint.indexAt_before mem
  rw [e₁,e₂]
  exact clk

set_option maxHeartbeats 2000000 in
/-- The stage of the active start at an earlier chart of the original
chart is an active block of that chart which retests its stages. -/
theorem _root_.Hilbert16.CleanRoom.Segment.RetestsStages.stage {Z I V : Endpoint source}
    {B : Segment Z I V} (stages : B.RetestsStages) {Y : Endpoint source} (h : Y.Earlier Z)
    (lt : Y.path.length < Z.path.length) :
    ∃ (W : Endpoint source) (hW : W.Earlier I) (g : Retention Y W) (t : ℕ → ℕ) (start : g.Starts t),
      (g.stageSegment t start).RetestsStages ∧ g.ClosedFront t ∧ B.retention.sameInsertion g ∧
      (∀ j : Fin (Y.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧ (B.retention.slot j').val = (g.slot j).val) ∧
      ∀ᶠ a in atTop, t (W.indexAt I hW a) = Y.indexAt Z h (B.clock a) := by
  have identityCase : Z = I → HEq B.retention (Retention.identity Z) → B.clock = id →
      ∃ (W : Endpoint source) (hW : W.Earlier I) (g : Retention Y W) (t : ℕ → ℕ) (start : g.Starts t),
        (g.stageSegment t start).RetestsStages ∧ g.ClosedFront t ∧ B.retention.sameInsertion g ∧
        (∀ j : Fin (Y.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧ (B.retention.slot j').val = (g.slot j).val) ∧
        ∀ᶠ a in atTop, t (W.indexAt I hW a) = Y.indexAt Z h (B.clock a) := by
    rintro rfl hid hc
    have hB : B.retention = Retention.identity Z := eq_of_heq hid
    have hm : Y.m = Z.m := by
      rcases h with rfl | ⟨q,hq,rfl⟩
      · rfl
      · exact (Z.history.chain.path_counts q hq).1
    have hk : Y.k = Z.k := by
      rcases h with rfl | ⟨q,hq,rfl⟩
      · rfl
      · exact (Z.history.chain.path_counts q hq).2
    refine ⟨Y,h,Retention.identity Y,id,Or.inl ⟨rfl,HEq.rfl,rfl⟩,.inl ⟨rfl,HEq.rfl,rfl⟩,.unchanged Y,?_,?_,?_⟩
    · rw [hB]
      exact Retention.identity_sameInsertion hm hk
    · intro j
      have bound : j.val < Z.d+1 := lt_of_lt_of_le j.isLt (Nat.succ_le_succ h.d_le)
      refine ⟨⟨j.val,bound⟩,rfl,?_⟩
      rw [hB]
      rfl
    · rw [hc]
      exact Eventually.of_forall fun _ => rfl
  rcases stages with ⟨eq,hid,hc⟩ | ⟨skip,front,whole,corrections,within⟩
  · exact identityCase eq hid hc
  have steps : List.Forall₂ (B.retention.EmbeddedStep B.clock) Z.path
      ((I.path.drop skip).take Z.path.length) := by
    rw [List.take_of_length_le (le_of_eq whole.length_eq.symm)]
    exact whole
  obtain ⟨W,hW,g,t,start,closedG,frontW,ins,_,selectedW,embedded,slots,clk⟩ :=
    stage_starts_front B.retention B.clock within front steps h lt
  refine ⟨W,hW,g,t,start,.inr ⟨skip,selectedW,?_,corrections.prefix (Q := g.stageSegment t start) hW h ins,
    frontW⟩,closedG,ins,slots,clk⟩
  change List.Forall₂ (g.EmbeddedStep t) Y.path (W.path.drop skip)
  exact embedded

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The operations of an exact retest after the stage of an earlier chart
are grouped into one structural change for each change of the old
continuation; the group starts at the stage of the earlier chart, which
is itself a start of the retest of that chart. -/
theorem stage_block_front (p : Retention Z I) (clock : ℕ → ℕ) {skip : ℕ} (passive : p.Passive)
    (within : p.FrontWithin skip)
    (selected : ∀ y ∈ I.path.take skip, y.instruction = .select)
    (steps : List.Forall₂ (p.EmbeddedStep clock) Z.path (I.path.drop skip))
    {Y : Endpoint source} (hY : Y.Earlier Z) (lt : Y.path.length < Z.path.length)
    (cs : List (Change Y.m Y.k)) (replayable : ∀ c ∈ cs, c.Replayable)
    (expands : Y.instructions ++ cs.flatMap Change.instructions = Z.instructions) :
    ∃ (W : Endpoint source) (hW : W.Earlier I) (g : Retention Y W) (t : ℕ → ℕ) (_ : g.Starts t)
      (cs' : List (Change W.m W.k)),
      g.ClosedFront t ∧ g.FrontWithin skip ∧ p.sameInsertion g ∧ W.path.length = Y.path.length + skip ∧
      (∀ y ∈ W.path.take skip, y.instruction = .select) ∧
      List.Forall₂ (g.EmbeddedStep t) Y.path (W.path.drop skip) ∧
      (∀ j : Fin (Y.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧ (p.slot j').val = (g.slot j).val) ∧
      (∀ᶠ a in atTop, t (W.indexAt I hW a) = Y.indexAt Z hY (clock a)) ∧
      p.AlongFree (fun x => g.project (W.inputAt I hW x) = Y.inputAt Z hY (p.project x)) ∧
      W.instructions ++ cs'.flatMap Change.instructions = I.instructions ∧
      (∀ c ∈ cs', c.Structural) ∧ (∀ c ∈ cs', c.Replayable) ∧ cs'.length = cs.length ∧
      (cs.filterMap Change.shape).length = (cs'.filterMap Change.shape).length ∧
      (∀ a < W.n - Y.n, ∀ sh ∈ cs'.filterMap Change.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      ∃ (E₀ E₁ D₁ : Endpoint source) (q₁ : Retention E₀ W) (q₂ : Retention E₁ D₁), E₀ = Y ∧ q₁.Passive ∧
        q₁.Trace q₂ (cs.flatMap Change.instructions) (cs'.flatMap Change.instructions) := by
  have lenEq : (I.path.drop skip).length = Z.path.length := steps.length_eq.symm
  have steps' : List.Forall₂ (p.EmbeddedStep clock) Z.path ((I.path.drop skip).take Z.path.length) := by
    rw [List.take_of_length_le (le_of_eq lenEq)]
    exact steps
  obtain ⟨W,hW,g,t,start,closedG,frontW,ins,lenW,selW,embW,slotsW,clockW⟩ :=
    stage_starts_front p clock within selected steps' hY lt
  have receipts : p.StageReceipts skip := by
    unfold StageReceipts
    exact steps.imp fun _ _ ⟨g',s',stage',ins',step',_⟩ => ⟨g',s',stage',ins',step'⟩
  have counts := receipts.count_of_selections selected
  have base := initial_matchesAlongFree_of_front (p := p) within receipts selected
  have lenI : I.path.length = Z.path.length + skip := by
    rw [List.length_drop] at lenEq
    omega
  have endpoint : ∃ q₂ : Retention (Z.atStep Z.path.length) (I.atStep (Z.path.length+skip)),
      p.sameInsertion q₂ := by
    rw [Z.atStep_length,← lenI,I.atStep_length]
    exact ⟨p,HEq.rfl,HEq.rfl,passive,rfl⟩
  obtain ⟨q₂,ins₂⟩ := endpoint
  obtain ⟨q₁,_,_,_,_,ins₁,_⟩ := receipts.adjacent_instructions lt
  have tr := receipts.stage_trace counts base le_rfl q₂ ins₂ (Z.path.length - Y.path.length)
    Y.path.length (by omega) q₁ ins₁
  have lenY : Y.instructions.length = Y.path.length := by simp [Endpoint.instructions]
  have lenZ : Z.instructions.length = Z.path.length := by simp [Endpoint.instructions]
  have old : (Z.instructions.drop Y.path.length).take (Z.path.length - Y.path.length) =
      cs.flatMap Change.instructions := by
    have total := congrArg List.length expands
    rw [List.length_append,lenZ] at total
    rw [← expands,← lenY,List.drop_left]
    apply List.take_of_length_le
    omega
  rw [old] at tr
  have atW : I.atStep (Y.path.length+skip) = W := by
    rw [← lenW]
    exact hW.atStep_length
  have along := receipts.maps_along_endpoints lenI passive counts base (a := Y.path.length) lt.le
    hY.atStep_length.symm atW.symm hY hW g ins
  obtain ⟨cs',flat,struct,reps,shapes,length,keeps,_⟩ := Change.replay_traced_list cs replayable tr
    (e := W.n - Y.n) (M := W.m) (K := W.k) (by rw [atW,hY.atStep_length]) (by rw [atW]) (by rw [atW])
  have lenIns : I.instructions.length = Z.path.length + skip := by
    simp [Endpoint.instructions,lenI]
  have full : (I.instructions.drop (Y.path.length+skip)).take (Z.path.length - Y.path.length) =
      I.instructions.drop (Y.path.length+skip) :=
    List.take_of_length_le (by rw [List.length_drop]; omega)
  have expandsW : W.instructions ++ cs'.flatMap Change.instructions = I.instructions := by
    rw [flat,full,← hW.instructions_eq,lenW,List.take_append_drop]
  have tr' := tr
  rw [← flat] at tr'
  obtain ⟨q₁',pass',tr''⟩ := trace_retarget atW q₁ q₂ ins₁.2.2.1 tr'
  exact ⟨W,hW,g,t,start,cs',closedG,frontW,ins,lenW,selW,embW,slotsW,clockW,along,expandsW,struct,reps,length,shapes,keeps,
    _,_,_,q₁',q₂,hY.atStep_length,pass',tr''⟩

#print axioms stage_starts_front
#print axioms Segment.RetestsStages.stage
#print axioms stage_block_front

end Hilbert16.CleanRoom.Retention

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The part of a retested start between its stages at two earlier charts
is an active block of the first one, with one structural change for each
change between the two charts. -/
theorem Segment.RetestsStages.block {Z I V : Endpoint source} {B : Segment Z I V}
    (stages : B.RetestsStages) {Y U : Endpoint source} (hY : Y.Earlier U) (hU : U.Earlier Z)
    (lt : Y.path.length < U.path.length) (ltU : U.path.length < Z.path.length)
    (cs : List (Change Y.m Y.k)) (replayable : ∀ c ∈ cs, c.Replayable)
    (expands : Y.instructions ++ cs.flatMap Change.instructions = U.instructions) :
    ∃ (W W' : Endpoint source) (hW' : W'.Earlier I) (Q : Segment Y W W'),
      Q.RetestsStages ∧ Q.retention.ClosedFront Q.clock ∧ B.retention.sameInsertion Q.retention ∧
      (∀ j : Fin (Y.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧
        (B.retention.slot j').val = (Q.retention.slot j).val) ∧
      (∀ c ∈ Q.changes, c.Structural) ∧ (∀ c ∈ Q.changes, c.Replayable) ∧ Q.changes.length = cs.length ∧
      (cs.filterMap Change.shape).length = (Q.changes.filterMap Change.shape).length ∧
      (∀ a < W.n - Y.n, ∀ sh ∈ Q.changes.filterMap Change.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      (∀ᶠ a in atTop, Q.clock (W.indexAt I (Q.earlier.trans hW') a) =
        Y.indexAt Z (hY.trans hU) (B.clock a)) ∧
      W.PassesAdded W' Q.earlier (W.n - Y.n) Q.retention.freshFree ∧ W.n - Y.n ≤ W'.n ∧
      (Instruction.SelectsBeforeCorrections (U.instructions.drop Y.path.length) →
        Instruction.SelectsBeforeCorrections (W'.instructions.drop W.path.length)) ∧
      (W'.instructions.drop W.path.length).flatMap (Instruction.literalExponents W.m) =
        ((U.instructions.drop Y.path.length).flatMap (Instruction.literalExponents Y.m)).map
          (Hilbert16.FlagSequences.extendScaleCoefficient Q.retention.node) ∧
      ∃ (g : Retention U W') (s : ℕ → ℕ), g.Starts s ∧ g.ClosedFront s ∧ B.retention.sameInsertion g ∧
          (∀ j : Fin (U.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧ (B.retention.slot j').val = (g.slot j).val) ∧
        (∀ᶠ a in atTop, s (W'.indexAt I hW' a) = U.indexAt Z hU (B.clock a)) ∧
        g.AlongFree (fun x => Q.retention.project (W.inputAt W' Q.earlier x) = Y.inputAt U hY (g.project x)) ∧
        ((W = Y ∧ Q.changes.flatMap Change.instructions = cs.flatMap Change.instructions) ∨
          ∃ (E₀ E₁ D₁ : Endpoint source) (q₁ : Retention E₀ W) (q₂ : Retention E₁ D₁), E₀ = Y ∧ q₁.Passive ∧
            q₁.Trace q₂ (cs.flatMap Change.instructions) (Q.changes.flatMap Change.instructions)) ∧
      W'.path.length + (Z.path.length - U.path.length) = I.path.length := by
  have identityCase : Z = I → HEq B.retention (Retention.identity Z) → B.clock = id →
      ∃ (W W' : Endpoint source) (hW' : W'.Earlier I) (Q : Segment Y W W'),
        Q.RetestsStages ∧ Q.retention.ClosedFront Q.clock ∧ B.retention.sameInsertion Q.retention ∧
        (∀ j : Fin (Y.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧
          (B.retention.slot j').val = (Q.retention.slot j).val) ∧
        (∀ c ∈ Q.changes, c.Structural) ∧ (∀ c ∈ Q.changes, c.Replayable) ∧ Q.changes.length = cs.length ∧
        (cs.filterMap Change.shape).length = (Q.changes.filterMap Change.shape).length ∧
        (∀ a < W.n - Y.n, ∀ sh ∈ Q.changes.filterMap Change.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
        (∀ᶠ a in atTop, Q.clock (W.indexAt I (Q.earlier.trans hW') a) =
          Y.indexAt Z (hY.trans hU) (B.clock a)) ∧
        W.PassesAdded W' Q.earlier (W.n - Y.n) Q.retention.freshFree ∧ W.n - Y.n ≤ W'.n ∧
        (Instruction.SelectsBeforeCorrections (U.instructions.drop Y.path.length) →
          Instruction.SelectsBeforeCorrections (W'.instructions.drop W.path.length)) ∧
        (W'.instructions.drop W.path.length).flatMap (Instruction.literalExponents W.m) =
          ((U.instructions.drop Y.path.length).flatMap (Instruction.literalExponents Y.m)).map
            (Hilbert16.FlagSequences.extendScaleCoefficient Q.retention.node) ∧
        ∃ (g : Retention U W') (s : ℕ → ℕ), g.Starts s ∧ g.ClosedFront s ∧ B.retention.sameInsertion g ∧
          (∀ j : Fin (U.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧ (B.retention.slot j').val = (g.slot j).val) ∧
          (∀ᶠ a in atTop, s (W'.indexAt I hW' a) = U.indexAt Z hU (B.clock a)) ∧
          g.AlongFree (fun x => Q.retention.project (W.inputAt W' Q.earlier x) = Y.inputAt U hY (g.project x)) ∧
          ((W = Y ∧ Q.changes.flatMap Change.instructions = cs.flatMap Change.instructions) ∨
            ∃ (E₀ E₁ D₁ : Endpoint source) (q₁ : Retention E₀ W) (q₂ : Retention E₁ D₁), E₀ = Y ∧ q₁.Passive ∧
              q₁.Trace q₂ (cs.flatMap Change.instructions) (Q.changes.flatMap Change.instructions)) ∧
      W'.path.length + (Z.path.length - U.path.length) = I.path.length := by
    rintro rfl hid hc
    have hB : B.retention = Retention.identity Z := eq_of_heq hid
    obtain ⟨hm,hk⟩ := hY.counts
    obtain ⟨hmZ,hkZ⟩ := (hY.trans hU).counts
    obtain ⟨hmU,hkU⟩ := hU.counts
    let Q : Segment Y Y U :=
      { retention := Retention.identity Y, clock := id, initial := Or.inl ⟨rfl,HEq.rfl,rfl⟩,
        earlier := hY, sameFlag := hm, sameFree := hk, changes := cs, expands := expands }
    refine ⟨Y,U,hU,Q,.inl ⟨rfl,HEq.rfl,rfl⟩,.unchanged Y,?_,?_,fun c hc => (replayable c hc).structural,replayable,
      rfl,rfl,fun a ha => absurd ha (by omega),?_,?_,by omega,id,?_,Retention.identity U,id,Or.inl ⟨rfl,HEq.rfl,rfl⟩,
      .unchanged U,?_,?_,?_,?_,
      Or.inl ⟨rfl,rfl⟩,by omega⟩
    · rw [hB]
      exact Retention.identity_sameInsertion hmZ hkZ
    · intro j
      have bound : j.val < Z.d+1 := lt_of_lt_of_le j.isLt (Nat.succ_le_succ (hY.trans hU).d_le)
      refine ⟨⟨j.val,bound⟩,rfl,?_⟩
      rw [hB]
      rfl
    · rw [hc]
      exact Eventually.of_forall fun _ => rfl
    · rw [Nat.sub_self]
      exact Endpoint.PassesAdded.of_none hY fun j hj => hj j rfl
    · change _ = List.map (Hilbert16.FlagSequences.extendScaleCoefficient
        (OrderIso.refl (Fin Y.m)).toOrderEmbedding) _
      rw [show Hilbert16.FlagSequences.extendScaleCoefficient (OrderIso.refl (Fin Y.m)).toOrderEmbedding = id from
        funext extendScaleCoefficient_refl,List.map_id]
    · rw [hB]
      exact Retention.identity_sameInsertion hmU hkU
    · intro j
      have bound : j.val < Z.d+1 := lt_of_lt_of_le j.isLt (Nat.succ_le_succ hU.d_le)
      refine ⟨⟨j.val,bound⟩,rfl,?_⟩
      rw [hB]
      rfl
    · rw [hc]
      exact Eventually.of_forall fun _ => rfl
    · intro _
      refine Eventually.of_forall fun _ _ => Eventually.of_forall fun x => ?_
      change (Retention.identity Y).project (Y.inputAt U hY x) = Y.inputAt U hY ((Retention.identity U).project x)
      rw [Retention.identity_project,Retention.identity_project]
  rcases stages with ⟨eq,hid,hc⟩ | ⟨skip,front,whole,corrections,within⟩
  · exact identityCase eq hid hc
  have steps : List.Forall₂ (B.retention.EmbeddedStep B.clock) Z.path
      ((I.path.drop skip).take Z.path.length) := by
    rw [List.take_of_length_le (le_of_eq whole.length_eq.symm)]
    exact whole
  obtain ⟨W',hW',g',t',start',closed',frontW',ins',lenW',selW',embW',slotsW',clkW'⟩ :=
    Retention.stage_starts_front B.retention B.clock within front steps hU ltU
  obtain ⟨W,hW,g,t,start,cs',closedQ,frontW,ins,lenW,selW,embW,slotsW,clkW,alongW,expandsW,struct,reps,length,shapes,
      keeps,
      traceW⟩ :=
    Retention.stage_block_front g' t' ins'.2.2.1 frontW' selW' embW' hY lt cs replayable expands
  obtain ⟨hm,hk⟩ := hW.counts
  let Q : Segment Y W W' :=
    { retention := g, clock := t, initial := start, earlier := hW, sameFlag := hm, sameFree := hk,
      changes := cs', expands := expandsW }
  have insQ : B.retention.sameInsertion g :=
    ⟨ins.1.trans ins'.1,ins.2.1.trans ins'.2.1,ins.2.2.1,ins.2.2.2.trans ins'.2.2.2⟩
  have stagesQ : Q.RetestsStages := by
    refine .inr ⟨skip,selW,?_,corrections.prefix (Q := Q) (hW.trans hW') (hY.trans hU) insQ,frontW⟩
    change List.Forall₂ (g.EmbeddedStep t) Y.path (W.path.drop skip)
    exact embW
  have slotsQ : ∀ j : Fin (Y.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧
      (B.retention.slot j').val = (g.slot j).val := by
    intro j
    obtain ⟨j₁,hj₁,e₁⟩ := slotsW j
    obtain ⟨j₂,hj₂,e₂⟩ := slotsW' j₁
    exact ⟨j₂,hj₂.trans hj₁,e₂.trans e₁⟩
  have clockQ : ∀ᶠ a in atTop, t (W.indexAt I (hW.trans hW') a) =
      Y.indexAt Z (hY.trans hU) (B.clock a) := by
    filter_upwards [(Endpoint.indexAt_strictMono hW').tendsto_atTop.eventually clkW,clkW'] with a h₁ h₂
    rw [Endpoint.indexAt_trans hW hW',Endpoint.indexAt_trans hY hU]
    simp only [Function.comp_apply]
    rw [h₁,h₂]
  have sizeW : W.n - Y.n = W'.n - U.n := ins.2.2.2
  have passQ : W.PassesAdded W' hW (W.n - Y.n) g.freshFree := by
    have base := g'.passesAdded_of_embedded corrections hW' hU (embW'.imp fun _ _ st => st.toPlain) ins' (p := W.path.length)
      (by omega) (by omega)
    have fresh : g.freshFree = g'.freshFree := fresh_eq_of_heq hY.counts.2 hW.counts.2 ins.2.1
    rw [fresh,sizeW]
    exact base.congr hW.atStep_length rfl hW
  have pairedQ : Instruction.SelectsBeforeCorrections (U.instructions.drop Y.path.length) →
      Instruction.SelectsBeforeCorrections (W'.instructions.drop W.path.length) := by
    intro h
    rw [lenW]
    exact Instruction.SelectsBeforeCorrections.of_embedded g' (embW'.imp fun _ _ st => st.toPlain) h
  have literalQ : (W'.instructions.drop W.path.length).flatMap (Instruction.literalExponents W.m) =
      ((U.instructions.drop Y.path.length).flatMap (Instruction.literalExponents Y.m)).map
        (Hilbert16.FlagSequences.extendScaleCoefficient g.node) := by
    rw [lenW]
    exact literal_flatMap_congr hY.counts.1 hW.counts.1 (ins'.1.trans insQ.1.symm) _ _
      (Retention.embedded_literal_suffix g' (embW'.imp fun _ _ st => st.toPlain) Y.path.length)
  exact ⟨W,W',hW',Q,stagesQ,closedQ,insQ,slotsQ,struct,reps,length,shapes,keeps,clockQ,passQ,by omega,pairedQ,
    literalQ,g',t',start',closed',ins',slotsW',clkW',alongW,Or.inr traceW,
    by have := whole.length_eq; simp only [List.length_drop] at this; omega⟩

#print axioms Segment.RetestsStages.block

end Hilbert16.CleanRoom
