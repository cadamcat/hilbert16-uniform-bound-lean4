import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationRead
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SelectionPosition
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # Every stage of a retest starts the retest of that stage

A retest selects its anchors and then repeats the operations of the old
chart, each paired step carrying the comparison of its two stages. The
comparison of the first charts is primitive. Suppose the replay is complete
through one stage: the next defining field is compared on the two preceding
charts at the same independent inputs. Hence every stage comparison matches
along every admitted free regime, the actual input maps of the two histories
commute with the projections step by step, and the clocks of the stages are
read from their reference indices. The comparison of the two charts at any
earlier stage of the old chart is therefore itself a start, which retests
that stage step by step after the same selections.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:233–239,254–262,302–318`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source}

/-- Selections store no scalar name. -/
theorem scalarStores_of_selections {N : ℕ} (ps : List (Position source N))
    (selected : ∀ y ∈ ps, y.instruction = .select) : Position.scalarStores ps = 0 := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    have here := selected q List.mem_cons_self
    have rest := ih (fun y hy => selected y (List.mem_cons_of_mem _ hy))
    simp only [Position.scalarStores, List.map_cons, List.sum_cons] at rest ⊢
    rw [here,rest]
    rfl

/-- The scalar names of a stage are the stores before it. -/
theorem scalarStores_take (E : Endpoint source) (i : ℕ) :
    Position.scalarStores (E.path.take i) = (E.atStep i).d := by
  by_cases lt : i < E.path.length
  · have eq : E.path[i]? = some E.path[i] := List.getElem?_eq_getElem lt
    rw [Endpoint.atStep, eq]
    exact Endpoint.scalarStores_before eq
  · rw [Endpoint.atStep, List.getElem?_eq_none (Nat.le_of_not_gt lt),
      List.take_of_length_le (Nat.le_of_not_gt lt)]
    exact E.scalarStores

/-- Paired stages have the same scalar names when the run in front only
selects. -/
theorem StageReceipts.count_of_selections {p : Retention E D} {skip : ℕ}
    (h : p.StageReceipts skip) (selected : ∀ y ∈ D.path.take skip, y.instruction = .select) (i : ℕ) :
    (E.atStep i).d = (D.atStep (i+skip)).d := by
  have pairs := List.forall₂_take i h
  have stores : Position.scalarStores (E.path.take i) =
      Position.scalarStores ((D.path.drop skip).take i) := by
    apply Position.scalarStores_steps
    apply pairs.imp
    rintro old new ⟨g, _, _, _, step⟩
    exact Retention.step.scalarStores g step
  rw [← scalarStores_take, ← scalarStores_take, Nat.add_comm i skip, List.take_add,
    Position.scalarStores_append, scalarStores_of_selections _ selected, Nat.zero_add]
  exact stores

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first paired stages match along every admitted free regime when the
first charts are compared primitively and the new history first selects. -/
theorem initial_matchesAlongFree_of_selections {p : Retention E D} {g : Retention E.first D.first}
    {s : ℕ → ℕ} (prim : g.Primitive s) (insertion : p.sameInsertion g) {skip : ℕ}
    (receipts : p.StageReceipts skip) (selected : ∀ y ∈ D.path.take skip, y.instruction = .select) :
    ∀ q : Retention (E.atStep 0) (D.atStep (0+skip)), p.sameInsertion q → q.MatchesAlongFree := by
  have chain : ∀ j ≤ skip, ∃ r : Retention E.first (D.atStep j),
      p.sameInsertion r ∧ r.MatchesAlongFree := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [← D.first_eq_atStep]
      exact ⟨g,insertion,prim.matchesAlongFree⟩
    | succ j ih =>
      intro hj
      obtain ⟨r,ins,cmp⟩ := ih (by omega)
      by_cases lt : j < D.path.length
      · have mem : D.path[j] ∈ D.path.take skip :=
          List.mem_iff_getElem.mpr ⟨j,by simp; omega,by simp⟩
        have read : D.instructions[j]? = some .select := by
          rw [Endpoint.instructions,List.getElem?_map,List.getElem?_eq_getElem lt]
          simp [selected _ mem]
        obtain ⟨t,strict,eq⟩ := D.each_selection j .select read rfl
        have point : (D.atStep j).selectAnchors t strict = D.atStep (j+1) := eq
        rw [← point]
        exact ⟨r.selectRight strict,ins,cmp⟩
      · have same : D.atStep (j+1) = D.atStep j := by
          simp only [Endpoint.atStep,List.getElem?_eq_none (show D.path.length ≤ j+1 by omega),
            List.getElem?_eq_none (show D.path.length ≤ j by omega)]
        rw [same]
        exact ⟨r,ins,cmp⟩
  have count := receipts.count_of_selections selected 0
  rw [← E.first_eq_atStep,Nat.zero_add] at count ⊢
  intro q keep
  obtain ⟨r,ins,cmp⟩ := chain skip le_rfl
  have same : r.sameInsertion q :=
    ⟨keep.1.trans ins.1.symm,keep.2.1.trans ins.2.1.symm,keep.2.2.1,
      keep.2.2.2.trans ins.2.2.2.symm⟩
  rw [← eq_of_sameInsertion ins.2.2.1 same count]
  exact cmp

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first paired stages match along every admitted free regime when the
first charts are compared at a chart of a front of selections. -/
theorem initial_matchesAlongFree_of_front {p : Retention E D} {skip : ℕ} (front : p.FrontWithin skip)
    (receipts : p.StageReceipts skip) (selected : ∀ y ∈ D.path.take skip, y.instruction = .select) :
    ∀ q : Retention (E.atStep 0) (D.atStep (0+skip)), p.sameInsertion q → q.MatchesAlongFree := by
  obtain ⟨Q,g,hQ,le,cmp₀,insertion⟩ := front
  have chain : ∀ j, Q.path.length ≤ j → j ≤ skip → ∃ r : Retention E.first (D.atStep j),
      p.sameInsertion r ∧ r.MatchesAlongFree := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      rw [hQ.1.atStep_length]
      exact ⟨g,insertion,cmp₀.1⟩
    | succ j _ ih =>
      intro hj
      obtain ⟨r,ins,cmp⟩ := ih (by omega)
      by_cases lt : j < D.path.length
      · have mem : D.path[j] ∈ D.path.take skip :=
          List.mem_iff_getElem.mpr ⟨j,by simp; omega,by simp⟩
        have read : D.instructions[j]? = some .select := by
          rw [Endpoint.instructions,List.getElem?_map,List.getElem?_eq_getElem lt]
          simp [selected _ mem]
        obtain ⟨t,strict,eq⟩ := D.each_selection j .select read rfl
        have point : (D.atStep j).selectAnchors t strict = D.atStep (j+1) := eq
        rw [← point]
        exact ⟨r.selectRight strict,ins,cmp⟩
      · have same : D.atStep (j+1) = D.atStep j := by
          simp only [Endpoint.atStep,List.getElem?_eq_none (show D.path.length ≤ j+1 by omega),
            List.getElem?_eq_none (show D.path.length ≤ j by omega)]
        rw [same]
        exact ⟨r,ins,cmp⟩
  have count := receipts.count_of_selections selected 0
  rw [← E.first_eq_atStep,Nat.zero_add] at count ⊢
  intro q keep
  obtain ⟨r,ins,cmp⟩ := chain skip le le_rfl
  have same : r.sameInsertion q :=
    ⟨keep.1.trans ins.1.symm,keep.2.1.trans ins.2.1.symm,keep.2.2.1,
      keep.2.2.2.trans ins.2.2.2.symm⟩
  rw [← eq_of_sameInsertion ins.2.2.1 same count]
  exact cmp

/-- A run of quiet positions in front of a pairing. -/
theorem pairedPaths_of_front {α β : Type*} {R : α → β → Prop} {Q : β → Prop}
    {xs : List α} {ys zs : List β} (front : ∀ y ∈ ys, Q y) (pairs : List.Forall₂ R xs zs) :
    PairedPaths R Q xs (ys ++ zs) := by
  induction ys with
  | nil =>
    simp only [List.nil_append]
    induction pairs with
    | nil => exact .nil
    | cons h _ ih => exact .pair h ih
  | cons y ys ih =>
    exact .quiet (front y List.mem_cons_self) (ih fun z hz => front z (List.mem_cons_of_mem _ hz))

/-- A stored position of a chart adds a name below the names of the chart. -/
theorem absorb_before_lt {E : Endpoint source} {q : Position source (E.n+E.k)} {i : ℕ}
    (read : E.path[i]? = some q) {d' n' m' k' : ℕ} {f : PacketFormula d' n' m' k'}
    (stored : q.instruction = .absorb f) : q.before.d + 1 ≤ E.d := by
  have lt : i < E.path.length := (List.getElem?_eq_some_iff.mp read).choose
  have here : E.path[i] = q := by
    rw [List.getElem?_eq_getElem lt] at read
    exact Option.some.inj read
  have before := Endpoint.scalarStores_before read
  have total := E.scalarStores
  have split : E.path = E.path.take i ++ q :: E.path.drop (i+1) := by
    conv_lhs => rw [← List.take_append_drop i E.path]
    rw [List.drop_eq_getElem_cons lt,here]
  have sum : Position.scalarStores E.path =
      Position.scalarStores (E.path.take i) + q.instruction.scalarStores +
        Position.scalarStores (E.path.drop (i+1)) := by
    conv_lhs => rw [split]
    simp only [Position.scalarStores,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  rw [stored] at sum
  simp only [Instruction.scalarStores] at sum
  omega

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison of a retest at an earlier stage of the old chart starts
the retest of that stage: after the same selections, every operation of the
stage is paired with its replay, with the stage comparisons, the clocks of
the stage and the actual input maps near the anchors of the stage. -/
theorem stage_starts {Z I : Endpoint source} (p : Retention Z I) (clock : ℕ → ℕ) {skip : ℕ}
    (within : p.FrontWithin skip)
    (selected : ∀ y ∈ I.path.take skip, y.instruction = .select)
    (steps : List.Forall₂ (p.EmbeddedStepPlain clock) Z.path ((I.path.drop skip).take Z.path.length))
    {Y : Endpoint source} (h : Y.Earlier Z) (lt : Y.path.length < Z.path.length) :
    ∃ (W : Endpoint source) (hW : W.Earlier I) (g : Retention Y W) (t : ℕ → ℕ),
      g.Starts t ∧ g.Closed t ∧ g.FrontWithin skip ∧ p.sameInsertion g ∧ W.path.length = Y.path.length + skip ∧
      (∀ y ∈ W.path.take skip, y.instruction = .select) ∧
      List.Forall₂ (g.EmbeddedStepPlain t) Y.path (W.path.drop skip) ∧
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
         | _ => True) ∧ g'.Closed s')
      old.before.path (new.before.path.drop skip) :=
    pairs.imp fun _ _ hp => by
      obtain ⟨g',s',st,ins,stp,sl,sto,_,_,cl⟩ := hp
      exact ⟨g',s',st,ins,stp,sl,sto,cl⟩
  have embedded : List.Forall₂ (g.EmbeddedStepPlain t) old.before.path (new.before.path.drop skip) := by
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
theorem _root_.Hilbert16.CleanRoom.Segment.RetestsStagesPlain.stage {Z I V : Endpoint source}
    {B : Segment Z I V} (stages : B.RetestsStagesPlain) {Y : Endpoint source} (h : Y.Earlier Z)
    (lt : Y.path.length < Z.path.length) :
    ∃ (W : Endpoint source) (hW : W.Earlier I) (g : Retention Y W) (t : ℕ → ℕ) (start : g.Starts t),
      (g.stageSegment t start).RetestsStagesPlain ∧ g.Closed t ∧ B.retention.sameInsertion g ∧
      (∀ j : Fin (Y.d+1), ∃ j' : Fin (Z.d+1), j'.val = j.val ∧ (B.retention.slot j').val = (g.slot j).val) ∧
      ∀ᶠ a in atTop, t (W.indexAt I hW a) = Y.indexAt Z h (B.clock a) := by
  have identityCase : Z = I → HEq B.retention (Retention.identity Z) → B.clock = id →
      ∃ (W : Endpoint source) (hW : W.Earlier I) (g : Retention Y W) (t : ℕ → ℕ) (start : g.Starts t),
        (g.stageSegment t start).RetestsStagesPlain ∧ g.Closed t ∧ B.retention.sameInsertion g ∧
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
  have steps : List.Forall₂ (B.retention.EmbeddedStepPlain B.clock) Z.path
      ((I.path.drop skip).take Z.path.length) := by
    rw [List.take_of_length_le (le_of_eq whole.length_eq.symm)]
    exact whole
  obtain ⟨W,hW,g,t,start,closedG,frontW,ins,_,selectedW,embedded,slots,clk⟩ :=
    stage_starts B.retention B.clock within front steps h lt
  refine ⟨W,hW,g,t,start,.inr ⟨skip,selectedW,?_,corrections.prefix (Q := g.stageSegment t start) hW h ins,
    frontW⟩,closedG,ins,slots,clk⟩
  change List.Forall₂ (g.EmbeddedStepPlain t) Y.path (W.path.drop skip)
  exact embedded

#print axioms scalarStores_of_selections
#print axioms StageReceipts.count_of_selections
#print axioms initial_matchesAlongFree_of_selections
#print axioms initial_matchesAlongFree_of_front
#print axioms absorb_before_lt
#print axioms stage_starts
#print axioms Segment.RetestsStagesPlain.stage

end Hilbert16.CleanRoom.Retention
