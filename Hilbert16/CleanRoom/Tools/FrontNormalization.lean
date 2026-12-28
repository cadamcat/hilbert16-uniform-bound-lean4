import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SelectionPosition
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.ClosedLiftParent
import Hilbert16.CleanRoom.Tools.ClosedMatchedSections
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ClosedPhysicalReference
import Hilbert16.CleanRoom.Tools.ClosedReaders
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.CompletedComparedSection
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.MatchedPrefixReplay
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SectionResponse
import Hilbert16.CleanRoom.Tools.SelectedDropStages
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryDrop
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedPlainSegment
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StoredCenterStart
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # A closed start whose tail holds selections only

A chart compared with itself is a closed comparison at its stage: every operation
is paired with itself through the unchanged comparison of the chart before it.
A selection of the new chart alone stands after the last pair. Selections of the
old chart after a closed comparison are paired with selections of the new chart,
so that the new chart is the old new chart followed by selections only.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–58,233–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open private Hilbert16.CleanRoom.Endpoint.selectAnchors_path from Hilbert16.CleanRoom.Calculus.RetestPairedSelection

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

/-- The last of a run of selections after an earlier chart is an actual selection
of the chart before it. -/
theorem Earlier.last_selection {J Zc : Endpoint source} (h : J.Earlier Zc) (tl : List Instruction)
    (list : Zc.instructions = J.instructions ++ tl ++ [.select]) :
    ∃ (U : Endpoint source) (_ : J.Earlier U) (u : ℕ → ℕ) (hu : StrictMono u),
      U.instructions = J.instructions ++ tl ∧ (U.history.subsequence u hu).endpoint = Zc := by
  let j := J.path.length + tl.length
  have len : Zc.path.length = j+1 := by
    have read := congrArg List.length list
    simpa [Endpoint.instructions,j,List.length_append,Nat.add_assoc] using read
  let U := Zc.atStep j
  have p : J.Earlier U := h.atStep_after (by simp [j,Endpoint.instructions]) (by omega)
  have readU : U.instructions = J.instructions ++ tl := by
    rw [Zc.atStep_instructions (by omega),list]
    change (J.instructions ++ tl ++ [Instruction.select]).take j = J.instructions ++ tl
    rw [show j = (J.instructions ++ tl).length by simp [j,Endpoint.instructions],List.take_left]
  have here : Zc.instructions[j]? = some .select := by
    rw [list,List.getElem?_append_right (by simp [j,Endpoint.instructions])]
    simp [j,Endpoint.instructions]
  have final : Zc.atStep (j+1) = Zc := by rw [← len,Zc.atStep_length]
  obtain ⟨s,hs,eq⟩ := Zc.each_selection j Instruction.select here rfl
  rw [final] at eq
  exact ⟨U,p,s,hs,readU,eq⟩

end Endpoint

namespace Retention

/-- The unchanged comparison keeps the front clause. -/
theorem identity_frontRoom (X : Endpoint source) : (Retention.identity X).FrontRoom := by
  intro all
  refine ⟨all, ⟨identity_matchesAlongFree X, fun _ t => t, fun x _ _ => ?_⟩, fun x hx => ?_⟩
  · rw [Retention.identity_project]
  · rw [Retention.identity_project]
    exact hx

set_option backward.isDefEq.respectTransparency false in
/-- The unchanged comparison is a start at its own stage. -/
theorem identity_frontStage (X : Endpoint source) : (Retention.identity X).FrontStage id := by
  have empty : X.first.path = [] := X.history.chain.first_empty
  have firstFront : X.first.FrontOf X := ⟨X.first_earlier, fun i hi => by
    simp [Endpoint.instructions, empty] at hi⟩
  refine ⟨identity_sameStage X, identity_passive X, identity_matchesAlongFree X, identity_frontRoom X,
    ⟨X.first, Retention.identity X.first, firstFront,
      ⟨identity_matchesAlongFree _, fun _ t => t, fun x _ _ => by rw [Retention.identity_project]⟩,
      identity_sameInsertion_earlier X.first_earlier, fun x hx => by rw [Retention.identity_project]; exact hx⟩,
    ⟨X.first, firstFront, by omega, fun i hi => (hi ⟨i, rfl⟩).elim⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every operation of a history is paired with itself through the unchanged
comparison of the chart before it. -/
theorem identity_stepVia (X : Endpoint source) {c : Position source (X.n+X.k)} (hc : c ∈ X.path) :
    (Retention.identity X).StepVia id c c (Retention.identity c.before) id := by
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem hc
  have read : X.instructions[j]? = some c.instruction := by
    simp [Endpoint.instructions, ← eq]
    exact ⟨_, List.getElem?_eq_getElem hj, rfl⟩
  have act := X.each_actual j _ read
  have before : X.atStep j = c.before := by
    simp [Endpoint.atStep, List.getElem?_eq_getElem hj, eq]
  rw [before] at act
  have prior : c.before.Earlier X := Endpoint.before_earlier hc
  refine ⟨identity_sameStage c.before, identity_sameInsertion_earlier prior, identity_step act, ?_, ?_,
    Eventually.of_forall fun _ => rfl, ?_, ?_⟩
  · intro i
    have le := prior.d_le
    exact ⟨⟨i.val, by omega⟩, rfl, rfl⟩
  · cases hi : c.instruction with
    | @absorb d N M K f =>
      have arity := X.store_arity_at hc hi
      have le := X.store_arity_le hc hi
      exact ⟨⟨c.before.d + 1, by omega⟩, rfl, rfl⟩
    | _ => trivial
  · intro W
    refine Eventually.of_forall fun _ _ => Eventually.of_forall fun x => ?_
    rw [Retention.identity_project, Retention.identity_project]
  · refine .of_pointwise fun _ _ _ _ hi hj v _ hv => ?_
    rw [hi] at hj
    cases hj
    exact hv

/-- The unchanged comparison pairs every operation with itself, closed. -/
theorem identity_closedPairs (X : Endpoint source) {l strict : Bool} :
    ClosedPairs (Retention.identity X) id true l X.path X.path strict := by
  have diag : ∀ (ps : List (Position source (X.n+X.k))) (front : Bool), (∀ c ∈ ps, c ∈ X.path) →
      ClosedPairs (Retention.identity X) id front l ps ps strict := by
    intro ps
    induction ps with
    | nil => intro _ _; exact .nil
    | cons c ps ih =>
      intro front h
      have hc := h c List.mem_cons_self
      exact .pair (Retention.identity c.before) id (.unchanged _) (identity_frontRoom _)
        (Endpoint.before_earlier hc) (Endpoint.before_earlier hc) (identity_stepVia X hc) (fun _ => rfl)
        (ih false fun d hd => h d (List.mem_cons_of_mem _ hd))
  exact diag X.path true fun _ h => h

/-- A closed comparison is the unchanged chart or a start at its stage; in both
cases it is a start at its stage with a closed pairing of the two paths. -/
theorem Closed.frontStage_pairs {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.Closed s) : p.FrontStage s ∧ ClosedPairs p s true true X.path D.path := by
  rcases h.unchanged_or_stage with ⟨rfl, hp, rfl⟩ | ⟨here, pairs⟩
  · obtain rfl := eq_of_heq hp
    exact ⟨identity_frontStage X, identity_closedPairs X⟩
  · exact ⟨here, pairs⟩

variable {E D : Endpoint source}

/-- Selecting anchors of the new chart keeps every pair, for either last flag. -/
theorem ClosedPairs.selectRight_map_any {p : Retention E D} {sub t : ℕ → ℕ} (ht : StrictMono t)
    (later : D.Earlier (D.selectAnchors t ht)) :
    ∀ {front last strict : Bool} {xs : List (Position source (E.n+E.k))}
      {ys : List (Position source (D.n+D.k))},
    ClosedPairs p sub front last xs ys strict →
      ClosedPairs (p.selectRight ht) (sub ∘ t) front last xs (ys.map (readThrough id t)) strict
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .pair g s c r o n st nm rest =>
    .pair g s c r o (n.trans later) (st.selectRight ht) nm (selectRight_map_any ht later rest)
  | _, _, _, _, _, .quiet (cutRecord := qr) (cutPlaced := cp) e placed rest =>
    .quiet (cutRecord := qr) (cutPlaced := cp) e placed (selectRight_map_any ht later rest)
  | _, _, _, _, _, .frontAdjust c rest => .frontAdjust c (selectRight_map_any ht later rest)

/-- A quiet operation after the last pair. -/
theorem ClosedPairs.snoc_quiet {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    {y : Position source (D.n+D.k)} (record : QuietCut y) (extra : p.quietWithNames y.instruction)
    (notCut : y.instruction.Front → y.instruction ≠ .select → False) :
    ∀ {front : Bool} {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
      ClosedPairs p s front true xs ys strict → ClosedPairs p s front true xs (ys ++ [y]) strict
  | _, _, _, .nil => .quiet (cutRecord := record) (cutPlaced := fun hF hns _ => (notCut hF hns).elim) extra
      (fun _ => .inr (.inl ⟨rfl, rfl⟩)) .nil
  | _, _, _, .pair g t c r o n st nm rest => .pair g t c r o n st nm (snoc_quiet record extra notCut rest)
  | _, _, _, .quiet (cutRecord := qr) (cutPlaced := cp) e placed rest =>
    .quiet (cutRecord := qr) (cutPlaced := cp) e placed (snoc_quiet record extra notCut rest)
  | _, _, _, .frontAdjust c rest => .frontAdjust c (snoc_quiet record extra notCut rest)

/-- Selecting anchors of the new chart after a closed pairing which allows quiet
operations at its end. -/
theorem ClosedPairs.selectRight_last {p : Retention E D} {sub t : ℕ → ℕ} (ht : StrictMono t)
    {front strict : Bool} (pairs : ClosedPairs p sub front true E.path D.path strict) :
    ClosedPairs (p.selectRight ht) (sub ∘ t) front true E.path (D.selectAnchors t ht).path strict := by
  obtain ⟨later,_,_⟩ := Endpoint.at_last_step (D.selectAnchors_path t ht)
  rw [D.selectAnchors_path t ht, append_eq_reread]
  exact ClosedPairs.snoc_quiet (X := E) (D := D.selectAnchors t ht) (p := p.selectRight ht) (s := sub ∘ t)
    (y := ⟨D, .select, id, t⟩) (QuietCut.of_select rfl) ⟨trivial,trivial⟩ (fun _ hns => hns rfl)
    (pairs.selectRight_map_any ht later)

/-- A selection of the new chart keeps the stage comparison on the selected clock. -/
theorem SameStage.selectRight {p : Retention E D} {sub t : ℕ → ℕ} (ht : StrictMono t)
    (h : p.SameStage sub) : (p.selectRight ht).SameStage (sub ∘ t) := by
  obtain ⟨mono,hits,time,⟨r,hr,room⟩,arrays⟩ := h
  exact ⟨mono.comp ht,ht.tendsto_atTop.eventually hits,ht.tendsto_atTop.eventually time,
    ⟨r,hr,ht.tendsto_atTop.eventually room⟩,arrays⟩

set_option backward.isDefEq.respectTransparency false in
/-- A selection of the new chart keeps the start at its stage. -/
theorem FrontStage.selectRight {p : Retention E D} {sub t : ℕ → ℕ} (ht : StrictMono t)
    (h : p.FrontStage sub) : (p.selectRight ht).FrontStage (sub ∘ t) :=
  h.advance (Or.inl rfl) (D.history.subsequence_earlier t ht) ⟨HEq.rfl,HEq.rfl,h.2.1,rfl⟩
    (h.1.selectRight ht) h.2.1 h.2.2.1 (h.2.2.2.1.selectRight ht)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Selections of the old chart after a closed comparison, paired with selections
of the new chart on a prescribed clock of the old selections. The new chart is
the old new chart followed by as many selections, with its anchors and inputs. -/
theorem synchronized_selections {J K : Endpoint source} {p : Retention J K} {c : ℕ → ℕ}
    (here : p.FrontStage c) (pairs : ClosedPairs p c true true J.path K.path) (names : J.d = K.d)
    {Z : Endpoint source} {anchor : ℕ → ℕ} (hanchor : StrictMono anchor) (tl : List Instruction) :
    ∀ (Zc : Endpoint source) (pc : J.Earlier Zc) (cz : Zc.Earlier Z),
      (∀ a, c a = J.indexAt Z (pc.trans cz) (anchor a)) →
      Zc.instructions = J.instructions ++ tl → (∀ i ∈ tl, i = .select) →
      ∃ (I₂ : Endpoint source) (q : Retention Zc I₂) (g : K.Earlier I₂),
        q.FrontStage (Zc.indexAt Z cz ∘ anchor) ∧
        ClosedPairs q (Zc.indexAt Z cz ∘ anchor) true true Zc.path I₂.path ∧
        Zc.d = I₂.d ∧ q.sameInsertion p ∧ K.SelectedFields I₂ id ∧
        I₂.instructions = K.instructions ++ tl ∧ K.indexAt I₂ g = id := by
  induction tl using List.reverseRecOn with
  | nil =>
    intro Zc pc cz clock steps _
    have len : Zc.path.length = J.path.length := by
      simpa [Endpoint.instructions] using congrArg List.length steps
    have eq : Zc = J := by rw [← Zc.atStep_length, len, pc.atStep_length]
    subst eq
    have hc : Zc.indexAt Z cz ∘ anchor = c := by
      funext a
      rw [clock a, Endpoint.indexAt_trans pc cz, Endpoint.indexAt_refl]
      rfl
    rw [hc]
    refine ⟨K, p, Or.inl rfl, here, pairs, names, ⟨HEq.rfl, HEq.rfl, here.2.1, rfl⟩,
      ⟨K.anchors, K.history, rfl, rfl, rfl, rfl⟩, by simp, Endpoint.indexAt_refl _⟩
  | append_singleton tl i ih =>
    intro Zc pc cz clock steps only
    have hi : i = .select := only i (by simp)
    subst hi
    obtain ⟨U, pu, u, hu, readU, eq⟩ := pc.last_selection tl (by rw [steps, List.append_assoc])
    subst eq
    have qu : U.Earlier (U.history.subsequence u hu).endpoint := U.history.subsequence_earlier u hu
    obtain ⟨I₂, q, g, front, qpairs, qnames, ins, sel, instr, idx⟩ :=
      ih U pu (qu.trans cz) (fun a => clock a) readU (fun j hj => only j (by simp [hj]))
    have timeU : U.indexAt Z (qu.trans cz) = u ∘ (U.history.subsequence u hu).endpoint.indexAt Z cz := by
      have e : U.indexAt _ qu = u := U.history.subsequence_indexAt u hu qu
      rw [Endpoint.indexAt_trans qu cz, e]
    obtain ⟨front₁, pairs₁, names₁⟩ := select_closed front qpairs qnames hu strictMono_id
      ((Endpoint.indexAt_strictMono cz).comp hanchor) (fun a => by rw [timeU]; rfl)
    have later : I₂.Earlier (I₂.selectAnchors id strictMono_id) := I₂.history.subsequence_earlier id strictMono_id
    refine ⟨I₂.selectAnchors id strictMono_id, q.selectAnchors hu strictMono_id, g.trans later, front₁,
      pairs₁.allow_last, names₁, sameInsertion_trans ⟨HEq.rfl, HEq.rfl, front.2.1, rfl⟩ ins,
      sel.trans (Endpoint.selectedFields_select I₂ id strictMono_id), ?_, ?_⟩
    · rw [show (I₂.selectAnchors id strictMono_id).instructions = I₂.instructions ++ [.select] from
        I₂.history.subsequence_instructions id strictMono_id, instr, List.append_assoc]
    · have e : I₂.indexAt _ later = id := I₂.history.subsequence_indexAt id strictMono_id later
      rw [Endpoint.indexAt_trans g later, idx, e]
      rfl

end Retention

/-- Every instruction but a selection. -/
def Instruction.notSelect : Instruction → Bool
  | .select => false
  | _ => true

namespace Endpoint

/-- Omitting no selection. -/
theorem SelectDrop.refl (l : List Instruction) : SelectDrop l l := by
  induction l using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton l i ih => exact ih.keep i

/-- Omissions in two successive runs. -/
theorem SelectDrop.append {a b : List Instruction} (h : SelectDrop a b) :
    ∀ {a' b' : List Instruction}, SelectDrop a' b' → SelectDrop (a ++ a') (b ++ b')
  | _, _, .nil => by simpa using h
  | _, _, .keep h' i => by
    rw [← List.append_assoc, ← List.append_assoc]
    exact (SelectDrop.append h h').keep i
  | _, _, .discard h' => by
    rw [← List.append_assoc]
    exact (SelectDrop.append h h').discard

/-- Omitting every selection of a run. -/
theorem SelectDrop.filter_selections (rest : List Instruction) :
    SelectDrop (rest.filter Instruction.notSelect) rest := by
  induction rest using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton l i ih =>
    by_cases hi : i = .select
    · subst hi
      simpa [List.filter_append, Instruction.notSelect] using ih.discard
    · have keep : i.notSelect = true := by cases i <;> simp_all [Instruction.notSelect]
      simpa [List.filter_append, keep] using ih.keep i

end Endpoint

namespace Segment

/-- A run of front operations after a section, which ends a run of selections
after another section, holds selections only: no restriction lies in it. -/
theorem front_tail_selects {Ka Kb Ub : Endpoint source} (secb : SectionOf Ub Kb)
    {rest sels : List Instruction} (eq : Ka.instructions ++ rest = Kb.instructions ++ sels)
    (front : ∀ i ∈ rest, i.Front) (only : ∀ i ∈ sels, i = .select) : ∀ i ∈ rest, i = .select := by
  rcases List.append_eq_append_iff.mp eq with ⟨a', hK, hrest⟩ | ⟨c', _, hsels⟩
  · intro i hi
    rw [hrest] at hi
    rcases List.mem_append.mp hi with ha | hs
    · exfalso
      have ne : a' ≠ [] := List.ne_nil_of_mem ha
      have split := List.dropLast_append_getLast ne
      have hb := secb.2.2.2.2
      rw [hK, ← split, ← List.append_assoc] at hb
      obtain ⟨_, hx⟩ := List.append_inj' hb rfl
      have mem : Instruction.restrict Kb.n ∈ rest := by
        rw [hrest]
        refine List.mem_append_left _ ?_
        rw [← List.singleton_inj.mp hx]
        exact List.getLast_mem ne
      exact front _ mem
    · exact only i hs
  · intro i hi
    exact only i (by rw [hsels]; exact List.mem_append_right _ hi)

end Segment

namespace Retention

/-- A closed start whose new chart is a section followed by selections pairs the
parents before the center sections. -/
theorem Closed.sectionParents_of_selects {Z D U K : Endpoint source} {p : Retention Z D} {s : ℕ → ℕ}
    (cl : p.Closed s) (quiet : p.NoQuietStores) (sec : SectionOf U K) (sels : List Instruction)
    (steps : D.instructions = K.instructions ++ sels) (only : ∀ i ∈ sels, i = .select) :
    p.SectionParents s := by
  intro W J sect pick tail steps' only'
  obtain ⟨U',K',before',g,t,sec',gcl,ins,_,names,pos,clock,_,rest,restSteps,restFront⟩ :=
    cl.parent_before_section quiet sect pick tail steps' only'
  refine ⟨U',K',before',g,t,sec',gcl.frontStage_pairs.1.1,gcl,names,ins,pos,clock,rest,restSteps,?_⟩
  exact Segment.front_tail_selects sec (restSteps.symm.trans steps) restFront only

end Retention

namespace Segment

variable {W J Z I E : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- A calculation on a closed start whose tail after the section holds selections
and product cuts, seen on a closed start whose tail holds selections only: the
start is the section of the start followed by selections paired with the
selections of the old chart, and the cuts are the first changes. The end is
recalculated on a selection of the old end with the same fields, the same
input map and the same hits.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:35–58,233–262,383–401`. -/
theorem front_normalized_of_strict (S : Segment Z I E) (strict : StrictMono S.index) (closed : S.retention.Closed S.clock)
    (quiet : S.retention.NoQuietStores)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select) :
    ∃ (U K I₂ E₂ : Endpoint source) (before : K.Earlier I) (q : Retention W U) (t : ℕ → ℕ)
      (_ : SectionOf U K) (rest : List Instruction) (C : Segment Z I₂ E₂) (front : K.Earlier I₂)
      (σ w : ℕ → ℕ) (hm : I.m = I₂.m) (hk : I.k = I₂.k),
      q.Closed t ∧ S.retention.sameInsertion q ∧ W.d = U.d ∧
      I.instructions = K.instructions ++ rest ∧ (∀ i ∈ rest, i.Front) ∧
      I₂.instructions = K.instructions ++ Instruction.select :: tail ∧
      K.SelectedFields I₂ σ ∧ StrictMono σ ∧ K.indexAt I₂ front = σ ∧
      C.retention.Closed C.clock ∧ C.retention.NoQuietStores ∧ C.retention.SectionParents C.clock ∧
      q.sameInsertion C.retention ∧ Z.d = I₂.d ∧
      C.changes = (rest.filter Instruction.notSelect).map (Instruction.frontChange I₂.m I₂.k) ++
        S.changes.map (Change.cast hm hk) ∧
      StrictMono w ∧ E.SelectedFields E₂ w ∧ C.index = S.index ∘ w ∧
      HEq (I₂.inputAt E₂ C.earlier) (K.inputAt E (before.trans S.earlier)) ∧
      K.indexAt I₂ front ∘ I₂.indexAt E₂ C.earlier = K.indexAt E (before.trans S.earlier) ∘ w ∧
      E₂.instructions = I₂.instructions ++
        (rest.filter Instruction.notSelect ++ S.changes.flatMap Change.instructions) ∧
      ∀ l ≤ (S.changes.flatMap Change.instructions).length, ∃ u : ℕ → ℕ, StrictMono u ∧
        (E.atStep (I.instructions.length + l)).SelectedFields
          (E₂.atStep (I₂.instructions.length + (rest.filter Instruction.notSelect).length + l)) u := by
  obtain ⟨U,K,before,q,t,sec,qcl,ins,_,names,_,clockEv,_,rest,restSteps,restFront⟩ :=
    closed.parent_before_section quiet sect pick tail steps only
  obtain ⟨r,rcl,rins,rd,_⟩ := qcl.section_pair names qcl.hits sect sec
  obtain ⟨rhere,rpairs⟩ := rcl.frontStage_pairs
  have hKE : K.Earlier E := before.trans S.earlier
  -- the two section clocks agree at every late hit
  have secClock : U.indexAt K sec.2.2.2.1 = id :=
    (sec.2.2.2.1.actual_single sec.2.2.2.2).section_clock rfl _
  have sectClock : W.indexAt J sect.2.2.2.1 = id :=
    (sect.2.2.2.1.actual_single sect.2.2.2.2).section_clock rfl _
  obtain ⟨N,late⟩ := eventually_atTop.mp clockEv
  have agree : ∀ a, t (K.indexAt E hKE (a + N)) = J.indexAt Z pick (S.index (a + N)) := by
    intro a
    have read := late _ (le_trans (Nat.le_add_left N a) ((Endpoint.indexAt_strictMono S.earlier).id_le (a+N)))
    rw [Endpoint.indexAt_trans sec.2.2.2.1 before, Endpoint.indexAt_trans sect.2.2.2.1 pick,
      secClock, sectClock] at read
    rw [Endpoint.indexAt_trans before S.earlier]
    exact read
  have shift : StrictMono (· + N) := fun _ _ h => Nat.add_lt_add_right h N
  let σ : ℕ → ℕ := K.indexAt E hKE ∘ (· + N)
  have hσ : StrictMono σ := (Endpoint.indexAt_strictMono hKE).comp shift
  let anchor : ℕ → ℕ := S.index ∘ (· + N)
  have hanchor : StrictMono anchor := strict.comp shift
  -- the selected section and the selections paired with those of the old chart
  have names₀ : J.d = (K.selectAnchors σ hσ).d :=
    rd.trans (Retention.d_of_append (K.selectAnchors_path σ hσ)).symm
  obtain ⟨I₂,p₂,g₂,front₂,pairs₂,d₂,ins₂,sel₂,instr₂,idx₂⟩ :=
    Retention.synchronized_selections (rhere.selectRight hσ) (rpairs.selectRight_last hσ) names₀ hanchor
      tail Z pick (Or.inl rfl) (fun a => agree a) steps only
  have hZ : Z.indexAt Z (Or.inl rfl) ∘ anchor = anchor := by
    rw [Endpoint.indexAt_refl]
    rfl
  rw [hZ] at front₂ pairs₂
  have closed₂ : p₂.Closed anchor := .stage front₂ pairs₂
  have quiet₂ : p₂.NoQuietStores := p₂.noQuietStores_of_count d₂
  have selK : K.SelectedFields I₂ σ := (Endpoint.selectedFields_select K σ hσ).trans sel₂
  have start : K.SelectedFields I₂ (K.indexAt E hKE ∘ (· + N)) := selK
  -- the end recalculated without the selections after the section
  have list : E.instructions = K.instructions ++ (rest ++ S.changes.flatMap Change.instructions) := by
    rw [← S.expands, restSteps, List.append_assoc]
  have list₃ : E.instructions = K.instructions ++ rest ++ S.changes.flatMap Change.instructions := by
    rw [list, List.append_assoc]
  obtain ⟨E₂,g,v,hv,selE,instrE₃,maps,idxE,stagesE⟩ :=
    Endpoint.Earlier.replay_drop_selections_stages _ _ (Endpoint.SelectDrop.filter_selections rest)
      (S.changes.flatMap Change.instructions) hKE list₃ (· + N) shift start
  have instrE : E₂.instructions = I₂.instructions ++
      (rest.filter Instruction.notSelect ++ S.changes.flatMap Change.instructions) := by
    rw [instrE₃, List.append_assoc]
  have lenI : I.instructions.length = K.instructions.length + rest.length := by
    rw [restSteps, List.length_append]
  -- the counts and the changes
  have hm : I.m = I₂.m := (congrArg Sigma.fst before.frame_eq).symm.trans selK.flag_count
  have hk : I.k = I₂.k :=
    (congrArg (fun x : Σ a b : ℕ, FlagSignature a b => x.2.1) before.frame_eq).symm.trans selK.free_count
  have free : ∀ (n'' k'' : ℕ) (U' : Set (Space n'')) (W' : Set (Space k'')),
      Instruction.narrow U' W' ∈ rest.filter Instruction.notSelect → k'' = I₂.k := by
    intro n'' k'' U' W' mem
    have inI : Instruction.narrow U' W' ∈ I.instructions := by
      rw [restSteps]
      exact List.mem_append_right _ (List.mem_filter.mp mem).1
    rw [Endpoint.narrow_free inI]
    exact hk
  have frontOld : ∀ i ∈ rest.filter Instruction.notSelect, i.Front :=
    fun i hi => restFront i (List.mem_filter.mp hi).1
  let cs : List (Change I₂.m I₂.k) :=
    (rest.filter Instruction.notSelect).map (Instruction.frontChange I₂.m I₂.k) ++ S.changes.map (Change.cast hm hk)
  have expands : I₂.instructions ++ cs.flatMap Change.instructions = E₂.instructions := by
    rw [instrE, List.flatMap_append, frontChanges_instructions _ frontOld free, Change.flatMap_cast]
  let C : Segment Z I₂ E₂ := InductionCases.replayedPrefix p₂ anchor closed₂.starts g cs expands
  have later : K.Earlier (K.selectAnchors σ hσ) := K.history.subsequence_earlier σ hσ
  have idxK : K.indexAt I₂ (later.trans g₂) = σ := by
    have e : K.indexAt _ later = σ := K.history.subsequence_indexAt σ hσ later
    rw [Endpoint.indexAt_trans later g₂, e, idx₂]
    rfl
  have instrI : I₂.instructions = K.instructions ++ Instruction.select :: tail := by
    rw [instr₂, show (K.selectAnchors σ hσ).instructions = K.instructions ++ [.select] from
      K.history.subsequence_instructions σ hσ, List.append_assoc]
    rfl
  have rp₀ : r.sameInsertion (r.selectRight hσ) := ⟨HEq.rfl, HEq.rfl, rhere.2.1, rfl⟩
  have p₀p₂ : (r.selectRight hσ).sameInsertion p₂ :=
    ⟨ins₂.1.symm, ins₂.2.1.symm, front₂.2.1, ins₂.2.2.2.symm⟩
  refine ⟨U,K,I₂,E₂,before,q,t,sec,rest,C,later.trans g₂,σ,(· + N) ∘ v,hm,hk,qcl,ins,names,restSteps,
    restFront,instrI,selK,hσ,idxK,closed₂,quiet₂,
    closed₂.sectionParents_of_selects quiet₂ sec (Instruction.select :: tail) instrI
      (fun i hi => by rcases List.mem_cons.mp hi with h | h; exacts [h, only i h]),
    Retention.sameInsertion_trans rins (Retention.sameInsertion_trans rp₀ p₀p₂),d₂,rfl,shift.comp hv,selE,
    ?_,maps,?_,instrE,?_⟩
  · funext a
    change anchor (I₂.indexAt E₂ g a) = _
    rw [idxE]
    rfl
  · change K.indexAt I₂ (later.trans g₂) ∘ I₂.indexAt E₂ g = K.indexAt E hKE ∘ ((· + N) ∘ v)
    rw [idxK, idxE]
    rfl
  · intro l hl
    rw [lenI]
    exact stagesE l hl

/-- `front_normalized_of_strict` for a calculation with exact hits. -/
theorem front_normalized (S : Segment Z I E) (hits : S.Hits) (closed : S.retention.Closed S.clock)
    (quiet : S.retention.NoQuietStores)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select) :
    ∃ (U K I₂ E₂ : Endpoint source) (before : K.Earlier I) (q : Retention W U) (t : ℕ → ℕ)
      (_ : SectionOf U K) (rest : List Instruction) (C : Segment Z I₂ E₂) (front : K.Earlier I₂)
      (σ w : ℕ → ℕ) (hm : I.m = I₂.m) (hk : I.k = I₂.k),
      q.Closed t ∧ S.retention.sameInsertion q ∧ W.d = U.d ∧
      I.instructions = K.instructions ++ rest ∧ (∀ i ∈ rest, i.Front) ∧
      I₂.instructions = K.instructions ++ Instruction.select :: tail ∧
      K.SelectedFields I₂ σ ∧ StrictMono σ ∧ K.indexAt I₂ front = σ ∧
      C.retention.Closed C.clock ∧ C.retention.NoQuietStores ∧ C.retention.SectionParents C.clock ∧
      q.sameInsertion C.retention ∧ Z.d = I₂.d ∧
      C.changes = (rest.filter Instruction.notSelect).map (Instruction.frontChange I₂.m I₂.k) ++
        S.changes.map (Change.cast hm hk) ∧
      StrictMono w ∧ E.SelectedFields E₂ w ∧ C.index = S.index ∘ w ∧
      HEq (I₂.inputAt E₂ C.earlier) (K.inputAt E (before.trans S.earlier)) ∧
      K.indexAt I₂ front ∘ I₂.indexAt E₂ C.earlier = K.indexAt E (before.trans S.earlier) ∘ w ∧
      E₂.instructions = I₂.instructions ++
        (rest.filter Instruction.notSelect ++ S.changes.flatMap Change.instructions) ∧
      ∀ l ≤ (S.changes.flatMap Change.instructions).length, ∃ u : ℕ → ℕ, StrictMono u ∧
        (E.atStep (I.instructions.length + l)).SelectedFields
          (E₂.atStep (I₂.instructions.length + (rest.filter Instruction.notSelect).length + l)) u :=
  S.front_normalized_of_strict hits.strict closed quiet sect pick tail steps only

end Segment

#print axioms Endpoint.Earlier.last_selection
#print axioms Retention.identity_frontStage
#print axioms Retention.identity_closedPairs
#print axioms Retention.Closed.frontStage_pairs
#print axioms Retention.ClosedPairs.selectRight_last
#print axioms Retention.FrontStage.selectRight
#print axioms Retention.synchronized_selections
#print axioms Endpoint.SelectDrop.filter_selections
#print axioms Segment.front_tail_selects
#print axioms Retention.Closed.sectionParents_of_selects
#print axioms Segment.front_normalized_of_strict
#print axioms Segment.front_normalized

end Hilbert16.CleanRoom
