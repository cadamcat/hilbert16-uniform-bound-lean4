import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationRead
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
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
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RecipeStartCompose
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # A start after any number of selections, from its receipts

The paired stages and operations of a start, with the primitive comparison of
the two first charts, give the clocks and the local maps of every pair. The
selections in front only change the reference sequence, so the argument for a
single selection applies to each of them in turn. A start which repeats the
operations of a chart also repeats those of each of its earlier charts.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,254–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y E D J : Endpoint source}

private theorem stores_before_step (E : Endpoint source) (i : ℕ) :
    Position.scalarStores (E.path.take i) = (E.atStep i).d := by
  by_cases lt : i < E.path.length
  · have eq : E.path[i]? = some E.path[i] := List.getElem?_eq_getElem lt
    rw [Endpoint.atStep, eq]
    exact Endpoint.scalarStores_before eq
  · rw [Endpoint.atStep, List.getElem?_eq_none (Nat.le_of_not_gt lt),
      List.take_of_length_le (Nat.le_of_not_gt lt)]
    exact E.scalarStores

/-- The paired prefixes have the same number of scalar names after any run of
selections in front. -/
theorem StageReceipts.count_after_front {p : Retention E D} {skip : ℕ} (h : p.StageReceipts skip)
    (selected : ∀ i < skip, D.instructions[i]? = some .select) (i : ℕ) :
    (E.atStep i).d = (D.atStep (i+skip)).d := by
  have pairs := List.forall₂_take i h
  have stores : Position.scalarStores (E.path.take i) =
      Position.scalarStores ((D.path.drop skip).take i) := by
    apply Position.scalarStores_steps
    apply pairs.imp
    rintro old new ⟨g, _, _, _, step⟩
    exact Retention.step.scalarStores g step
  rw [← stores_before_step, ← stores_before_step, Nat.add_comm i skip, List.take_add,
    Position.scalarStores_append, D.selections_store_nothing selected, Nat.zero_add]
  exact stores

/-- A selection of the anchors keeps the comparison along free regimes. -/
theorem MatchesAlongFree.selectRefined {U V : Endpoint source} {g : Retention U V}
    (h : g.MatchesAlongFree) {t : ℕ → ℕ} (strict : StrictMono t) :
    (g.selectRefined strict).MatchesAlongFree := h

/-- A selection of the anchors keeps the insertion. -/
theorem sameInsertion_selectRefined {U V U' V' : Endpoint source} {p : Retention U' V'}
    {g : Retention U V} (h : p.sameInsertion g) {t : ℕ → ℕ} (strict : StrictMono t) :
    p.sameInsertion (g.selectRefined strict) := h

/-- Of two earlier charts of one chart, the one with the shorter path is earlier
than the other. -/
theorem _root_.Hilbert16.CleanRoom.Endpoint.Earlier.of_length {U W Z : Endpoint source}
    (a : U.Earlier Z) (b : W.Earlier Z) (le : U.path.length ≤ W.path.length) : U.Earlier W := by
  have eq := b.atStep_le le
  rw [a.atStep_length] at eq
  have earlier := W.atStep_earlier U.path.length
  rw [← eq] at earlier
  exact earlier

/-- A comparison of the old first chart with a chart of the front run passes to
the chart after the whole run of selections in front. -/
theorem initial_matches_after_front_of {p : Retention E D} {Q : Endpoint source}
    {g : Retention E.first Q} (cmp : g.MatchesAlongFree) (insertion : p.sameInsertion g)
    (QD : Q.Earlier D) {skip : ℕ} (len : Q.path.length ≤ skip)
    (selected : ∀ i < skip, D.instructions[i]? = some .select) :
    ∀ q : Retention (E.atStep 0) (D.atStep (0+skip)), p.sameInsertion q → q.MatchesAlongFree := by
  have chain : ∀ j, Q.path.length ≤ j → j ≤ skip → ∃ (U : Endpoint source)
      (g' : Retention E.first U), U = D.atStep j ∧ g'.MatchesAlongFree ∧ p.sameInsertion g' := by
    intro j
    induction j with
    | zero =>
      intro hQ _
      have at0 := QD.atStep_length
      rw [show Q.path.length = 0 by omega] at at0
      exact ⟨Q,g,at0.symm,cmp,insertion⟩
    | succ j ih =>
      intro hQ hj
      by_cases e : Q.path.length = j + 1
      · have at1 := QD.atStep_length
        rw [e] at at1
        exact ⟨Q,g,at1.symm,cmp,insertion⟩
      · obtain ⟨U,g',hU,along,ins⟩ := ih (by omega) (by omega)
        subst hU
        obtain ⟨t,strict,eq⟩ := D.each_selection j .select (selected j (by omega)) rfl
        have point : (D.atStep j).selectAnchors t strict = D.atStep (j+1) := eq
        exact ⟨_,g'.selectRefined strict,point,along.selectRefined strict,
          sameInsertion_selectRefined ins strict⟩
  have count : (E.atStep 0).d = (D.atStep (0+skip)).d := by
    rw [← stores_before_step, ← stores_before_step, Nat.zero_add, D.selections_store_nothing selected]
    rfl
  obtain ⟨U,g',hU,along,ins⟩ := chain (0+skip) (by omega) (by omega)
  subst hU
  rw [← E.first_eq_atStep] at count ⊢
  intro q keep
  have same : g'.sameInsertion q :=
    ⟨keep.1.trans ins.1.symm,keep.2.1.trans ins.2.1.symm,keep.2.2.1,
      keep.2.2.2.trans ins.2.2.2.symm⟩
  rw [← eq_of_sameInsertion ins.2.2.1 same count]
  exact along

/-- The primitive comparison of the first charts passes to the chart after any
run of selections in front. -/
theorem initial_matches_after_front {p : Retention E D} {g : Retention E.first D.first}
    {s : ℕ → ℕ} (prim : g.Primitive s) (insertion : p.sameInsertion g)
    {skip : ℕ} (selected : ∀ i < skip, D.instructions[i]? = some .select) :
    ∀ q : Retention (E.atStep 0) (D.atStep (0+skip)), p.sameInsertion q → q.MatchesAlongFree :=
  initial_matches_after_front_of prim.matchesAlongFree insertion D.first_earlier
    (by rw [prim.2.1]; exact Nat.zero_le _) selected

/-- The receipts of a start after any run of selections in front, with the
primitive comparison of the first charts, give the whole repeated start.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,254–262`. -/
theorem StageReceipts.repeats_of_front {p : Retention E D} {s : ℕ → ℕ} {skip : ℕ}
    (receipt : p.StageReceipts skip) (stage : p.SameStage s) (pass : p.Passive)
    (selected : ∀ i < skip, D.instructions[i]? = some .select)
    {Q : Endpoint source} {g : Retention E.first Q} (cmp : g.MatchesAlongFree)
    (insertion : p.sameInsertion g) (QD : Q.Earlier D) (short : Q.path.length ≤ skip) :
    p.RepeatsSteps s := by
  have le : skip ≤ D.path.length := by
    by_contra! h
    have read := selected D.path.length h
    have lt := (List.getElem?_eq_some_iff.mp read).1
    simp only [Endpoint.instructions,List.length_map] at lt
    omega
  have len : D.path.length = E.path.length + skip := by
    have eq := receipt.length_eq
    rw [List.length_drop] at eq
    omega
  have base := initial_matches_after_front_of cmp insertion QD short selected
  have counts := receipt.count_after_front selected
  refine ⟨skip,selected,?_⟩
  have pairs := List.forall₂_iff_get.mp receipt
  apply List.forall₂_of_length_eq_of_get pairs.1
  intro i hi hj
  let old := E.path.get ⟨i,hi⟩
  let new := (D.path.drop skip).get ⟨i,hj⟩
  have oldMem : old ∈ E.path := List.get_mem _ _
  have newMem : new ∈ D.path.drop skip := List.get_mem _ _
  obtain ⟨g',t',before,ins,step⟩ := pairs.2 i hi hj
  have oldGet : E.path[i]? = some old := List.getElem?_eq_getElem hi
  have newGet : D.path[skip+i]? = some new := by
    rw [← List.getElem?_drop, List.getElem?_eq_getElem hj] <;> rfl
  refine ⟨g',t',before,ins,step,?_,?_⟩
  · have ref := SameStage.ancestor_clock before stage
      (Endpoint.before_earlier oldMem) (Endpoint.before_earlier (List.mem_of_mem_drop newMem))
    rw [Endpoint.indexAt_before oldMem,Endpoint.indexAt_before (List.mem_of_mem_drop newMem)] at ref
    exact ref
  · have oldEq : old.before = E.atStep i := by simp [Endpoint.atStep,oldGet]
    have newEq : new.before = D.atStep (i+skip) := by
      rw [show i + skip = skip + i from Nat.add_comm i skip]
      simp [Endpoint.atStep,newGet]
    rw [← Endpoint.inputAt_before oldMem,← Endpoint.inputAt_before (List.mem_of_mem_drop newMem)]
    exact receipt.maps_at_endpoints len stage pass counts base hi.le oldEq newEq
      (Endpoint.before_earlier oldMem) (Endpoint.before_earlier (List.mem_of_mem_drop newMem)) g' ins

/-- A start which repeats the operations of a chart contains, at the matching
position, a start of each earlier chart with the same insertion, the same run
of selections in front and the paired receipts. -/
theorem RepeatsSteps.alignedAncestor {p : Retention Y J} {s : ℕ → ℕ}
    (steps : p.RepeatsSteps s) (stage : p.SameStage s) (pass : p.Passive) (h : X.Earlier Y) :
    ∃ (I : Endpoint source) (before : I.Earlier J) (q : Retention X I) (t : ℕ → ℕ) (skip : ℕ),
      q.SameStage t ∧ p.sameInsertion q ∧
      I.path.length = X.path.length + skip ∧ J.path.length = Y.path.length + skip ∧
      (∀ i < skip, I.instructions[i]? = some .select) ∧ q.StageReceipts skip ∧
      p.StageReceipts skip ∧ (∀ i < skip, J.instructions[i]? = some .select) ∧
      ∀ᶠ a in atTop, t (I.indexAt J before a) = X.indexAt Y h (s a) := by
  obtain ⟨skip,selected,pairs⟩ := steps
  have receipt : p.StageReceipts skip :=
    pairs.imp fun _ _ ⟨g,t,stage,ins,step,_,_⟩ => ⟨g,t,stage,ins,step⟩
  have le : skip ≤ J.path.length := by
    by_contra! h
    have read := selected J.path.length h
    have lt := (List.getElem?_eq_some_iff.mp read).1
    simp only [Endpoint.instructions,List.length_map] at lt
    omega
  have full : J.path.length = Y.path.length + skip := by
    have eq := pairs.length_eq
    rw [List.length_drop] at eq
    omega
  rcases h with rfl | ⟨old,mem,rfl⟩
  · refine ⟨J,Or.inl rfl,p,s,skip,stage,⟨HEq.rfl,HEq.rfl,pass,rfl⟩,full,full,selected,receipt,receipt,
      selected,?_⟩
    simp [Endpoint.indexAt]
  obtain ⟨i,hi,hold⟩ := List.mem_iff_getElem.mp mem
  have rel := List.forall₂_iff_get.mp pairs
  have hi' : i < (J.path.drop skip).length := rel.1 ▸ hi
  let new := (J.path.drop skip)[i]'hi'
  obtain ⟨q,t,same,insertion,_,clock,_⟩ := rel.2 i hi hi'
  have getOld : Y.path[i]? = some old := by
    rw [List.getElem?_eq_getElem hi,hold]
  have getNew : J.path[skip+i]? = some new := by
    rw [← List.getElem?_drop, List.getElem?_eq_getElem hi']
  have present : new ∈ J.path := List.mem_of_getElem? getNew
  let before := Endpoint.before_earlier present
  have oldBefore := Endpoint.before_earlier mem
  have length : new.before.path.length = old.before.path.length + skip := by
    rw [J.ordered _ _ getNew, Y.ordered _ _ getOld]
    omega
  have first : ∀ l < skip, new.before.instructions[l]? = some .select := by
    intro l hl
    have cut := before.instructions_eq
    rw [← cut, List.getElem?_take_of_lt (by omega : l < new.before.path.length)]
    exact selected l hl
  subst old
  refine ⟨new.before,before,q,t,skip,same,insertion,length,full,first,
    receipt.prefix oldBefore before insertion length,receipt,selected,?_⟩
  rw [Endpoint.indexAt_before present,Endpoint.indexAt_before mem]
  exact clock

/-- The receipts of a start after any run of selections in front, with the
primitive comparison of the first charts, give the whole repeated start. -/
theorem StageReceipts.repeats_of_primitive {p : Retention E D} {s : ℕ → ℕ} {skip : ℕ}
    (receipt : p.StageReceipts skip) (stage : p.SameStage s) (pass : p.Passive)
    (selected : ∀ i < skip, D.instructions[i]? = some .select)
    {g : Retention E.first D.first} {u : ℕ → ℕ} (primitive : g.Primitive u)
    (insertion : p.sameInsertion g) : p.RepeatsSteps s :=
  receipt.repeats_of_front stage pass selected primitive.matchesAlongFree insertion D.first_earlier
    (by rw [primitive.2.1]; exact Nat.zero_le _)

/-- A start of a visible recipe, not the identity, contains a start of the
same kind for each earlier chart.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,254–262,793–816`. -/
theorem RepeatedStart.ancestor {p : Retention Y J} {s : ℕ → ℕ}
    (stage : p.SameStage s) (pass : p.Passive) (steps : p.RepeatsSteps s) (front : p.FrontStart)
    (h : X.Earlier Y) :
    ∃ (I : Endpoint source) (before : I.Earlier J) (q : Retention X I) (t : ℕ → ℕ) (skip : ℕ),
      q.RepeatedStart t ∧ p.sameInsertion q ∧
      I.path.length = X.path.length + skip ∧ J.path.length = Y.path.length + skip ∧
      (∀ i < skip, I.instructions[i]? = some .select) ∧ q.StageReceipts skip ∧
      p.StageReceipts skip ∧ (∀ i < skip, J.instructions[i]? = some .select) ∧
      ∀ᶠ a in atTop, t (I.indexAt J before a) = X.indexAt Y h (s a) := by
  obtain ⟨I,before,q,t,skip,same,insertion,length,full,selected,receipt,receiptP,selectedP,clock⟩ :=
    steps.alignedAncestor stage pass h
  obtain ⟨Q,g,frontQ,lenQ,matchQ,keep,maps⟩ := front
  have keep' : q.sameInsertion g :=
    ⟨keep.1.trans insertion.1.symm,keep.2.1.trans insertion.2.1.symm,keep.2.2.1,
      keep.2.2.2.trans insertion.2.2.2.symm⟩
  have firstX : X.first = Y.first := h.first_eq
  have QI : Q.Earlier I := frontQ.1.of_length before (by omega)
  have front' : ∃ g' : Retention X.first Q, g'.FrontMatch ∧ q.sameInsertion g' ∧
      MapsTo g'.project Q.field.core.realDomain X.first.field.core.realDomain := by
    rw [firstX]
    exact ⟨g,matchQ,keep',maps⟩
  obtain ⟨g',match',keep'',maps'⟩ := front'
  have repeats := receipt.repeats_of_front same insertion.2.2.1 selected match'.1 keep'' QI
    (by omega)
  exact ⟨I,before,q,t,skip,.inr ⟨same,insertion.2.2.1,repeats,same.formulas,same.leading,
    Q,g',⟨QI,frontQ.2⟩,by omega,match',keep'',maps'⟩,
    insertion,length,full,selected,receipt,receiptP,selectedP,clock⟩

#print axioms MatchesAlongFree.selectRefined
#print axioms sameInsertion_selectRefined
#print axioms StageReceipts.count_after_front
#print axioms initial_matches_after_front
#print axioms StageReceipts.repeats_of_front
#print axioms StageReceipts.repeats_of_primitive
#print axioms Endpoint.Earlier.of_length
#print axioms initial_matches_after_front_of
#print axioms RepeatsSteps.alignedAncestor
#print axioms RepeatedStart.ancestor

end Hilbert16.CleanRoom.Retention
