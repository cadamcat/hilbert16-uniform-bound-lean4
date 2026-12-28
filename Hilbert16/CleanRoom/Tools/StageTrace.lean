import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.StageStarts
import Hilbert16.CleanRoom.Tools.TraceChangeLift
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The retested operations between two stages form a trace

Along a retest whose scalar names are counted alike on both sides, the
comparison at each stage is fixed by the insertion. The operation which
follows a stage is paired with its retested operation; the comparison of
the next stages follows from the one before by the adjacent step, with
commuting input maps. So the retested operations between two stages are a
replayed continuation of the old ones, recorded step by step.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:256–262,302–318`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Z I : Endpoint source}

/-- Two comparisons with the insertion of a third have the same insertion. -/
theorem sameInsertion.of_common {E D U V U' V' : Endpoint source} {p : Retention E D}
    {q : Retention U V} {q' : Retention U' V'} (h : p.sameInsertion q) (h' : p.sameInsertion q') :
    q.sameInsertion q' :=
  ⟨h'.1.trans h.1.symm,h'.2.1.trans h.2.1.symm,h'.2.2.1,h'.2.2.2.trans h.2.2.2.symm⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Between two stages of a retest with equal scalar counts, the retested
operations are a trace of the stage comparisons. -/
theorem StageReceipts.stage_trace {p : Retention Z I} {skip : ℕ} (receipts : p.StageReceipts skip)
    (counts : ∀ a, (Z.atStep a).d = (I.atStep (a+skip)).d)
    (base : ∀ q : Retention (Z.atStep 0) (I.atStep (0+skip)), p.sameInsertion q → q.MatchesAlongFree)
    {c : ℕ} (hc : c ≤ Z.path.length) (q₂ : Retention (Z.atStep c) (I.atStep (c+skip)))
    (ins₂ : p.sameInsertion q₂) :
    ∀ l a, a + l = c → ∀ q₁ : Retention (Z.atStep a) (I.atStep (a+skip)), p.sameInsertion q₁ →
      q₁.Trace q₂ ((Z.instructions.drop a).take l) ((I.instructions.drop (a+skip)).take l) := by
  have advance : AdjacentComparison source := fun p out hp ins c c' l r s m =>
    (adjacentComparisonAndMaps p out hp ins c c' l r s m).1
  have compare := receipts.compare_at advance counts base
  intro l
  induction l with
  | zero =>
    intro a hac q₁ ins₁
    subst hac
    have e : q₁ = q₂ := eq_of_sameInsertion ins₁.2.2.1 (ins₁.of_common ins₂) (counts a)
    subst e
    rw [List.take_zero,List.take_zero]
    exact .nil _
  | succ l ih =>
    intro a hac q₁ ins₁
    have ha : a < Z.path.length := by omega
    obtain ⟨g,s,i,j,stage,ins,step,oldActual,newActual,ri,rj⟩ := receipts.adjacent_instructions ha
    have e : g = q₁ := eq_of_sameInsertion ins.2.2.1 (ins.of_common ins₁) (counts a)
    subst e
    obtain ⟨lenZ,getZ⟩ := List.getElem?_eq_some_iff.mp ri
    obtain ⟨lenI,getI⟩ := List.getElem?_eq_some_iff.mp rj
    have listZ : (Z.instructions.drop a).take (l+1) = i :: (Z.instructions.drop (a+1)).take l := by
      rw [List.drop_eq_getElem_cons lenZ,getZ,List.take_succ_cons]
    have listI : (I.instructions.drop (a+skip)).take (l+1) =
        j :: (I.instructions.drop (a+1+skip)).take l := by
      rw [List.drop_eq_getElem_cons lenI,getI,List.take_succ_cons,Nat.add_right_comm]
    rw [listZ,listI]
    have next : ∃ q' : Retention (Z.atStep (a+1)) (I.atStep (a+1+skip)), p.sameInsertion q' := by
      rcases Nat.eq_zero_or_pos l with rfl | pos
      · subst hac
        exact ⟨q₂,ins₂⟩
      · obtain ⟨g',_,_,_,_,ins',_⟩ := receipts.adjacent_instructions (a := a+1) (by omega)
        exact ⟨g',ins'⟩
    obtain ⟨q',ins'⟩ := next
    have cmp := compare a ha.le g ins
    have maps := (adjacentComparisonAndMaps g q' ins.2.2.1 (ins.of_common ins')
      (counts a) (counts (a+1)) oldActual newActual step cmp).2
    have grow := (Z.atStep_mono (show a ≤ a+1 by omega) (show a+1 ≤ Z.path.length by omega)).d_le
    have record : g.StepRecord q' i j := by
      refine ⟨step,newActual,ins'.of_common ins,ins'.2.2.1,?_,?_,maps⟩
      · intro x
        have := x.isLt
        refine ⟨⟨x.val,by omega⟩,rfl,?_⟩
        rw [q'.slot_eq_cast (counts (a+1)),g.slot_eq_cast (counts a)]
        rfl
      · intro y hy
        rw [q'.slot_eq_cast (counts (a+1))]
        change y.val = _
        have := counts a
        omega
    exact .cons oldActual ins.2.2.1 record (ih (a+1) (by omega) q' ins')

/-- A trace starts at any chart equal to its replaying chart. -/
theorem trace_retarget {E₀ D₀ W E₁ D₁ : Endpoint source} (h : D₀ = W) (q₁ : Retention E₀ D₀)
    (q₂ : Retention E₁ D₁) {l₁ l₂ : List Instruction} (pass : q₁.Passive) (tr : q₁.Trace q₂ l₁ l₂) :
    ∃ q : Retention E₀ W, q.Passive ∧ q.Trace q₂ l₁ l₂ := by
  subst h
  exact ⟨q₁,pass,tr⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The operations of an exact retest after the stage of an earlier chart
are grouped into one structural change for each change of the old
continuation; the group starts at the stage of the earlier chart, which
is itself a start of the retest of that chart. -/
theorem stage_block (p : Retention Z I) (clock : ℕ → ℕ) {skip : ℕ} (passive : p.Passive)
    (within : p.FrontWithin skip)
    (selected : ∀ y ∈ I.path.take skip, y.instruction = .select)
    (steps : List.Forall₂ (p.EmbeddedStepPlain clock) Z.path (I.path.drop skip))
    {Y : Endpoint source} (hY : Y.Earlier Z) (lt : Y.path.length < Z.path.length)
    (cs : List (Change Y.m Y.k)) (replayable : ∀ c ∈ cs, c.Replayable)
    (expands : Y.instructions ++ cs.flatMap Change.instructions = Z.instructions) :
    ∃ (W : Endpoint source) (hW : W.Earlier I) (g : Retention Y W) (t : ℕ → ℕ) (_ : g.Starts t)
      (cs' : List (Change W.m W.k)),
      g.Closed t ∧ g.FrontWithin skip ∧ p.sameInsertion g ∧ W.path.length = Y.path.length + skip ∧
      (∀ y ∈ W.path.take skip, y.instruction = .select) ∧
      List.Forall₂ (g.EmbeddedStepPlain t) Y.path (W.path.drop skip) ∧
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
  have steps' : List.Forall₂ (p.EmbeddedStepPlain clock) Z.path ((I.path.drop skip).take Z.path.length) := by
    rw [List.take_of_length_le (le_of_eq lenEq)]
    exact steps
  obtain ⟨W,hW,g,t,start,closedG,frontW,ins,lenW,selW,embW,slotsW,clockW⟩ :=
    stage_starts p clock within selected steps' hY lt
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

#print axioms sameInsertion.of_common
#print axioms StageReceipts.stage_trace
#print axioms trace_retarget
#print axioms stage_block

end Hilbert16.CleanRoom.Retention
