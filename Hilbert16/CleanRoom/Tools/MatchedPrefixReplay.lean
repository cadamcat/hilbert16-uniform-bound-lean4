import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.CompletedPairedCorrection
import Hilbert16.CleanRoom.Tools.CompletedRealRetainedComparison
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionCofinalAssembly
import Hilbert16.CleanRoom.Tools.RestrictionCofinalReplay
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionReplayIdentity
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.Retest.PrefixSupport
/-! # A calibrated prefix replayed at the start of a retest

The admission of the regrouped changes is kept as a separate premise, so the
comparison applies to scaling and thickness changes as well as to structural
ones. The matched prefix keeps the original finite calculation, hence equal
scalar counts. Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–245,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y I J E : Endpoint source}

/-- The replayed prefix has the matched initial and final endpoints. -/
def replayedPrefix {I : Endpoint source} (q : Retention X I) (t : ℕ → ℕ)
    (start : q.Starts t) (before : I.Earlier J) (cs : List (Change I.m I.k))
    (expands : I.instructions ++ cs.flatMap Change.instructions = J.instructions) : Segment X I J where
  retention := q
  clock := t
  initial := start
  earlier := before
  sameFlag := before.current.choose.symm
  sameFree := (Endpoint.inputAt_free before).choose
  changes := cs
  expands := expands

/-- The matched chronology supplies the regrouped prefix, its actual
admission and the trace of the added coordinates. -/
def MatchedPrefixReplayWith (p : Retention Y J) (extra : ∀ I : Endpoint source, Segment X I J → Prop) : Prop :=
  ∀ {I : Endpoint source} (q : Retention X I) (skip : ℕ) (t : ℕ → ℕ)
    (start : q.Starts t) (before : I.Earlier J),
    p.Passive → p.StageReceipts skip → skip ≤ 1 →
    (skip = 1 → J.instructions[0]? = some .select) →
    I.path.length = X.path.length + skip → p.sameInsertion q →
    ∃ (cs : List (Change I.m I.k))
      (expands : I.instructions ++ cs.flatMap Change.instructions = J.instructions),
      let V := replayedPrefix q t start before cs expands
      0 < V.shape.length ∧ (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
      (∀ j ∉ range p.position, ∃ l ∉ range V.retention.position,
        Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) ∧ extra I V

abbrev MatchedPrefixReplay (p : Retention Y J) : Prop :=
  MatchedPrefixReplayWith (X := X) p (fun _ _ => True)

abbrev PlainPrefixReplay (S : Segment Y J E) : Prop :=
  MatchedPrefixReplay (X := X) S.retention

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The locally compared maps of a retested continuation and the
admitted regrouped prefix share the same physical clock.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–245,383–401`. -/
theorem compare_matched_prefix_with_receipt (B : Segment X X Y) (p : Retention Y J)
    (plain : B.Plain) (active : 0 < B.shape.length)
    {extra : ∀ I : Endpoint source, Segment X I J → Prop}
    (replay : MatchedPrefixReplayWith p extra)
    {s : ℕ → ℕ} (chron : p.chronological s)
    (primitive : ∃ (g : Retention Y.first J.first) (u : ℕ → ℕ),
      g.Primitive u ∧ p.sameInsertion g) :
    ∃ (I : Endpoint source) (V : Segment X I J),
      0 < V.shape.length ∧ (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
      (∀ j ∉ range p.position, ∃ l ∉ range V.retention.position,
        Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) ∧
      p.AlongFree (fun x => V.input x = B.input (p.project x)) ∧
      (∀ᶠ a in atTop, V.index a = B.index (s a)) ∧ p.sameInsertion V.retention ∧ extra I V ∧
      V.retention.LiteralStart V.clock ∧
      ∃ skip ≤ 1, (skip = 1 → J.instructions[0]? = some .select) ∧
        p.StageReceipts skip ∧ I.path.length = X.path.length + skip := by
  have old := B.earlier
  obtain ⟨g,u,prim,primitiveIns⟩ := primitive
  have ppass := chron.2.1
  have stageY := chron.1
  obtain ⟨skip,bound,selected,steps⟩ := chron.2.2
  have fullReceipt : p.StageReceipts skip := by
    apply List.Forall₂.imp _ steps
    rintro old new ⟨r,s,ss,si,st,_,_⟩
    exact ⟨r,s,ss,si,st⟩
  have fullLength : J.path.length = Y.path.length + skip := by
    have eq := fullReceipt.length_eq
    rw [List.length_drop] at eq
    by_cases sh : skip ≤ J.path.length
    · omega
    · have : skip = 1 := by omega
      have first := selected this
      have lt := (List.getElem?_eq_some_iff.mp first).choose
      simp [Endpoint.instructions] at lt
      omega
  have nonempty : 0 < (B.changes.flatMap Change.instructions).length := by
    generalize hc : B.changes = cs
    cases cs with
    | nil =>
      exfalso
      simp [Segment.shape,hc] at active
    | cons c cs =>
      have pos : 0 < c.instructions.length := by
        cases c <;> simp [Change.instructions,Replacement.regular,Replacement.thickness,
          Replacement.promotion,Replacement.withFresh,Replacement.system]
      simp only [List.flatMap_cons,List.length_append]
      omega
  have ha : X.path.length < Y.path.length := by
    have eq := congrArg List.length B.expands
    simp only [List.length_append,Endpoint.instructions,List.length_map] at eq
    omega
  have pair := fullReceipt.adjacent ha
  rw [old.atStep_length] at pair
  obtain ⟨q,t,_,_,stage,ins,_,_,_⟩ := pair
  let K := J.atStep (X.path.length+skip)
  let before : K.Earlier J := J.atStep_earlier _
  have length : K.path.length = X.path.length+skip := J.atStep_path_length (by omega)
  have receipt := fullReceipt.prefix old before ins length
  have selK : skip = 1 → K.instructions[0]? = some .select := by
    intro eq
    rw [← before.instructions_eq,List.getElem?_take_of_lt (by omega : 0 < K.path.length)]
    exact selected eq
  have qPrimitive : ∃ (g' : Retention X.first K.first) (u' : ℕ → ℕ),
      g'.Primitive u' ∧ q.sameInsertion g' := by
    rw [old.first_eq_RestrictionAncestorFields,before.first_eq_RestrictionAncestorFields]
    exact ⟨g,u,prim,primitiveIns.1.trans ins.1.symm,primitiveIns.2.1.trans ins.2.1.symm,
      primitiveIns.2.2.1,primitiveIns.2.2.2.trans ins.2.2.2.symm⟩
  obtain ⟨g',u',prim',ins'⟩ := qPrimitive
  have qchron := receipt.chronological_of_real_primitive stage ins.2.2.1 bound selK prim' ins'
  have literal : q.LiteralStart t := Or.inr ⟨qchron,qchron.1.formulas,qchron.1.leading,g',u',prim',ins'⟩
  have start := literal.starts
  obtain ⟨cs,expands,activeV,validV,trace,keep⟩ := replay q skip t start before ppass fullReceipt bound selected length ins
  let V := replayedPrefix q t start before cs expands
  have base := Retention.initial_real_matchesAlongFree prim primitiveIns bound selected
  have oldEq : X = Y.atStep X.path.length := old.atStep_length.symm
  have newEq : K = J.atStep (X.path.length+skip) := by
    rw [← length]
    exact before.atStep_length.symm
  have along := fullReceipt.maps_along_endpoints fullLength ppass (fullReceipt.count_at bound selected) base ha.le oldEq newEq old before q ins
  have map : p.AlongFree (fun x => V.input x = B.input (p.project x)) := by
    intro W
    filter_upwards [along W] with a cmp free
    exact (cmp free).mono fun x eq => by rw [plain.input]; exact eq
  have time := Retention.SameStage.ancestor_clock stage stageY old before
  rw [← plain.index] at time
  exact ⟨K,V,activeV,validV,trace,map,time,ins,keep,literal,skip,bound,selected,fullReceipt,length⟩

theorem compare_matched_prefix (B : Segment X X Y) (p : Retention Y J)
    (plain : B.Plain) (active : 0 < B.shape.length) (replay : MatchedPrefixReplay (X := X) p)
    {s : ℕ → ℕ} (chron : p.chronological s)
    (primitive : ∃ (g : Retention Y.first J.first) (u : ℕ → ℕ),
      g.Primitive u ∧ p.sameInsertion g) :
    ∃ (I : Endpoint source) (V : Segment X I J),
      0 < V.shape.length ∧ (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
      (∀ j ∉ range p.position, ∃ l ∉ range V.retention.position,
        Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) ∧
      p.AlongFree (fun x => V.input x = B.input (p.project x)) ∧
      (∀ᶠ a in atTop, V.index a = B.index (s a)) ∧ p.sameInsertion V.retention ∧
      V.retention.LiteralStart V.clock := by
  obtain ⟨I,V,activeV,validV,trace,map,time,ins,_,literal,_⟩ :=
    compare_matched_prefix_with_receipt B p plain active (extra := fun _ _ => True)
      (fun {I} => replay (I := I)) chron primitive
  exact ⟨I,V,activeV,validV,trace,map,time,ins,literal⟩

theorem compare_plain_replay
    (B : Segment X X Y) (S : Segment Y J E)
    (plain : B.Plain) (active : 0 < B.shape.length) (replay : PlainPrefixReplay (X := X) S)
    (hs : S.Hits) (chron : S.retention.chronological S.clock)
    (primitive : ∃ (g : Retention Y.first J.first) (u : ℕ → ℕ),
      g.Primitive u ∧ S.retention.sameInsertion g) :
    ∃ (I : Endpoint source) (V : Segment X I J),
      0 < V.shape.length ∧ (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
      (∀ j ∉ range S.retention.position, ∃ l ∉ range V.retention.position,
        Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) ∧
      (∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
        V.input (S.atStart (W.point a)) = B.input (S.input (W.point a))) ∧
      (∀ᶠ a in atTop, (V.extend S.suffix).index a = (B.index ∘ S.index) a) ∧
      S.retention.sameInsertion V.retention ∧ V.retention.LiteralStart V.clock := by
  obtain ⟨I,V,activeV,validV,trace,comparison,clock,ins,literal⟩ :=
    compare_matched_prefix B S.retention plain active replay chron primitive
  have map : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      V.input (S.atStart (W.point a)) = B.input (S.input (W.point a)) := by
    intro W
    filter_upwards [comparison.on_earlier S.earlier W] with a cmp
    have free : S.retention.FreeAdmitted (S.atStart (W.point a)) :=
      ((Y.field.core.real_domain_product _).mp (hs.inside (W.admissible a))).2
    exact (cmp free).self_of_nhds
  have time : ∀ᶠ a in atTop, (V.extend S.suffix).index a = (B.index ∘ S.index) a := by
    rw [Segment.extend_index]
    exact (Endpoint.indexAt_strictMono S.earlier).tendsto_atTop.eventually clock
  exact ⟨I,V,activeV,validV,trace,map,time,ins,literal⟩

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once the matched instructions have been grouped, their exact
comparison at the initial ancestor and their suffix maps are recovered
from the actual chronological receipt. A final selection and cut
then give all exact-output fields. -/
theorem exact_prepend_of_plain_replay
    (B : Segment X X Y) (S : Segment Y J E)
    (plain : B.Plain) (hb : B.Hits)
    (first : ∀ j c, B.changes[j]? = some c → B.validChange j c)
    (active : 0 < B.shape.length) (replay : PlainPrefixReplay (X := X) S)
    (hs : S.Hits) (literal : S.retention.LiteralStart S.clock)
    (valid : ∀ j c, S.changes[j]? = some c → S.validChange j c)
    (dim : Y.n ≤ X.n) (dim' : E.n ≤ Y.n) (i : Fin (X.d+1))
    (zero : (E.slots (S.outputSlot (B.outputSlot i hb.slots) hs.slots)).core.tree.array.IsZero)
    (through : Y.history.Through → E.history.Through) : ExactOutput X i := by
  rcases literal with unchanged | ⟨chron,forms,leading,primitive⟩
  · exact Segment.exact_prepend_identity_start B S plain hb hs unchanged
      first valid dim dim' i zero
  · obtain ⟨I,V,activeV,validV,trace,map,time,ins,start⟩ :=
      compare_plain_replay B S plain active replay hs chron primitive
    have slots (j : Fin (X.d+1)) : (V.retention.slot j).val =
        (S.retention.slot (B.outputSlot j hb.slots)).val := by
      rw [V.retention.slot_eq_cast start.count,S.retention.slot_eq_cast chron.count]
      simp only [Fin.val_cast,Segment.outputSlot,plain.1]
      rfl
    exact Segment.exact_prepend_cofinal B V S hb hs plain activeV validV valid trace map time ins
      slots start dim dim' i zero through

#print axioms compare_matched_prefix_with_receipt
#print axioms compare_matched_prefix
#print axioms compare_plain_replay
#print axioms exact_prepend_of_plain_replay

end Hilbert16.CleanRoom.InductionCases
