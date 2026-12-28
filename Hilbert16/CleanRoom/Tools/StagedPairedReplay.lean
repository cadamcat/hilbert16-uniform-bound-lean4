import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedReplay
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.PairedCorrectionReplay
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # The paired replay read at the stage of each running comparison

The paired replay of a continuation replays each operation from a running
comparison of the two charts before it. That comparison is at its stage,
compares the retained free inputs along the admitted regimes, and is closed
through its stage whenever the comparison at the start is. The replayed trace
records this before every replayed operation other than a correction and a
zero section.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–48,233–262,598–605,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The operations before which the replay records its running comparison at
its stage: all except a correction and a zero section. -/
def Instruction.Staged : Instruction → Prop
  | .adjust => False
  | .restrict _ => False
  | _ => True

/-- A running comparison at its stage, comparing the retained free inputs
along the admitted regimes, and closed through its stage at every strength at
which the condition holds. -/
def Retention.StagedAt [flag : Retention.StoreFlag] {E D : Endpoint source} (p : Retention E D) (Cond : Bool → Prop) : Prop :=
  (∃ s, p.SameStage s) ∧ p.MatchesAlongFree ∧ ∀ strict, Cond strict → ∃ s, p.ClosedThrough s strict

/-- A replayed continuation with its running comparisons, each at its stage
before a replayed operation other than a correction and a zero section. -/
inductive Retention.StagedTrace [flag : Retention.StoreFlag] (Cond : Bool → Prop) : {E D E' D' : Endpoint source} →
    Retention E D → Retention E' D' → List Instruction → List Instruction → Prop
  | nil {E D : Endpoint source} (p : Retention E D) : Retention.StagedTrace Cond p p [] []
  | cons {E D E₁ D₁ E' D' : Endpoint source} {p : Retention E D} {q : Retention E₁ D₁}
      {r : Retention E' D'} {i j : Instruction} {is js : List Instruction}
      (actual : ActualStep E E₁ i) (passive : p.Passive) (record : p.StepRecord q i j)
      (staged : i.Staged → p.StagedAt Cond)
      (rest : Retention.StagedTrace Cond q r is js) : Retention.StagedTrace Cond p r (i :: is) (j :: js)
  | selected {E D D₁ E' D' : Endpoint source} {p : Retention E D} {q : Retention E D₁}
      {r : Retention E' D'} {l : ℕ} {is js : List Instruction}
      (actual : ActualStep D D₁ .select) (passive : p.Passive) (same : q.sameInsertion p)
      (passive' : q.Passive) (slots : ∀ x, (q.slot x).val = (p.slot x).val)
      (maps : p.AdjacentMaps q) (rest : Retention.StagedTrace Cond q r (.restrict l :: is) js) :
      Retention.StagedTrace Cond p r (.restrict l :: is) (.select :: js)

namespace Retention.StagedTrace

variable {Cond Cond' : Bool → Prop} {E D E' D' E'' D'' : Endpoint source}

/-- A staged trace is a trace. -/
theorem toTrace {flag : Retention.StoreFlag} {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : StagedTrace Cond p r is js) : p.Trace r is js := by
  induction h with
  | nil p => exact .nil p
  | cons actual passive record _ _ ih => exact .cons actual passive record ih
  | selected actual passive same passive' slots maps _ ih =>
    exact .selected actual passive same passive' slots maps ih

/-- A stronger condition keeps the trace staged. -/
theorem mono {flag : Retention.StoreFlag} {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (weaker : ∀ strict, Cond strict → Cond' strict) (h : StagedTrace Cond' p r is js) :
    StagedTrace Cond p r is js := by
  induction h with
  | nil p => exact .nil p
  | cons actual passive record staged _ ih =>
    refine .cons actual passive record (fun hi => ?_) ih
    obtain ⟨same, room, closed⟩ := staged hi
    exact ⟨same, room, fun strict h => closed strict (weaker strict h)⟩
  | selected actual passive same passive' slots maps _ ih =>
    exact .selected actual passive same passive' slots maps ih

/-- Staged traces compose. -/
theorem append {flag : Retention.StoreFlag} {p : Retention E D} {q : Retention E' D'} {r : Retention E'' D''}
    {is js is' js' : List Instruction} (h : StagedTrace Cond p q is js) (g : StagedTrace Cond q r is' js') :
    StagedTrace Cond p r (is ++ is') (js ++ js') := by
  induction h with
  | nil => exact g
  | cons actual passive record staged _ ih => exact .cons actual passive record staged (ih g)
  | selected actual passive same passive' slots maps _ ih =>
    exact .selected actual passive same passive' slots maps (ih g)

end Retention.StagedTrace

/-- A trace of corrections and zero sections is staged. -/
theorem Retention.Trace.toStaged [flag : Retention.StoreFlag] {Cond : Bool → Prop} {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {is js : List Instruction} (h : p.Trace r is js)
    (none : ∀ i ∈ is, ¬ i.Staged) : p.StagedTrace Cond r is js := by
  induction h with
  | nil p => exact .nil p
  | cons actual passive record _ ih =>
    exact .cons actual passive record (fun hi => absurd hi (none _ (by simp)))
      (ih fun i hi => none i (by simp [hi]))
  | selected actual passive same passive' slots maps _ ih =>
    exact .selected actual passive same passive' slots maps (ih none)

/-- A trace whose first running comparison is at its stage, followed by
corrections and zero sections only, is staged. -/
theorem Retention.Trace.stagedHead {flag : Retention.StoreFlag} {Cond : Bool → Prop} {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {i : Instruction} {is js : List Instruction} (h : p.Trace r (i :: is) js)
    (head : p.StagedAt Cond) (none : ∀ i' ∈ is, ¬ i'.Staged) : p.StagedTrace Cond r (i :: is) js := by
  cases h with
  | cons actual passive record rest => exact .cons actual passive record (fun _ => head) (rest.toStaged none)
  | selected actual passive same passive' slots maps rest =>
    refine .selected actual passive same passive' slots maps (rest.toStaged ?_)
    intro i' hi'
    rcases List.mem_cons.mp hi' with rfl | hi'
    · exact fun h => h
    · exact none i' hi'

variable {E E' D J : Endpoint source}

/-- The named advance which records the replayed operations with the stage of
each running comparison. -/
def Retention.StagedAdvance [flag : Retention.StoreFlag] (p : Retention E D) (E' J : Endpoint source) (sub track : ℕ → ℕ)
    (Cond : Bool → Prop) (is : List Instruction) : Prop :=
  Reached source fun V => ∃ (out : Retention E' V) (w : ℕ → ℕ),
    out.sameInsertion p ∧ out.NamedReplayData J (sub ∘ w) (track ∘ w) ∧
    (∃ h : D.Earlier V, D.indexAt V h = w) ∧ (p.ExtraStoresWidths → out.ExtraStoresWidths) ∧
    (∀ past : E.Earlier E', p.ClosesTo out (E.indexAt E' past ∘ sub) (sub ∘ w)) ∧
    ∃ js, p.StagedTrace Cond out is js

/-- Replay one actual instruction other than a correction, recording the
replayed operation and the stage of the running comparison. -/
theorem ActualStep.replay_named_staged [flag : Retention.StoreFlag] {i : Instruction} (step : ActualStep E E' i) (noAdjust : i ≠ .adjust)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (past : E.Earlier E') (p : Retention E D) {u v w : ℕ → ℕ} (cofinal : StrictMono (v ∘ w))
    (data : p.NamedReplayData J (E.indexAt E' past ∘ (v ∘ w)) (u ∘ w)) {Cond : Bool → Prop}
    (closed : ∀ strict, Cond strict → ∃ s, p.ClosedThrough s strict) :
    p.StagedAdvance E' J (v ∘ w) (u ∘ w) Cond [i] := by
  apply Reached.elim (step.replay_named_traced noAdjust calculus arrays past p cofinal data)
  rintro V ⟨out, w', same, dataOut, time, widths, closedOut, js, trace⟩
  exact V.reached _ ⟨out, w', same, dataOut, time, widths, closedOut, js,
    trace.stagedHead ⟨⟨_, data.stage⟩, data.room, closed⟩ (by simp)⟩

/-- Replay a selection followed by a correction as one selection and one
correction, recording the stage of the running comparison before the
selection. -/
theorem ActualStep.replay_select_adjust_staged [flag : Retention.StoreFlag] {E₁ E₂ : Endpoint source} {i₁ i₂ : Instruction}
    (step₁ : ActualStep E E₁ i₁) (step₂ : ActualStep E₁ E₂ i₂) (h₁ : i₁ = .select) (h₂ : i₂ = .adjust)
    (past : E.Earlier E₂) (p : Retention E D) {u v w : ℕ → ℕ} (cofinal : StrictMono (v ∘ w))
    (data : p.NamedReplayData J (E.indexAt E₂ past ∘ (v ∘ w)) (u ∘ w))
    (slice : D.FirstSlice) {Cond : Bool → Prop}
    (closed : ∀ strict, Cond strict → ∃ s, p.ClosedThrough s strict) :
    p.StagedAdvance E₂ J (v ∘ w) (u ∘ w) Cond [i₁,i₂] := by
  apply Reached.elim (step₁.replay_select_adjust step₂ h₁ h₂ past p cofinal data slice)
  rintro V ⟨out, w', same, dataOut, time, widths, closedOut, js, trace⟩
  refine V.reached _ ⟨out, w', same, dataOut, time, widths, closedOut, js,
    trace.stagedHead ⟨⟨_, data.stage⟩, data.room, closed⟩ ?_⟩
  intro i hi
  rw [List.mem_singleton] at hi
  rw [hi, h₂]
  exact fun h => h

namespace Endpoint.Earlier

variable {I : Endpoint source}

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- From a specified reached comparison whose chart has a refined first
chart, replay a continuation whose corrections follow selections,
operation by operation, recording the stage of each running comparison. -/
theorem replay_paired_suffix_staged [flag : Retention.StoreFlag] (past : I.Earlier E) (p : Retention I D)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {u v : ℕ → ℕ} (hv : StrictMono v) (slice : D.FirstSlice)
    (paired : Instruction.SelectsBeforeCorrections (E.instructions.drop I.path.length))
    (data : p.NamedReplayData J (I.indexAt E past ∘ v) u) :
    p.StagedAdvance E J v u (fun strict => p.ClosedThrough (I.indexAt E past ∘ v) strict)
      (E.instructions.drop I.path.length) := by
  let Claims (V : Endpoint source) :=
    ∀ (atV : I.Earlier V) (v : ℕ → ℕ), StrictMono v → p.NamedReplayData J (I.indexAt V atV ∘ v) u →
      p.StagedAdvance V J v u (fun strict => p.ClosedThrough (I.indexAt V atV ∘ v) strict)
        (V.instructions.drop I.path.length)
  have begin : Claims I := by
    intro h r _ known
    have same : I.indexAt I h = id := Endpoint.indexAt_refl h
    rw [same,Function.id_comp] at known
    have none : I.instructions.drop I.path.length = [] :=
      List.drop_of_length_le (by simp [Endpoint.instructions])
    exact D.reached _ ⟨p,id,⟨HEq.rfl,HEq.rfl,known.passive,rfl⟩,known,
      ⟨Or.inl rfl,Endpoint.indexAt_refl _⟩,id,
      fun past => ⟨fun _ closed => by rw [Endpoint.indexAt_refl past,Function.id_comp] at closed; exact closed,
        fun _ closed => by rw [Endpoint.indexAt_refl past,Function.id_comp] at closed; exact closed⟩,
      [],by rw [none]; exact .nil p⟩
  have lenOf {U : Endpoint source} (atU : I.Earlier U) : I.path.length ≤ U.instructions.length := by
    rcases atU with eq | ⟨r,hr,eq⟩
    · subst eq
      simp [Endpoint.instructions]
    · subst eq
      simpa [Endpoint.instructions] using (U.ordered.length_before hr).le
  have advance {U V : Endpoint source} {i : Instruction} (atU : I.Earlier U) (next : U.Earlier V)
      (step : ActualStep U V i) (noAdj : i ≠ .adjust) (previous : Claims U) : Claims V := by
    intro atV r hr known
    have cond : ∀ strict, p.ClosedThrough (I.indexAt V atV ∘ r) strict →
        p.ClosedThrough (I.indexAt U atU ∘ (U.indexAt V next ∘ r)) strict := by
      intro strict h
      rw [show atV = atU.trans next from Subsingleton.elim _ _,Endpoint.indexAt_trans atU next] at h
      exact h
    rw [show atV = atU.trans next from Subsingleton.elim _ _] at known
    let tick := U.indexAt V next
    have hTick : StrictMono tick := Endpoint.indexAt_strictMono next
    have earlier : p.NamedReplayData J (I.indexAt U atU ∘ (tick ∘ r)) u := by
      have reference := Endpoint.indexAt_trans atU next
      rw [reference] at known
      exact known
    apply Reached.elim (previous atU (tick ∘ r) (hTick.comp hr) earlier)
    rintro W ⟨q,a,sameQ,dataQ,⟨front,time⟩,widthsQ,closedQ,js₁,trace₁⟩
    have hA : StrictMono a := time ▸ Endpoint.indexAt_strictMono front
    apply Reached.elim (step.replay_named_staged noAdj calculus arrays next q (hr.comp hA) dataQ
      (Cond := fun strict => p.ClosedThrough (I.indexAt V atV ∘ r) strict)
      (fun strict h => ⟨_, (closedQ atU).1 strict (cond strict h)⟩))
    rintro Z ⟨out,c,sameOut,dataOut,⟨tail,endTime⟩,widthsOut,closedOut,js₂,trace₂⟩
    have closure : ∀ past : I.Earlier V, p.ClosesTo out (I.indexAt V past ∘ r) (r ∘ (a ∘ c)) := by
      intro past
      rw [show past = atU.trans next from Subsingleton.elim _ _,Endpoint.indexAt_trans atU next]
      exact ⟨fun strict h => (closedOut next).1 strict ((closedQ atU).1 strict h),
        fun strict h => (closedOut next).2 strict ((closedQ atU).2 strict h)⟩
    have both : D.indexAt Z (front.trans tail) = a ∘ c := by
      rw [Endpoint.indexAt_trans front tail,time,endTime]
    have drop : V.instructions.drop I.path.length = U.instructions.drop I.path.length ++ [i] := by
      rw [step.instructions,List.drop_append_of_le_length (lenOf atU)]
    exact Z.reached _ ⟨out,a ∘ c,Retention.sameInsertion_trans sameOut sameQ,dataOut,⟨front.trans tail,both⟩,
      widthsOut ∘ widthsQ,closure,js₁ ++ js₂,by rw [drop]; exact (trace₁.mono cond).append trace₂⟩
  have advance₂ {U U₁ V : Endpoint source} (atU : I.Earlier U) (next₁ : U.Earlier U₁) (next₂ : U₁.Earlier V)
      (first : ActualStep U U₁ .select) (second : ActualStep U₁ V .adjust) (previous : Claims U) :
      Claims V := by
    intro atV r hr known
    let next := next₁.trans next₂
    have cond : ∀ strict, p.ClosedThrough (I.indexAt V atV ∘ r) strict →
        p.ClosedThrough (I.indexAt U atU ∘ (U.indexAt V next ∘ r)) strict := by
      intro strict h
      rw [show atV = atU.trans next from Subsingleton.elim _ _,Endpoint.indexAt_trans atU next] at h
      exact h
    rw [show atV = atU.trans next from Subsingleton.elim _ _] at known
    let tick := U.indexAt V next
    have hTick : StrictMono tick := Endpoint.indexAt_strictMono next
    have earlier : p.NamedReplayData J (I.indexAt U atU ∘ (tick ∘ r)) u := by
      have reference := Endpoint.indexAt_trans atU next
      rw [reference] at known
      exact known
    apply Reached.elim (previous atU (tick ∘ r) (hTick.comp hr) earlier)
    rintro W ⟨q,a,sameQ,dataQ,⟨front,time⟩,widthsQ,closedQ,js₁,trace₁⟩
    have hA : StrictMono a := time ▸ Endpoint.indexAt_strictMono front
    have sliceQ : W.FirstSlice := slice.of_first_eq front.first_eq
    apply Reached.elim (first.replay_select_adjust_staged second rfl rfl next q (hr.comp hA) dataQ sliceQ
      (Cond := fun strict => p.ClosedThrough (I.indexAt V atV ∘ r) strict)
      (fun strict h => ⟨_, (closedQ atU).1 strict (cond strict h)⟩))
    rintro Z ⟨out,c,sameOut,dataOut,⟨tail,endTime⟩,widthsOut,closedOut,js₂,trace₂⟩
    have closure : ∀ past : I.Earlier V, p.ClosesTo out (I.indexAt V past ∘ r) (r ∘ (a ∘ c)) := by
      intro past
      rw [show past = atU.trans next from Subsingleton.elim _ _,Endpoint.indexAt_trans atU next]
      exact ⟨fun strict h => (closedOut next).1 strict ((closedQ atU).1 strict h),
        fun strict h => (closedOut next).2 strict ((closedQ atU).2 strict h)⟩
    have both : D.indexAt Z (front.trans tail) = a ∘ c := by
      rw [Endpoint.indexAt_trans front tail,time,endTime]
    have drop : V.instructions.drop I.path.length =
        U.instructions.drop I.path.length ++ [.select,.adjust] := by
      rw [second.instructions,first.instructions,List.append_assoc,
        List.drop_append_of_le_length (lenOf atU)] <;> rfl
    exact Z.reached _ ⟨out,a ∘ c,Retention.sameInsertion_trans sameOut sameQ,dataOut,⟨front.trans tail,both⟩,
      widthsOut ∘ widthsQ,closure,js₁ ++ js₂,by rw [drop]; exact (trace₁.mono cond).append trace₂⟩
  have le : I.path.length ≤ E.path.length := by
    rcases past with rfl | ⟨p,hp,rfl⟩
    · rfl
    · exact (E.ordered.length_before hp).le
  have path : ∀ j, I.path.length + j ≤ E.path.length →
      (E.instructions.drop I.path.length)[j]? ≠ some .adjust → Claims (E.atStep (I.path.length+j)) := by
    intro j
    refine Nat.strong_induction_on j ?_
    intro j ih hj notAdj
    rcases j with _ | j
    · have eq : E.atStep (I.path.length+0) = I := past.atStep_length
      rw [eq]
      exact begin
    have bound : I.path.length+j < E.path.length := by omega
    have size : I.path.length+j < E.instructions.length := by
      simpa [Endpoint.instructions] using bound
    let i := E.instructions[I.path.length+j]'size
    have read : E.instructions[I.path.length+j]? = some i := List.getElem?_eq_getElem size
    have readRest : (E.instructions.drop I.path.length)[j]? = some i := by
      rw [List.getElem?_drop]
      exact read
    have real := E.each_actual (I.path.length+j) i read
    have next := E.atStep_mono (Nat.le_succ (I.path.length+j)) hj
    by_cases hi : i = .adjust
    · obtain ⟨j',rfl,sel⟩ := paired j (hi ▸ readRest)
      have readSel : E.instructions[I.path.length+j']? = some .select := by
        rw [List.getElem?_drop] at sel
        exact sel
      have first := E.each_actual (I.path.length+j') .select readSel
      have next₁ := E.atStep_mono (Nat.le_succ (I.path.length+j')) (by omega)
      have atU : I.Earlier (E.atStep (I.path.length+j')) :=
        past.atStep_after (by simp [Endpoint.instructions]) (by omega)
      have notAdj' : (E.instructions.drop I.path.length)[j']? ≠ some .adjust := by
        rw [sel]
        intro h
        cases h
      exact advance₂ atU next₁ next first (hi ▸ real) (ih j' (by omega) (by omega) notAdj')
    · have atU : I.Earlier (E.atStep (I.path.length+j)) :=
        past.atStep_after (by simp [Endpoint.instructions]) bound.le
      have notAdj' : (E.instructions.drop I.path.length)[j]? ≠ some .adjust := by
        rw [readRest]
        intro h
        exact hi (Option.some.inj h)
      exact advance atU next real hi (ih j (by omega) bound.le notAdj')
  have none : (E.instructions.drop I.path.length)[E.path.length - I.path.length]? = none :=
    List.getElem?_eq_none (by simp only [List.length_drop,Endpoint.instructions,List.length_map]; omega)
  have full := path (E.path.length - I.path.length) (by omega) (by rw [none]; intro h; cases h)
  have atEnd : E.atStep (I.path.length+(E.path.length - I.path.length)) = E := by
    rw [Nat.add_sub_of_le le,E.atStep_length]
  rw [atEnd] at full
  exact full past v hv data

end Endpoint.Earlier

set_option backward.isDefEq.respectTransparency false in
/-- An admitted chart replays a continuation whose corrections follow
selections as an admitted chart, operation by operation, with the stage of
each running comparison: `Retention.Admitted.replay_paired` with a staged
trace. -/
theorem Retention.Admitted.replay_paired_staged [flag : Retention.StoreFlag] {I E D : Endpoint source} (past : I.Earlier E)
    {p : Retention I D} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Admitted (I.indexAt E past ∘ v))
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (paired : Instruction.SelectsBeforeCorrections (E.instructions.drop I.path.length)) :
    Reached source fun V => ∃ (out : Retention E V) (w : ℕ → ℕ),
      StrictMono w ∧ out.Admitted (v ∘ w) ∧ out.sameInsertion p ∧ out.KeepsAddedAt D w ∧
      (∃ g : D.Earlier V, D.indexAt V g = w) ∧
      p.ClosesTo out (I.indexAt E past ∘ v) (v ∘ w) ∧
      ∃ js, p.StagedTrace (fun strict => p.ClosedThrough (I.indexAt E past ∘ v) strict) out
        (E.instructions.drop I.path.length) js := by
  have data : p.NamedReplayData D (I.indexAt E past ∘ v) id :=
    ⟨h.passive,h.stage,h.room,h.background,h.steps,h.hits,p.keepsAdded_self,h.cuts⟩
  apply Reached.elim (past.replay_paired_suffix_staged p calculus arrays hv h.slice paired data)
  rintro V ⟨out,w,same,dataOut,⟨g,time⟩,widths,closedOut,js,trace⟩
  have hw : StrictMono w := time ▸ Endpoint.indexAt_strictMono g
  exact V.reached _ ⟨out,w,hw,
    ⟨⟨dataOut.passive,dataOut.stage,dataOut.room,dataOut.background,dataOut.steps,dataOut.hits,
      Retention.primitive_transport past.first_eq g.first_eq same h.primitive⟩,
      widths h.widths,dataOut.cuts,h.slice.of_first_eq g.first_eq⟩,same,dataOut.added,⟨g,time⟩,
      closedOut past,js,trace⟩

#print axioms Retention.StagedTrace.toTrace
#print axioms Retention.StagedTrace.append
#print axioms Retention.Trace.stagedHead
#print axioms Endpoint.Earlier.replay_paired_suffix_staged
#print axioms Retention.Admitted.replay_paired_staged

end Hilbert16.CleanRoom
