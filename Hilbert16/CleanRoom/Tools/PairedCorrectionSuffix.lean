import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedReplay
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.PairedCorrectionReplay
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # Replaying a continuation whose corrections follow selections

When every correction of a continuation follows a selection, the
continuation is replayed operation by operation: a selection followed by a
correction is replayed as one selection and one correction, every other
operation by one operation. The replayed operations form a trace, so the
replaying chart has one operation for each old operation. An admitted chart
replays such a continuation as an admitted chart. A closed start in pairing form stays closed.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–48,598–605,636–659,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source}

/-- Every correction of a list of operations follows a selection. -/
def Instruction.SelectsBeforeCorrections (is : List Instruction) : Prop :=
  ∀ j, is[j]? = some .adjust → ∃ j', j = j'+1 ∧ is[j']? = some .select

namespace Endpoint.Earlier

variable {I : Endpoint source}

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- From a specified reached comparison whose chart has a refined first
chart, replay a continuation whose corrections follow selections,
operation by operation. -/
theorem replay_paired_suffix [flag : Retention.StoreFlag] (past : I.Earlier E) (p : Retention I D)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {u v : ℕ → ℕ} (hv : StrictMono v) (slice : D.FirstSlice)
    (paired : Instruction.SelectsBeforeCorrections (E.instructions.drop I.path.length))
    (data : p.NamedReplayData J (I.indexAt E past ∘ v) u) :
    p.TracedAdvance E J v u (E.instructions.drop I.path.length) := by
  let Claims (V : Endpoint source) :=
    ∀ (atV : I.Earlier V) (v : ℕ → ℕ), StrictMono v → p.NamedReplayData J (I.indexAt V atV ∘ v) u →
      p.TracedAdvance V J v u (V.instructions.drop I.path.length)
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
    apply Reached.elim (step.replay_named_traced noAdj calculus arrays next q (hr.comp hA) dataQ)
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
      widthsOut ∘ widthsQ,closure,js₁ ++ js₂,by rw [drop]; exact trace₁.append trace₂⟩
  have advance₂ {U U₁ V : Endpoint source} (atU : I.Earlier U) (next₁ : U.Earlier U₁) (next₂ : U₁.Earlier V)
      (first : ActualStep U U₁ .select) (second : ActualStep U₁ V .adjust) (previous : Claims U) :
      Claims V := by
    intro atV r hr known
    let next := next₁.trans next₂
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
    apply Reached.elim (first.replay_select_adjust second rfl rfl next q (hr.comp hA) dataQ sliceQ)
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
      widthsOut ∘ widthsQ,closure,js₁ ++ js₂,by rw [drop]; exact trace₁.append trace₂⟩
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

#print axioms replay_paired_suffix

end Endpoint.Earlier

set_option backward.isDefEq.respectTransparency false in
/-- An admitted chart replays a continuation whose corrections follow
selections as an admitted chart, operation by operation, on a further
cofinal selection of its anchors. Its added inputs keep their values. -/
theorem Retention.Admitted.replay_paired [flag : Retention.StoreFlag] {I E D : Endpoint source} (past : I.Earlier E)
    {p : Retention I D} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Admitted (I.indexAt E past ∘ v))
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (paired : Instruction.SelectsBeforeCorrections (E.instructions.drop I.path.length)) :
    Reached source fun V => ∃ (out : Retention E V) (w : ℕ → ℕ),
      StrictMono w ∧ out.Admitted (v ∘ w) ∧ out.sameInsertion p ∧ out.KeepsAddedAt D w ∧
      (∃ g : D.Earlier V, D.indexAt V g = w) ∧
      p.ClosesTo out (I.indexAt E past ∘ v) (v ∘ w) ∧
      ∃ js, p.Trace out (E.instructions.drop I.path.length) js := by
  have data : p.NamedReplayData D (I.indexAt E past ∘ v) id :=
    ⟨h.passive,h.stage,h.room,h.background,h.steps,h.hits,p.keepsAdded_self,h.cuts⟩
  apply Reached.elim (past.replay_paired_suffix p calculus arrays hv h.slice paired data)
  rintro V ⟨out,w,same,dataOut,⟨g,time⟩,widths,closedOut,js,trace⟩
  have hw : StrictMono w := time ▸ Endpoint.indexAt_strictMono g
  exact V.reached _ ⟨out,w,hw,
    ⟨⟨dataOut.passive,dataOut.stage,dataOut.room,dataOut.background,dataOut.steps,dataOut.hits,
      Retention.primitive_transport past.first_eq g.first_eq same h.primitive⟩,
      widths h.widths,dataOut.cuts,h.slice.of_first_eq g.first_eq⟩,same,dataOut.added,⟨g,time⟩,
      closedOut past,js,trace⟩

#print axioms Retention.Admitted.replay_paired

end Hilbert16.CleanRoom
