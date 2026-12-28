import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.PlanRealization
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.ReplayNamedSection
import Hilbert16.CleanRoom.Tools.ReplayNamedSelection
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestPassiveShape
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
/-! # Selections after the last restriction survive the named replay

The named replay of a selection is one selection, and the named replay of a
restriction ends with a restriction. So a calculation whose operations after
its last restriction are selections replays to a chart of the same kind.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–245,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The operations end with a restriction followed only by selections. -/
def Instruction.SelectTail (L : List Instruction) : Prop :=
  ∃ (K rest : List Instruction) (l : ℕ), L = K ++ [.restrict l] ++ rest ∧ ∀ i ∈ rest, i = .select

namespace Instruction.SelectTail

theorem restrict (K : List Instruction) (l : ℕ) : SelectTail (K ++ [.restrict l]) :=
  ⟨K, [], l, by simp, by simp⟩

theorem not_nil : ¬ SelectTail [] := by
  rintro ⟨K, rest, l, eq, _⟩
  simp at eq

theorem append_select {L : List Instruction} (h : SelectTail L) : SelectTail (L ++ [.select]) := by
  obtain ⟨K, rest, l, rfl, only⟩ := h
  refine ⟨K, rest ++ [.select], l, by simp, fun i hi => ?_⟩
  rcases List.mem_append.mp hi with h | h
  · exact only i h
  · exact List.mem_singleton.mp h

private theorem split_last (rest : List Instruction) :
    rest = [] ∨ ∃ (rest' : List Instruction) (y : Instruction), rest = rest' ++ [y] := by
  cases hr : rest.reverse with
  | nil => exact .inl (List.reverse_eq_nil_iff.mp hr)
  | cons y ys =>
    refine .inr ⟨ys.reverse, y, ?_⟩
    rw [← List.reverse_reverse rest, hr, List.reverse_cons]

theorem of_append_select {L : List Instruction} (h : SelectTail (L ++ [.select])) : SelectTail L := by
  obtain ⟨K, rest, l, eq, only⟩ := h
  rcases split_last rest with rfl | ⟨rest', y, rfl⟩
  · rw [List.append_nil] at eq
    have last := (List.append_inj' eq rfl).2
    simp at last
  · have split := List.append_inj' (eq.trans (List.append_assoc _ _ _).symm) rfl
    exact ⟨K, rest', l, split.1, fun i hi => only i (List.mem_append_left _ hi)⟩

theorem last {L : List Instruction} {x : Instruction} (h : SelectTail (L ++ [x])) :
    x = .select ∨ ∃ l, x = .restrict l := by
  obtain ⟨K, rest, l, eq, only⟩ := h
  rcases split_last rest with rfl | ⟨rest', y, rfl⟩
  · rw [List.append_nil] at eq
    have last := (List.append_inj' eq rfl).2
    exact .inr ⟨l, by simpa using last⟩
  · have split := List.append_inj' (eq.trans (List.append_assoc _ _ _).symm) rfl
    have hy : x = y := by simpa using split.2
    exact .inl (hy ▸ only y (by simp))

end Instruction.SelectTail

variable {E E' D J : Endpoint source}

/-- The next comparison of `ClosedAdvance`, together with the passage of a
tail of selections after the last restriction across the replayed operation. -/
def Retention.ClosedAdvanceTail (p : Retention E D) (E' J : Endpoint source) (old sub track : ℕ → ℕ)
    (i : Instruction) : Prop :=
  Reached source fun V => (∃ (out : Retention E' V) (w : ℕ → ℕ),
    out.sameInsertion p ∧ out.NamedReplayData J (sub ∘ w) (track ∘ w) ∧
    (∃ h : D.Earlier V, D.indexAt V h = w) ∧
    p.ClosesTo out old (sub ∘ w)) ∧
    ∀ L : List Instruction, Instruction.SelectTail (L ++ [i]) →
      (Instruction.SelectTail L → Instruction.SelectTail D.instructions) → Instruction.SelectTail V.instructions

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay one actual instruction as in `ActualStep.replay_named_closed`; a
selection is replayed by one selection and a restriction by a chart which ends
with a restriction. -/
theorem ActualStep.replay_named_closed_tail {i : Instruction} (step : ActualStep E E' i)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (past : E.Earlier E') (p : Retention E D) {u v w : ℕ → ℕ} (cofinal : StrictMono (v ∘ w))
    (data : p.NamedReplayData J (E.indexAt E' past ∘ (v ∘ w)) (u ∘ w))
    (first : D.first = J) (g : Retention E'.first J) (inserted : p.sameInsertion g)
    (corrected : FloorPlan.correctedAt (V := E') g v u) :
    p.ClosedAdvanceTail E' J (E.indexAt E' past ∘ (v ∘ w)) (v ∘ w) (u ∘ w) i := by
  have base := step.replay_named_closed calculus arrays past p cofinal data first g inserted corrected
  have vac : i ≠ .select → (∀ l, i ≠ .restrict l) →
      p.ClosedAdvanceTail E' J (E.indexAt E' past ∘ (v ∘ w)) (v ∘ w) (u ∘ w) i := by
    intro hs hr
    apply Reached.elim base
    intro V hV
    refine V.reached _ ⟨hV, fun L h _ => ?_⟩
    rcases h.last with e | ⟨l, e⟩
    · exact (hs e).elim
    · exact (hr l e).elim
  cases step
  case absorb f adm ok pos can =>
    exact vac (fun e => by cases e) (fun _ e => by cases e)
  case solve Tag M K l q d G c u Y B H idx reg ok s hs along =>
    exact vac (fun e => by cases e) (fun _ e => by cases e)
  case narrow O S cut points =>
    exact vac (fun e => by cases e) (fun _ e => by cases e)
  case adjust offset small fixed ok =>
    exact vac (fun e => by cases e) (fun _ e => by cases e)
  case select s hs =>
    have tick : E.indexAt (E.selectAnchors s hs) past = s := E.history.subsequence_indexAt s hs past
    rw [tick] at data ⊢
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    obtain ⟨ins,pass',same',room',bg',steps',hits',added',cuts',closed',prior⟩ :=
      Retention.replay_named_selection (p := p) hs strictMono_id cofinal (fun _ => rfl) same pass steps room
        bg hits added cuts
    refine (D.selectAnchors id strictMono_id).reached _
      ⟨⟨p.selectAnchors hs strictMono_id,id,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,closed'⟩,
        fun L h ih => ?_⟩
    have list : (D.selectAnchors id strictMono_id).instructions = D.instructions ++ [.select] :=
      D.history.subsequence_instructions id strictMono_id
    rw [list]
    exact (ih (Instruction.SelectTail.of_append_select h)).append_select
  case move l c M ok points =>
    have tick : E.indexAt (E.afterMove M ok points) past = id := E.history.move_indexAt M ok points past
    rw [tick,Function.id_comp] at data vac ⊢
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    rcases E with ⟨TE,ME,KE,NE,dE,FE,cE,YE,BE,HE⟩
    cases M with
    | affine b₁ c₁ L =>
      exact vac (fun e => by cases e) (fun _ e => by cases e)
    | passive b₁ r z hz =>
      exact vac (fun e => by cases e) (fun _ e => by cases e)
    | «section» a =>
      obtain ⟨TD,MD,KD,ND,dD,FD,YD,BD,HD,rfl⟩ := Retention.zero_section_shape HE D p pass
      apply Reached.elim (Retention.replay_named_section calculus HE HD p ok points same pass steps room bg hits
        added cuts)
      rintro V ⟨_,q,z,hz,ins,_,pass',same',room',bg',steps',hits',added',cuts',closed',prior,_,_,okN,ptsN,eqV⟩
      refine V.reached _ ⟨⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,closed'⟩,
        fun _ _ _ => ?_⟩
      rw [← eqV, StageHistory.move_instructions]
      exact Instruction.SelectTail.restrict _ _

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The replay of the whole continuation as in
`Endpoint.Earlier.replay_named_suffix_closed`, which also carries a tail of
selections after the last restriction of the continuation. -/
theorem Endpoint.Earlier.replay_named_suffix_tail {I : Endpoint source} (past : I.Earlier E)
    (p : Retention I D)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {u v : ℕ → ℕ} (hv : StrictMono v) (first : D.first = J)
    (data : p.NamedReplayData J (I.indexAt E past ∘ v) u)
    (g : Retention E.first J) (inserted : p.sameInsertion g)
    (corrected : FloorPlan.correctedAt (V := E) g v u) :
    Reached source fun V => (∃ (out : Retention E V) (w : ℕ → ℕ),
      out.sameInsertion p ∧ out.NamedReplayData J (v ∘ w) (u ∘ w) ∧
      (∃ h : D.Earlier V, D.indexAt V h = w) ∧
      p.ClosesTo out (I.indexAt E past ∘ v) (v ∘ w)) ∧
      (Instruction.SelectTail (E.instructions.drop I.path.length) → Instruction.SelectTail V.instructions) := by
  let Claims (V : Endpoint source) :=
    ∀ (atV : I.Earlier V) (v : ℕ → ℕ), StrictMono v → p.NamedReplayData J (I.indexAt V atV ∘ v) u →
      ∀ (g : Retention V.first J), p.sameInsertion g → FloorPlan.correctedAt (V := V) g v u →
        Reached source fun W => (∃ (out : Retention V W) (w : ℕ → ℕ),
          out.sameInsertion p ∧ out.NamedReplayData J (v ∘ w) (u ∘ w) ∧
          (∃ h : D.Earlier W, D.indexAt W h = w) ∧
          p.ClosesTo out (I.indexAt V atV ∘ v) (v ∘ w)) ∧
          (Instruction.SelectTail (V.instructions.drop I.path.length) → Instruction.SelectTail W.instructions)
  have begin : Claims I := by
    intro h r _ known _ _ _
    have same : I.indexAt I h = id := Endpoint.indexAt_refl h
    rw [same,Function.id_comp] at known ⊢
    refine D.reached _ ⟨⟨p,id,⟨HEq.rfl,HEq.rfl,known.passive,rfl⟩,known,
      ⟨Or.inl rfl,Endpoint.indexAt_refl _⟩,fun _ c => c,fun _ c => c⟩,fun h => ?_⟩
    rw [List.drop_eq_nil_of_le (by simp [Endpoint.instructions])] at h
    exact (Instruction.SelectTail.not_nil h).elim
  have advance {U V : Endpoint source} {i : Instruction} (atU : I.Earlier U) (next : U.Earlier V)
      (step : ActualStep U V i) (list : V.instructions = U.instructions ++ [i])
      (len : I.path.length ≤ U.path.length) (previous : Claims U) : Claims V := by
    intro atV r hr known g' place corrections
    rw [show atV = atU.trans next from Subsingleton.elim _ _] at known ⊢
    let tick := U.indexAt V next
    have hTick : StrictMono tick := Endpoint.indexAt_strictMono next
    let left : Retention U.first J := next.first_eq.symm ▸ g'
    have leftPlace := (Retention.sameInsertion_transport_first next.first_eq.symm g' p).mpr place
    have reference := Endpoint.indexAt_trans atU next
    have earlier : p.NamedReplayData J (I.indexAt U atU ∘ (tick ∘ r)) u := by
      rw [reference] at known
      exact known
    apply Reached.elim (previous atU (tick ∘ r) (hTick.comp hr) earlier left leftPlace
      (FloorPlan.correctedAt_prefix next g' corrections))
    rintro W ⟨⟨q,a,sameQ,dataQ,⟨front,time⟩,closedQ⟩,tailW⟩
    have hA : StrictMono a := time ▸ Endpoint.indexAt_strictMono front
    have firstQ : W.first = J := front.first_eq.symm.trans first
    have placeQ : q.sameInsertion g' := Retention.sameInsertion_trans sameQ place
    apply Reached.elim (step.replay_named_closed_tail calculus arrays next q (hr.comp hA) dataQ
      firstQ g' placeQ corrections)
    rintro Z ⟨⟨out,c,sameOut,dataOut,⟨tail,endTime⟩,closedOut⟩,tailZ⟩
    have both : D.indexAt Z (front.trans tail) = a ∘ c := by
      rw [Endpoint.indexAt_trans front tail,time,endTime]
    refine Z.reached _ ⟨⟨out,a ∘ c,Retention.sameInsertion_trans sameOut sameQ,dataOut,
      ⟨front.trans tail,both⟩,fun strict c₀ => closedOut.1 strict (closedQ.1 strict ?_),
      fun strict c₀ => closedOut.2 strict (closedQ.2 strict ?_)⟩,fun h => ?_⟩
    · rw [reference] at c₀
      exact c₀
    · rw [reference] at c₀
      exact c₀
    · have lenU : I.path.length ≤ U.instructions.length := by simpa [Endpoint.instructions] using len
      rw [list,List.drop_append_of_le_length lenU] at h
      exact tailZ _ h tailW
  have path : ∀ j (hj : I.path.length+j ≤ E.path.length),
      Claims (E.atStep (I.path.length+j)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have eq : E.atStep (I.path.length+0) = I := past.atStep_length
      rw [eq]
      exact begin
    | succ j ih =>
      intro hj
      have bound : I.path.length+j < E.path.length := by omega
      have size : I.path.length+j < E.instructions.length := by
        simpa [Endpoint.instructions] using bound
      let i := E.instructions[I.path.length+j]'size
      have read : E.instructions[I.path.length+j]? = some i := List.getElem?_eq_getElem size
      have real := E.each_actual (I.path.length+j) i read
      have next := E.atStep_mono (Nat.le_succ (I.path.length+j)) hj
      have atU : I.Earlier (E.atStep (I.path.length+j)) :=
        past.atStep_after (by simp [Endpoint.instructions]) bound.le
      have list : (E.atStep (I.path.length+(j+1))).instructions =
          (E.atStep (I.path.length+j)).instructions ++ [i] := by
        rw [E.atStep_instructions hj,E.atStep_instructions bound.le,← Nat.add_assoc,
          List.take_succ_eq_append_getElem size]
      have len : I.path.length ≤ (E.atStep (I.path.length+j)).path.length := by
        rw [E.atStep_path_length bound.le]
        omega
      exact advance atU next real list len (ih bound.le)
  let gap := E.path.length - I.path.length
  have le : I.path.length ≤ E.path.length := by
    rcases past with rfl | ⟨p,hp,rfl⟩
    · rfl
    · exact (E.ordered.length_before hp).le
  have size : I.path.length+gap = E.path.length := Nat.add_sub_of_le le
  have full := path gap size.le
  have atEnd : E.atStep (I.path.length+gap) = E := by rw [size,E.atStep_length]
  rw [atEnd] at full
  exact full past v hv data g inserted corrected

#print axioms Instruction.SelectTail.of_append_select
#print axioms Instruction.SelectTail.last
#print axioms ActualStep.replay_named_closed_tail
#print axioms Endpoint.Earlier.replay_named_suffix_tail

end Hilbert16.CleanRoom
