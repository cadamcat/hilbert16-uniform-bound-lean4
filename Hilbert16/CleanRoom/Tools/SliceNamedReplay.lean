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
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestAffineMove
import Hilbert16.CleanRoom.Calculus.RetestCorrectionLift
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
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
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedReplay
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.ReplayNamedAdjustment
import Hilbert16.CleanRoom.Tools.ReplayNamedAffine
import Hilbert16.CleanRoom.Tools.ReplayNamedNarrow
import Hilbert16.CleanRoom.Tools.ReplayNamedPassive
import Hilbert16.CleanRoom.Tools.ReplayNamedSection
import Hilbert16.CleanRoom.Tools.ReplayNamedSelection
import Hilbert16.CleanRoom.Tools.ReplayNamedSolve
import Hilbert16.CleanRoom.Tools.ReplayNamedStore
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestPassiveShape
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Tools.SliceCorrectionRegime
import Hilbert16.CleanRoom.Transport
/-! # Replaying a continuation with corrections on a refined realization

The named replay of a continuation, operation by operation, where a
correction is replayed by its own offsets. Its corrected points stay in the
real domain of the replaying chart because the explicit cuts of that chart
admit the old free room and its first chart is a refined start. A replayed
operation stores a name only at the position of the replayed old name, so
the further stores of the replaying chart stay stores of widths, and an
admitted chart replays the whole continuation as an admitted chart.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:598–605,636–659,654–656,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E E' D J : Endpoint source}

/-- The named advance which also keeps the further stores of the
replaying chart stores of widths. -/
def Retention.SlicedAdvance (p : Retention E D) (E' J : Endpoint source) (sub track : ℕ → ℕ) : Prop :=
  Reached source fun V => ∃ (out : Retention E' V) (w : ℕ → ℕ),
    out.sameInsertion p ∧ out.NamedReplayData J (sub ∘ w) (track ∘ w) ∧
    (∃ h : D.Earlier V, D.indexAt V h = w) ∧ (p.ExtraStoresWidths → out.ExtraStoresWidths)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem Retention.named_move_slice (calculus : Packages.FormulaPacketClosure source)
    (p : Retention E D) {sub track : ℕ → ℕ}
    {l : ℕ} {c : Space l} (M : Move E.b c) (ok : (M.calculate E.slots).isSome)
    (points : RegimeAt (M.slots E.slots ok 0).core (M.sample E.k E.anchors.point))
    (data : p.NamedReplayData J sub track) : p.SlicedAdvance (E.afterMove M ok points) J sub track := by
  obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
  rcases E with ⟨TE,ME,KE,NE,dE,FE,cE,YE,BE,HE⟩
  cases M with
  | affine b₁ c₁ L =>
    apply Reached.elim (Retention.replay_named_affine (p := p) c₁ L ok same pass steps room bg hits added cuts)
    rintro V ⟨_,q,ins,⟨_,record⟩,pass',same',room',bg',steps',hits',added',cuts',_,prior⟩
    exact V.reached _ ⟨q,id,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,
      record.extraStores (ActualStep.move _ _ ok points)⟩
  | passive b₁ r z hz =>
    apply Reached.elim (Retention.replay_named_passive (p := p) calculus r z hz ok points same pass steps room bg hits added cuts)
    rintro V ⟨_,q,ins,⟨_,record⟩,pass',same',room',bg',steps',hits',added',cuts',_,prior⟩
    exact V.reached _ ⟨q,id,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,
      record.extraStores (ActualStep.move _ _ ok points)⟩
  | «section» a =>
    obtain ⟨TD,MD,KD,ND,dD,FD,YD,BD,HD,rfl⟩ := Retention.zero_section_shape HE D p pass
    apply Reached.elim (Retention.replay_named_section calculus HE HD p ok points same pass steps room bg hits added cuts)
    rintro V ⟨_,q,z,_,ins,⟨_,trace⟩,pass',same',room',bg',steps',hits',added',cuts',_,prior,_,_⟩
    exact V.reached _ ⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,trace.extraStores⟩

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay one actual instruction, using its own index map to read
the matching before that instruction. A correction is replayed by its own
offsets: the corrected points stay in the real domain because the explicit
cuts admit the old free room and the first chart is a refined start. -/
theorem ActualStep.replay_named_of_slice {i : Instruction} (step : ActualStep E E' i)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (past : E.Earlier E') (p : Retention E D) {u v w : ℕ → ℕ} (cofinal : StrictMono (v ∘ w))
    (data : p.NamedReplayData J (E.indexAt E' past ∘ (v ∘ w)) (u ∘ w))
    (slice : D.FirstSlice) : p.SlicedAdvance E' J (v ∘ w) (u ∘ w) := by
  cases step
  case absorb f adm ok pos can =>
    let tail := (E.history.storeSegment f adm ok pos can).index
    have tick : E.indexAt (E.history.absorb f adm ok pos can).endpoint past = tail := by
      change E.history.endpoint.indexAt (E.history.absorb f adm ok pos can).endpoint past = tail
      simpa only [tail,E.history.storeSegment_index f adm ok pos can] using
        E.history.absorb_indexAt f adm ok pos can past
    rw [tick] at data
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    apply Reached.elim (Retention.replay_named_store (p := p) calculus f adm ok pos can cofinal same pass steps room bg hits added cuts)
    rintro V ⟨_,q,z,_,ins,⟨_,record⟩,pass',same',room',bg',steps',hits',added',cuts',_,prior⟩
    exact V.reached _ ⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,
      record.extraStores (ActualStep.absorb E f adm ok pos can)⟩
  case move l c M ok points =>
    have tick : E.indexAt (E.afterMove M ok points) past = id := E.history.move_indexAt M ok points past
    rw [tick,Function.id_comp] at data
    exact p.named_move_slice calculus M ok points data
  case solve Tag M K l q d G c u Y B H idx reg ok s hs along =>
    have tick := H.implicit_indexAt idx reg ok s hs along past
    rw [tick] at data
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    obtain ⟨TD,MD,KD,ND,dD,FD,cD,YD,BD,HD,rfl⟩ := Retention.square_shape H D p pass
    apply Reached.elim (Retention.replay_named_solve calculus arrays H HD p idx reg ok s hs along cofinal
      same pass room bg steps hits added cuts)
    rintro V ⟨_,q,z,_,ins,⟨_,record⟩,pass',same',room',bg',steps',hits',added',cuts',_,prior⟩
    exact V.reached _ ⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,
      record.extraStores (ActualStep.solve H idx reg ok s hs along)⟩
  case narrow O S cut points =>
    have path : (E.narrowTo O S cut points).path = Position.append E E.path (.narrow O S) id id := by cases E; rfl
    have tick : E.indexAt (E.narrowTo O S cut points) past = id := (Endpoint.at_last_step path).choose_spec.2
    rw [tick,Function.id_comp] at data
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    apply Reached.elim (Retention.replay_named_narrow (p := p) cut points same pass steps room bg hits added cuts)
    rintro V ⟨_,q,ins,⟨_,record⟩,pass',same',room',bg',steps',hits',added',cuts',_,prior⟩
    exact V.reached _ ⟨q,id,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,
      record.extraStores (ActualStep.narrow E O S cut points)⟩
  case select s hs =>
    have tick : E.indexAt (E.selectAnchors s hs) past = s := E.history.subsequence_indexAt s hs past
    rw [tick] at data
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    let V := D.selectAnchors id strictMono_id
    let out := p.selectAnchors hs strictMono_id
    obtain ⟨ins,pass',same',room',bg',steps',hits',added',cuts',_,prior⟩ :=
      Retention.replay_named_selection (p := p) hs strictMono_id cofinal (fun _ => rfl) same pass steps room bg hits added cuts
    have action : p.step .select .select := by
      right; right; right; right; right; right; left
      exact ⟨rfl,rfl⟩
    have record : p.StepRecord out .select .select :=
      Retention.StepRecord.of_slots action (ActualStep.select D id strictMono_id) ins pass' rfl (fun _ => rfl) (by
        intro o n
        have inE : E.inputAt (E.selectAnchors s hs) o = id := E.history.subsequence_inputAt s hs o
        have inD : D.inputAt V n = id := D.history.subsequence_inputAt id strictMono_id n
        rw [inE,inD]
        exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun x => rfl)
    exact V.reached _ ⟨out,id,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,
      record.extraStores (ActualStep.select E s hs)⟩
  case adjust offset small fixed ok =>
    have path : (E.adjustCoordinates offset small fixed ok).path = Position.append E E.path .adjust id id := by cases E; rfl
    have tick : E.indexAt (E.adjustCoordinates offset small fixed ok) past = id := (Endpoint.at_last_step path).choose_spec.2
    rw [tick,Function.id_comp] at data
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    obtain ⟨z,hz,regime⟩ := Retention.exists_correction_regime_of_slice (p := p) offset small fixed ok same hits cuts slice
    apply Reached.elim (Retention.replay_named_adjustment (p := p) offset small fixed ok hz regime same pass steps room bg hits added cuts)
    rintro V ⟨_,q,ins,names,⟨H,select,correct⟩,pass',same',room',bg',steps',hits',added',cuts',_,prior⟩
    refine V.reached _ ⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,?_⟩
    intro widths c hc d n' m' k' f hf fresh
    rcases correct.earlier.path_mem_of_step correct.instructions hc with ⟨c',mem,hb,hi⟩ | ⟨_,hi⟩
    · rcases select.earlier.path_mem_of_step select.instructions mem with ⟨c'',mem',hb',hi'⟩ | ⟨_,hi'⟩
      · apply Position.storesWidth_of_same (hb'.trans hb) (hi'.trans hi)
        refine widths c'' mem' f ((hi'.trans hi).trans hf) ?_
        rintro ⟨x,hx⟩
        exact fresh ⟨x,(names x).trans hx⟩
      · exact absurd ((hi'.symm.trans hi).trans hf) (by intro h; cases h)
    · exact absurd (hi.symm.trans hf) (by intro h; cases h)


#print axioms ActualStep.replay_named_of_slice

namespace Endpoint.Earlier

variable {I : Endpoint source}

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- From a specified reached comparison whose chart has a refined first
chart, replay the entire continuation in its actual order, corrections
included. -/
theorem replay_named_suffix_of_slice (past : I.Earlier E) (p : Retention I D)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {u v : ℕ → ℕ} (hv : StrictMono v) (slice : D.FirstSlice)
    (data : p.NamedReplayData J (I.indexAt E past ∘ v) u) : p.SlicedAdvance E J v u := by
  let Claims (V : Endpoint source) :=
    ∀ (atV : I.Earlier V) (v : ℕ → ℕ), StrictMono v → p.NamedReplayData J (I.indexAt V atV ∘ v) u →
      p.SlicedAdvance V J v u
  have begin : Claims I := by
    intro h r _ known
    have same : I.indexAt I h = id := Endpoint.indexAt_refl h
    rw [same,Function.id_comp] at known
    exact D.reached _ ⟨p,id,⟨HEq.rfl,HEq.rfl,known.passive,rfl⟩,known,
      ⟨Or.inl rfl,Endpoint.indexAt_refl _⟩,id⟩
  have advance {U V : Endpoint source} {i : Instruction} (atU : I.Earlier U) (next : U.Earlier V)
      (step : ActualStep U V i) (previous : Claims U) : Claims V := by
    intro atV r hr known
    rw [show atV = atU.trans next from Subsingleton.elim _ _] at known
    let tick := U.indexAt V next
    have hTick : StrictMono tick := Endpoint.indexAt_strictMono next
    have earlier : p.NamedReplayData J (I.indexAt U atU ∘ (tick ∘ r)) u := by
      have reference := Endpoint.indexAt_trans atU next
      rw [reference] at known
      exact known
    apply Reached.elim (previous atU (tick ∘ r) (hTick.comp hr) earlier)
    rintro W ⟨q,a,sameQ,dataQ,⟨front,time⟩,widthsQ⟩
    have hA : StrictMono a := time ▸ Endpoint.indexAt_strictMono front
    have sliceQ : W.FirstSlice := slice.of_first_eq front.first_eq
    apply Reached.elim (step.replay_named_of_slice calculus arrays next q (hr.comp hA) dataQ sliceQ)
    rintro Z ⟨out,c,sameOut,dataOut,⟨tail,endTime⟩,widthsOut⟩
    have both : D.indexAt Z (front.trans tail) = a ∘ c := by
      rw [Endpoint.indexAt_trans front tail,time,endTime]
    exact Z.reached _ ⟨out,a ∘ c,Retention.sameInsertion_trans sameOut sameQ,dataOut,⟨front.trans tail,both⟩,
      widthsOut ∘ widthsQ⟩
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
      exact advance atU next real (ih bound.le)
  let gap := E.path.length - I.path.length
  have le : I.path.length ≤ E.path.length := by
    rcases past with rfl | ⟨p,hp,rfl⟩
    · rfl
    · exact (E.ordered.length_before hp).le
  have size : I.path.length+gap = E.path.length := Nat.add_sub_of_le le
  have full := path gap size.le
  have atEnd : E.atStep (I.path.length+gap) = E := by rw [size,E.atStep_length]
  rw [atEnd] at full
  exact full past v hv data

#print axioms replay_named_suffix_of_slice

end Endpoint.Earlier

set_option backward.isDefEq.respectTransparency false in
/-- An admitted chart replays a continuation with its corrections as an
admitted chart, on a further cofinal selection of its anchors. Its added
inputs keep their values. -/
theorem Retention.Admitted.replay_corrected {I E D : Endpoint source} (past : I.Earlier E)
    {p : Retention I D} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Admitted (I.indexAt E past ∘ v))
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source) :
    Reached source fun V => ∃ (out : Retention E V) (w : ℕ → ℕ),
      StrictMono w ∧ out.Admitted (v ∘ w) ∧ out.sameInsertion p ∧ out.KeepsAddedAt D w ∧
      ∃ g : D.Earlier V, D.indexAt V g = w := by
  have data : p.NamedReplayData D (I.indexAt E past ∘ v) id :=
    ⟨h.passive,h.stage,h.room,h.background,h.steps,h.hits,p.keepsAdded_self,h.cuts⟩
  apply Reached.elim (past.replay_named_suffix_of_slice p calculus arrays hv h.slice data)
  rintro V ⟨out,w,same,dataOut,⟨g,time⟩,widths⟩
  have hw : StrictMono w := time ▸ Endpoint.indexAt_strictMono g
  exact V.reached _ ⟨out,w,hw,
    ⟨⟨dataOut.passive,dataOut.stage,dataOut.room,dataOut.background,dataOut.steps,dataOut.hits,
      Retention.primitive_transport past.first_eq g.first_eq same h.primitive⟩,
      widths h.widths,dataOut.cuts,h.slice.of_first_eq g.first_eq⟩,same,dataOut.added,⟨g,time⟩⟩

#print axioms Retention.Admitted.replay_corrected

end Hilbert16.CleanRoom
