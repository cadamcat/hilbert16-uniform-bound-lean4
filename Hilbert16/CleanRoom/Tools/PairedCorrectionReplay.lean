import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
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
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.AdmittedReplay
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedStoreAdjust
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.ReplayDirectAdjustment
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
import Hilbert16.CleanRoom.Tools.SliceNamedReplay
import Hilbert16.CleanRoom.Transport
/-! # Replaying corrections one for one

A correction of a calculation follows a selection: the anchors are first
selected so that the corrected points form a regime, and then corrected.
The replay of such a pair is again one selection and one correction. The
replaying selection is chosen once the correction to follow is known: it
is the old selection read on the replaying chart, further restricted so
that the replayed corrected points form a regime. The correction is then
replayed without a further selection. Every other operation is replayed
by one operation. Hence a continuation in which every correction follows
a selection is replayed operation by operation, recorded as a trace.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–48,138–155,383–401,636–659,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E E' D J : Endpoint source}

/-- A move is neither a selection nor a correction. -/
theorem Move.instruction_ne_select {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    M.instruction ≠ .select := by
  cases M <;> intro h <;> cases h

/-- A move is not a correction. -/
theorem Move.instruction_ne_adjust {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    M.instruction ≠ .adjust := by
  cases M <;> intro h <;> cases h

/-- The named advance which records the replayed operations, keeps the
further stores of the replaying chart stores of widths, and keeps a closed
start in pairing form closed, in both forms. -/
def Retention.TracedAdvance [flag : Retention.StoreFlag] (p : Retention E D) (E' J : Endpoint source) (sub track : ℕ → ℕ)
    (is : List Instruction) : Prop :=
  Reached source fun V => ∃ (out : Retention E' V) (w : ℕ → ℕ),
    out.sameInsertion p ∧ out.NamedReplayData J (sub ∘ w) (track ∘ w) ∧
    (∃ h : D.Earlier V, D.indexAt V h = w) ∧ (p.ExtraStoresWidths → out.ExtraStoresWidths) ∧
    (∀ past : E.Earlier E', p.ClosesTo out (E.indexAt E' past ∘ sub) (sub ∘ w)) ∧
    ∃ js, p.Trace out is js

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem Retention.named_move_traced [flag : Retention.StoreFlag] (calculus : Packages.FormulaPacketClosure source)
    (p : Retention E D) {sub track : ℕ → ℕ}
    {l : ℕ} {c : Space l} (M : Move E.b c) (ok : (M.calculate E.slots).isSome)
    (points : RegimeAt (M.slots E.slots ok 0).core (M.sample E.k E.anchors.point))
    (data : p.NamedReplayData J sub track) :
    p.TracedAdvance (E.afterMove M ok points) J sub track [M.instruction] := by
  have tick : ∀ past : E.Earlier (E.afterMove M ok points), E.indexAt _ past = id :=
    fun past => E.history.move_indexAt M ok points past
  obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
  rcases E with ⟨TE,ME,KE,NE,dE,FE,cE,YE,BE,HE⟩
  cases M with
  | affine b₁ c₁ L =>
    apply Reached.elim (Retention.replay_named_affine (p := p) c₁ L ok same pass steps room bg hits added cuts)
    rintro V ⟨_,q,ins,⟨j,record⟩,pass',same',room',bg',steps',hits',added',cuts',closed',prior⟩
    exact V.reached _ ⟨q,id,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,
      record.extraStores (ActualStep.move _ _ ok points),
      fun past => ⟨fun strict h => closed'.1 strict (by rw [tick past,Function.id_comp] at h; exact h),
        fun strict h => closed'.2 strict (by rw [tick past,Function.id_comp] at h; exact h)⟩,
      [j],.single (ActualStep.move _ _ ok points) pass record⟩
  | passive b₁ r z hz =>
    apply Reached.elim (Retention.replay_named_passive (p := p) calculus r z hz ok points same pass steps room bg hits added cuts)
    rintro V ⟨_,q,ins,⟨j,record⟩,pass',same',room',bg',steps',hits',added',cuts',closed',prior⟩
    exact V.reached _ ⟨q,id,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,
      record.extraStores (ActualStep.move _ _ ok points),
      fun past => ⟨fun strict h => closed'.1 strict (by rw [tick past,Function.id_comp] at h; exact h),
        fun strict h => closed'.2 strict (by rw [tick past,Function.id_comp] at h; exact h)⟩,
      [j],.single (ActualStep.move _ _ ok points) pass record⟩
  | «section» a =>
    obtain ⟨TD,MD,KD,ND,dD,FD,YD,BD,HD,rfl⟩ := Retention.zero_section_shape HE D p pass
    apply Reached.elim (Retention.replay_named_section calculus HE HD p ok points same pass steps room bg hits added cuts)
    rintro V ⟨_,q,z,_,ins,⟨js,trace⟩,pass',same',room',bg',steps',hits',added',cuts',closed',prior,_,_⟩
    exact V.reached _ ⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,trace.extraStores,
      fun past => ⟨fun strict h => closed'.1 strict (by rw [tick past,Function.id_comp] at h; exact h),
        fun strict h => closed'.2 strict (by rw [tick past,Function.id_comp] at h; exact h)⟩,js,trace⟩

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay one actual instruction other than a correction, recording the
replayed operation. -/
theorem ActualStep.replay_named_traced [flag : Retention.StoreFlag] {i : Instruction} (step : ActualStep E E' i) (noAdjust : i ≠ .adjust)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (past : E.Earlier E') (p : Retention E D) {u v w : ℕ → ℕ} (cofinal : StrictMono (v ∘ w))
    (data : p.NamedReplayData J (E.indexAt E' past ∘ (v ∘ w)) (u ∘ w)) :
    p.TracedAdvance E' J (v ∘ w) (u ∘ w) [i] := by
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
    rintro V ⟨_,q,z,_,ins,⟨j,record⟩,pass',same',room',bg',steps',hits',added',cuts',closed',prior⟩
    exact V.reached _ ⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,
      record.extraStores (ActualStep.absorb E f adm ok pos can),
      fun past' => ⟨fun strict h => closed'.1 strict (by rw [show past' = past from Subsingleton.elim _ _,tick] at h; exact h),
        fun strict h => closed'.2 strict (by rw [show past' = past from Subsingleton.elim _ _,tick] at h; exact h)⟩,[j],
      .single (ActualStep.absorb E f adm ok pos can) pass record⟩
  case move l c M ok points =>
    have tick : E.indexAt (E.afterMove M ok points) past = id := E.history.move_indexAt M ok points past
    rw [tick,Function.id_comp] at data
    exact p.named_move_traced calculus M ok points data
  case solve Tag M K l q d G c u Y B H idx reg ok s hs along =>
    have tick := H.implicit_indexAt idx reg ok s hs along past
    rw [tick] at data
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    obtain ⟨TD,MD,KD,ND,dD,FD,cD,YD,BD,HD,rfl⟩ := Retention.square_shape H D p pass
    apply Reached.elim (Retention.replay_named_solve calculus arrays H HD p idx reg ok s hs along cofinal
      same pass room bg steps hits added cuts)
    rintro V ⟨_,q,z,_,ins,⟨j,record⟩,pass',same',room',bg',steps',hits',added',cuts',closed',prior⟩
    exact V.reached _ ⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,
      record.extraStores (ActualStep.solve H idx reg ok s hs along),
      fun past' => ⟨fun strict h => closed'.1 strict (by rw [show past' = past from Subsingleton.elim _ _,tick] at h; exact h),
        fun strict h => closed'.2 strict (by rw [show past' = past from Subsingleton.elim _ _,tick] at h; exact h)⟩,[j],
      .single (ActualStep.solve H idx reg ok s hs along) pass record⟩
  case narrow O S cut points =>
    have path : (E.narrowTo O S cut points).path = Position.append E E.path (.narrow O S) id id := by cases E; rfl
    have tick : E.indexAt (E.narrowTo O S cut points) past = id := (Endpoint.at_last_step path).choose_spec.2
    rw [tick,Function.id_comp] at data
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    apply Reached.elim (Retention.replay_named_narrow (p := p) cut points same pass steps room bg hits added cuts)
    rintro V ⟨_,q,ins,⟨j,record⟩,pass',same',room',bg',steps',hits',added',cuts',closed',prior⟩
    exact V.reached _ ⟨q,id,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,
      record.extraStores (ActualStep.narrow E O S cut points),
      fun past' => ⟨fun strict h => closed'.1 strict (by rw [show past' = past from Subsingleton.elim _ _,tick,Function.id_comp] at h; exact h),
        fun strict h => closed'.2 strict (by rw [show past' = past from Subsingleton.elim _ _,tick,Function.id_comp] at h; exact h)⟩,[j],
      .single (ActualStep.narrow E O S cut points) pass record⟩
  case select s hs =>
    have tick : E.indexAt (E.selectAnchors s hs) past = s := E.history.subsequence_indexAt s hs past
    rw [tick] at data
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    let V := D.selectAnchors id strictMono_id
    let out := p.selectAnchors hs strictMono_id
    obtain ⟨ins,pass',same',room',bg',steps',hits',added',cuts',closed',prior⟩ :=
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
      record.extraStores (ActualStep.select E s hs),
      fun past' => ⟨fun strict h => closed'.1 strict (by rw [show past' = past from Subsingleton.elim _ _,tick] at h; exact h),
        fun strict h => closed'.2 strict (by rw [show past' = past from Subsingleton.elim _ _,tick] at h; exact h)⟩,
      [.select],.single (ActualStep.select E s hs) pass record⟩
  case adjust offset small fixed ok =>
    exact (noAdjust rfl).elim

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay a selection followed by a correction as one selection and one
correction. The replaying selection is the old one read on the replaying
chart, further restricted so that the replayed corrected points form a
regime; the correction then needs no further selection. -/
theorem ActualStep.replay_select_adjust [flag : Retention.StoreFlag] {E₁ E₂ : Endpoint source} {i₁ i₂ : Instruction}
    (step₁ : ActualStep E E₁ i₁) (step₂ : ActualStep E₁ E₂ i₂) (h₁ : i₁ = .select) (h₂ : i₂ = .adjust)
    (past : E.Earlier E₂) (p : Retention E D) {u v w : ℕ → ℕ} (cofinal : StrictMono (v ∘ w))
    (data : p.NamedReplayData J (E.indexAt E₂ past ∘ (v ∘ w)) (u ∘ w))
    (slice : D.FirstSlice) : p.TracedAdvance E₂ J (v ∘ w) (u ∘ w) [i₁,i₂] := by
  cases step₂
  case adjust offset small fixed ok =>
    cases step₁
    case select s hs =>
      have path : ((E.selectAnchors s hs).adjustCoordinates offset small fixed ok).path = Position.append (E.selectAnchors s hs) (E.selectAnchors s hs).path .adjust id id := by
        cases E; rfl
      obtain ⟨h₂,map₂,time₂⟩ := Endpoint.at_last_step path
      have h₁ : E.Earlier (E.selectAnchors s hs) := E.history.subsequence_earlier s hs
      have tick : E.indexAt _ past = s := by
        have sel : E.indexAt (E.selectAnchors s hs) h₁ = s := E.history.subsequence_indexAt s hs h₁
        rw [show past = h₁.trans h₂ from Subsingleton.elim _ _,Endpoint.indexAt_trans h₁ h₂,time₂,sel,
          Function.comp_id]
      rw [tick] at data
      obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
      -- the old selection read on the replaying chart finds the selection of the correction
      obtain ⟨_,_,same₁,_,_,_,hits₁,_,cuts₁,_⟩ :=
        Retention.replay_named_selection (p := p) hs strictMono_id cofinal (fun _ => rfl) same pass steps room bg hits added cuts
      have slice₁ : (D.selectAnchors id strictMono_id).FirstSlice :=
        slice.of_first_eq (D.first_selectAnchors id strictMono_id).symm
      obtain ⟨z,hz,regime⟩ := Retention.exists_correction_regime_of_slice (p := p.selectAnchors hs strictMono_id)
        offset small fixed ok same₁ hits₁ cuts₁ slice₁
      -- the replaying selection, restricted by it
      let D₂ := D.selectAnchors z hz
      let q := p.selectAnchors hs hz
      obtain ⟨ins₂,pass₂,same₂,room₂,bg₂,steps₂,hits₂,added₂,cuts₂,closed₂,⟨g₂,time₂'⟩⟩ :=
        Retention.replay_named_selection (p := p) hs hz (cofinal.comp hz) (fun _ => rfl) same pass steps room bg hits added cuts
      have regime₂ : RegimeAt D₂.field.core (fun a =>
          D₂.anchors.point a + q.liftCorrection (offset (((v ∘ w) ∘ z) a))) := regime
      have selectAction : p.step .select .select := by
        right; right; right; right; right; right; left
        exact ⟨rfl,rfl⟩
      have selectRecord : p.StepRecord q .select .select :=
        Retention.StepRecord.of_slots selectAction (ActualStep.select D z hz) ins₂ pass₂ rfl (fun _ => rfl) (by
          intro o n
          have inE : E.inputAt (E.selectAnchors s hs) o = id := E.history.subsequence_inputAt s hs o
          have inD : D.inputAt D₂ n = id := D.history.subsequence_inputAt z hz n
          rw [inE,inD]
          exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun x => rfl)
      apply Reached.elim (Retention.replay_direct_adjustment (p := q) offset small fixed ok regime₂ same₂ pass₂
        steps₂ room₂ bg₂ hits₂ added₂ cuts₂)
      rintro V ⟨_,out,insO,slotsO,actO,mapsO,passO,sameO,roomO,bgO,stepsO,hitsO,addedO,cutsO,⟨gO,timeO⟩⟩
      have adjustAction : q.step .adjust .adjust := by simp [Retention.step]
      have adjustRecord : q.StepRecord out .adjust .adjust :=
        Retention.StepRecord.of_slots adjustAction actO insO passO rfl (fun x => slotsO _) mapsO
      refine V.reached _ ⟨out,z,Retention.sameInsertion_trans insO ins₂,
        ⟨passO,sameO,roomO,bgO,stepsO,hitsO,addedO,cutsO⟩,⟨g₂.trans gO,?_⟩,
        fun widths => adjustRecord.extraStores (ActualStep.adjust (E.selectAnchors s hs) offset small fixed ok)
          (selectRecord.extraStores (ActualStep.select E s hs) widths),
        fun past' => ⟨fun strict h => (closed₂.1 strict (by rw [show past' = past from Subsingleton.elim _ _,tick] at h; exact h)).adjust insO slotsO actO mapsO
            passO sameO roomO,
        fun strict h => (closed₂.2 strict (by rw [show past' = past from Subsingleton.elim _ _,tick] at h; exact h)).adjust insO slotsO actO mapsO
            passO sameO roomO⟩,
        [.select,.adjust],.cons (ActualStep.select E s hs) pass selectRecord
          (.single (ActualStep.adjust (E.selectAnchors s hs) offset small fixed ok) pass₂ adjustRecord)⟩
      rw [Endpoint.indexAt_trans g₂ gO,time₂',timeO,Function.comp_id]
    all_goals first | cases h₁ | exact (Move.instruction_ne_select _ h₁).elim
  all_goals first | cases h₂ | exact (Move.instruction_ne_adjust _ h₂).elim

#print axioms Move.instruction_ne_select
#print axioms Move.instruction_ne_adjust
#print axioms ActualStep.replay_named_traced
#print axioms ActualStep.replay_select_adjust

end Hilbert16.CleanRoom
