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
import Hilbert16.CleanRoom.LiftInputs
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
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.ReplayFreeAffine
import Hilbert16.CleanRoom.Tools.ReplayFreeNarrow
import Hilbert16.CleanRoom.Tools.ReplayFreePassive
import Hilbert16.CleanRoom.Tools.ReplayFreeSection
import Hilbert16.CleanRoom.Tools.ReplayFreeSelection
import Hilbert16.CleanRoom.Tools.ReplayFreeSolve
import Hilbert16.CleanRoom.Tools.ReplayFreeStore
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestPassiveShape
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Transport
/-! # The next actual operation on a retained history without corrections

Every operation other than a coordinate correction is replayed from
the retained comparison alone. No admission of the earlier cuts is
needed, since it is read only by a correction.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:636–659,870–909,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E E' D J : Endpoint source}

/-- The retained ordered calculations and the added values on the
specified pair of reference clocks. -/
structure Retention.FreeReplayData (p : Retention E D) (J : Endpoint source) (sub track : ℕ → ℕ) : Prop where
  passive : p.Passive
  stage : p.SameStage sub
  room : p.MatchesAlongFree
  background : p.BackgroundSeries
  steps : p.EmbeddedFreeSteps sub
  hits : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a)
  added : p.KeepsAddedAt J track

/-- The new comparison is reached from the prescribed previous chart
on precisely the selection used for its real reference values, with
the replayed operations recorded one by one. -/
def Retention.FreeAdvance (p : Retention E D) (E' J : Endpoint source) (sub track : ℕ → ℕ)
    (is : List Instruction) : Prop :=
  Reached source fun V => ∃ (out : Retention E' V) (w : ℕ → ℕ),
    out.sameInsertion p ∧ out.FreeReplayData J (sub ∘ w) (track ∘ w) ∧
    (∃ h : D.Earlier V, D.indexAt V h = w) ∧ ∃ js, p.Trace out is js

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem Retention.free_move (calculus : Packages.FormulaPacketClosure source)
    (p : Retention E D) {sub track : ℕ → ℕ}
    {l : ℕ} {c : Space l} (M : Move E.b c) (ok : (M.calculate E.slots).isSome)
    (points : RegimeAt (M.slots E.slots ok 0).core (M.sample E.k E.anchors.point))
    (data : p.FreeReplayData J sub track) :
    p.FreeAdvance (E.afterMove M ok points) J sub track [M.instruction] := by
  obtain ⟨pass,same,room,bg,steps,hits,added⟩ := data
  rcases E with ⟨TE,ME,KE,NE,dE,FE,cE,YE,BE,HE⟩
  cases M with
  | affine b₁ c₁ L =>
    apply Reached.elim (Retention.replay_free_affine (p := p) c₁ L ok same pass steps room bg hits added)
    rintro V ⟨_,q,ins,⟨j,record⟩,pass',same',room',bg',steps',hits',added',prior⟩
    exact V.reached _ ⟨q,id,ins,⟨pass',same',room',bg',steps',hits',added'⟩,prior,
      [j],.single (ActualStep.move _ _ ok points) pass record⟩
  | passive b₁ r z hz =>
    apply Reached.elim (Retention.replay_free_passive (p := p) calculus r z hz ok points same pass steps room bg hits added)
    rintro V ⟨_,q,ins,⟨j,record⟩,pass',same',room',bg',steps',hits',added',prior⟩
    exact V.reached _ ⟨q,id,ins,⟨pass',same',room',bg',steps',hits',added'⟩,prior,
      [j],.single (ActualStep.move _ _ ok points) pass record⟩
  | «section» a =>
    obtain ⟨TD,MD,KD,ND,dD,FD,YD,BD,HD,rfl⟩ := Retention.zero_section_shape HE D p pass
    apply Reached.elim (Retention.replay_free_section calculus HE HD p ok points same pass steps room bg hits added)
    rintro V ⟨_,q,z,_,ins,⟨js,trace⟩,pass',same',room',bg',steps',hits',added',prior,_,_⟩
    exact V.reached _ ⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added'⟩,prior,js,trace⟩

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay one actual instruction other than a correction, using its
own index map to read the matching before that instruction. -/
theorem ActualStep.replay_free {i : Instruction} (step : ActualStep E E' i) (noAdjust : i ≠ .adjust)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (past : E.Earlier E') (p : Retention E D) {u v w : ℕ → ℕ} (cofinal : StrictMono (v ∘ w))
    (data : p.FreeReplayData J (E.indexAt E' past ∘ (v ∘ w)) (u ∘ w)) :
    p.FreeAdvance E' J (v ∘ w) (u ∘ w) [i] := by
  cases step
  case absorb f adm ok pos can =>
    let tail := (E.history.storeSegment f adm ok pos can).index
    have tick : E.indexAt (E.history.absorb f adm ok pos can).endpoint past = tail := by
      change E.history.endpoint.indexAt (E.history.absorb f adm ok pos can).endpoint past = tail
      simpa only [tail,E.history.storeSegment_index f adm ok pos can] using
        E.history.absorb_indexAt f adm ok pos can past
    rw [tick] at data
    obtain ⟨pass,same,room,bg,steps,hits,added⟩ := data
    apply Reached.elim (Retention.replay_free_store (p := p) calculus f adm ok pos can cofinal same pass steps room bg hits added)
    rintro V ⟨_,q,z,_,ins,⟨j,record⟩,pass',same',room',bg',steps',hits',added',prior⟩
    exact V.reached _ ⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added'⟩,prior,
      [j],.single (ActualStep.absorb E f adm ok pos can) pass record⟩
  case move l c M ok points =>
    have tick : E.indexAt (E.afterMove M ok points) past = id := E.history.move_indexAt M ok points past
    rw [tick,Function.id_comp] at data
    exact p.free_move calculus M ok points data
  case solve Tag M K l q d G c u Y B H idx reg ok s hs along =>
    have tick := H.implicit_indexAt idx reg ok s hs along past
    rw [tick] at data
    obtain ⟨pass,same,room,bg,steps,hits,added⟩ := data
    obtain ⟨TD,MD,KD,ND,dD,FD,cD,YD,BD,HD,rfl⟩ := Retention.square_shape H D p pass
    apply Reached.elim (Retention.replay_free_solve calculus arrays H HD p idx reg ok s hs along cofinal
      same pass room bg steps hits added)
    rintro V ⟨_,q,z,_,ins,⟨j,record⟩,pass',same',room',bg',steps',hits',added',prior⟩
    exact V.reached _ ⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added'⟩,prior,
      [j],.single (ActualStep.solve H idx reg ok s hs along) pass record⟩
  case narrow O S cut points =>
    have path : (E.narrowTo O S cut points).path = Position.append E E.path (.narrow O S) id id := by cases E; rfl
    have tick : E.indexAt (E.narrowTo O S cut points) past = id := (Endpoint.at_last_step path).choose_spec.2
    rw [tick,Function.id_comp] at data
    obtain ⟨pass,same,room,bg,steps,hits,added⟩ := data
    apply Reached.elim (Retention.replay_free_narrow (p := p) cut points same pass steps room bg hits added)
    rintro V ⟨_,q,ins,⟨j,record⟩,pass',same',room',bg',steps',hits',added',prior⟩
    exact V.reached _ ⟨q,id,ins,⟨pass',same',room',bg',steps',hits',added'⟩,prior,
      [j],.single (ActualStep.narrow E O S cut points) pass record⟩
  case select s hs =>
    have tick : E.indexAt (E.selectAnchors s hs) past = s := E.history.subsequence_indexAt s hs past
    rw [tick] at data
    obtain ⟨pass,same,room,bg,steps,hits,added⟩ := data
    let V := D.selectAnchors id strictMono_id
    let out := p.selectAnchors hs strictMono_id
    obtain ⟨ins,pass',same',room',bg',steps',hits',added',prior⟩ :=
      Retention.replay_free_selection (p := p) hs strictMono_id cofinal (fun _ => rfl) same pass steps room bg hits added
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
    exact V.reached _ ⟨out,id,ins,⟨pass',same',room',bg',steps',hits',added'⟩,prior,
      [.select],.single (ActualStep.select E s hs) pass record⟩
  case adjust offset small fixed ok =>
    exact (noAdjust rfl).elim

#print axioms ActualStep.replay_free

end Hilbert16.CleanRoom
