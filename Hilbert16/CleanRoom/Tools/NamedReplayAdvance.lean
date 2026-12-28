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
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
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
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.NamedCorrectionRegime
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
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestPassiveShape
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
/-! # The next actual operation on a retained named history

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
structure Retention.NamedReplayData (p : Retention E D) (J : Endpoint source) (sub track : ℕ → ℕ) : Prop where
  passive : p.Passive
  stage : p.SameStage sub
  room : p.MatchesAlongFree
  background : p.BackgroundSeries
  steps : p.EmbeddedFreeSteps sub
  hits : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a)
  added : p.KeepsAddedAt J track
  cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain)

/-- The new comparison is reached from the prescribed previous refined
chart on precisely the selection used for its real reference values. -/
def Retention.NamedAdvance (p : Retention E D) (E' J : Endpoint source) (sub track : ℕ → ℕ) : Prop :=
  Reached source fun V => ∃ (out : Retention E' V) (w : ℕ → ℕ),
    out.sameInsertion p ∧ out.NamedReplayData J (sub ∘ w) (track ∘ w) ∧
    ∃ h : D.Earlier V, D.indexAt V h = w

/-- The next comparison of `NamedAdvance`, which also keeps the closed pairing
of the previous comparison, read on its clock `old`, in both forms: as a closed
pairing and as one with quiet cuts in front. -/
def Retention.ClosedAdvance [flag : Retention.StoreFlag] (p : Retention E D) (E' J : Endpoint source) (old sub track : ℕ → ℕ) : Prop :=
  Reached source fun V => ∃ (out : Retention E' V) (w : ℕ → ℕ),
    out.sameInsertion p ∧ out.NamedReplayData J (sub ∘ w) (track ∘ w) ∧
    (∃ h : D.Earlier V, D.indexAt V h = w) ∧ p.ClosesTo out old (sub ∘ w)

theorem Retention.ClosedAdvance.named {flag : Retention.StoreFlag} {p : Retention E D} {old sub track : ℕ → ℕ}
    (h : p.ClosedAdvance E' J old sub track) : p.NamedAdvance E' J sub track := by
  apply Reached.elim h
  rintro V ⟨out,w,ins,data,prior,_⟩
  exact V.reached _ ⟨out,w,ins,data,prior⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem Retention.named_move_closed [flag : Retention.StoreFlag] (calculus : Packages.FormulaPacketClosure source)
    (p : Retention E D) {sub track : ℕ → ℕ}
    {l : ℕ} {c : Space l} (M : Move E.b c) (ok : (M.calculate E.slots).isSome)
    (points : RegimeAt (M.slots E.slots ok 0).core (M.sample E.k E.anchors.point))
    (data : p.NamedReplayData J sub track) : p.ClosedAdvance (E.afterMove M ok points) J sub sub track := by
  obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
  rcases E with ⟨TE,ME,KE,NE,dE,FE,cE,YE,BE,HE⟩
  cases M with
  | affine b₁ c₁ L =>
    apply Reached.elim (Retention.replay_named_affine (p := p) c₁ L ok same pass steps room bg hits added cuts)
    rintro V ⟨_,q,ins,_,pass',same',room',bg',steps',hits',added',cuts',closed',prior⟩
    exact V.reached _ ⟨q,id,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,closed'⟩
  | passive b₁ r z hz =>
    apply Reached.elim (Retention.replay_named_passive (p := p) calculus r z hz ok points same pass steps room bg hits added cuts)
    rintro V ⟨_,q,ins,_,pass',same',room',bg',steps',hits',added',cuts',closed',prior⟩
    exact V.reached _ ⟨q,id,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,closed'⟩
  | «section» a =>
    obtain ⟨TD,MD,KD,ND,dD,FD,YD,BD,HD,rfl⟩ := Retention.zero_section_shape HE D p pass
    apply Reached.elim (Retention.replay_named_section calculus HE HD p ok points same pass steps room bg hits added cuts)
    rintro V ⟨_,q,z,_,ins,_,pass',same',room',bg',steps',hits',added',cuts',closed',prior,_,_⟩
    exact V.reached _ ⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,closed'⟩

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay one actual instruction, using its own index map to read
the matching before that instruction. Corrected points are drawn from
the prescribed primitive comparison at the same final reference. A closed
pairing of the previous comparison passes to the next one. -/
theorem ActualStep.replay_named_closed [flag : Retention.StoreFlag] {i : Instruction} (step : ActualStep E E' i)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (past : E.Earlier E') (p : Retention E D) {u v w : ℕ → ℕ} (cofinal : StrictMono (v ∘ w))
    (data : p.NamedReplayData J (E.indexAt E' past ∘ (v ∘ w)) (u ∘ w))
    (first : D.first = J) (g : Retention E'.first J) (inserted : p.sameInsertion g)
    (corrected : FloorPlan.correctedAt (V := E') g v u) :
    p.ClosedAdvance E' J (E.indexAt E' past ∘ (v ∘ w)) (v ∘ w) (u ∘ w) := by
  cases step
  case absorb f adm ok pos can =>
    let tail := (E.history.storeSegment f adm ok pos can).index
    have tick : E.indexAt (E.history.absorb f adm ok pos can).endpoint past = tail := by
      change E.history.endpoint.indexAt (E.history.absorb f adm ok pos can).endpoint past = tail
      simpa only [tail,E.history.storeSegment_index f adm ok pos can] using
        E.history.absorb_indexAt f adm ok pos can past
    rw [tick] at data ⊢
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    apply Reached.elim (Retention.replay_named_store (p := p) calculus f adm ok pos can cofinal same pass steps room bg hits added cuts)
    rintro V ⟨_,q,z,_,ins,_,pass',same',room',bg',steps',hits',added',cuts',closed',prior⟩
    exact V.reached _ ⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,closed'⟩
  case move l c M ok points =>
    have tick : E.indexAt (E.afterMove M ok points) past = id := E.history.move_indexAt M ok points past
    rw [tick,Function.id_comp] at data ⊢
    exact p.named_move_closed calculus M ok points data
  case solve Tag M K l q d G c u Y B H idx reg ok s hs along =>
    have tick := H.implicit_indexAt idx reg ok s hs along past
    rw [tick] at data ⊢
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    obtain ⟨TD,MD,KD,ND,dD,FD,cD,YD,BD,HD,rfl⟩ := Retention.square_shape H D p pass
    apply Reached.elim (Retention.replay_named_solve calculus arrays H HD p idx reg ok s hs along cofinal
      same pass room bg steps hits added cuts)
    rintro V ⟨_,q,z,_,ins,_,pass',same',room',bg',steps',hits',added',cuts',closed',prior⟩
    exact V.reached _ ⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,closed'⟩
  case narrow O S cut points =>
    have path : (E.narrowTo O S cut points).path = Position.append E E.path (.narrow O S) id id := by cases E; rfl
    have tick : E.indexAt (E.narrowTo O S cut points) past = id := (Endpoint.at_last_step path).choose_spec.2
    rw [tick,Function.id_comp] at data ⊢
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    apply Reached.elim (Retention.replay_named_narrow (p := p) cut points same pass steps room bg hits added cuts)
    rintro V ⟨_,q,ins,_,pass',same',room',bg',steps',hits',added',cuts',closed',prior⟩
    exact V.reached _ ⟨q,id,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,closed'⟩
  case select s hs =>
    have tick : E.indexAt (E.selectAnchors s hs) past = s := E.history.subsequence_indexAt s hs past
    rw [tick] at data ⊢
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    let V := D.selectAnchors id strictMono_id
    let out := p.selectAnchors hs strictMono_id
    obtain ⟨ins,pass',same',room',bg',steps',hits',added',cuts',closed',prior⟩ :=
      Retention.replay_named_selection (p := p) hs strictMono_id cofinal (fun _ => rfl) same pass steps room bg hits added cuts
    exact V.reached _ ⟨out,id,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,closed'⟩
  case adjust offset small fixed ok =>
    have path : (E.adjustCoordinates offset small fixed ok).path = Position.append E E.path .adjust id id := by cases E; rfl
    have tick : E.indexAt (E.adjustCoordinates offset small fixed ok) past = id := (Endpoint.at_last_step path).choose_spec.2
    rw [tick,Function.id_comp] at data ⊢
    obtain ⟨pass,same,room,bg,steps,hits,added,cuts⟩ := data
    obtain ⟨z,hz,regime⟩ := Retention.exists_named_correction_regime (p := p) offset small fixed ok same hits first added cuts
      g inserted corrected
    apply Reached.elim (Retention.replay_named_adjustment (p := p) offset small fixed ok hz regime same pass steps room bg hits added cuts)
    rintro V ⟨_,q,ins,_,_,pass',same',room',bg',steps',hits',added',cuts',closed',prior⟩
    exact V.reached _ ⟨q,z,ins,⟨pass',same',room',bg',steps',hits',added',cuts'⟩,prior,closed'⟩

/-- Replay one actual instruction, using its own index map to read
the matching before that instruction. Corrected points are drawn from
the prescribed primitive comparison at the same final reference. -/
theorem ActualStep.replay_named {i : Instruction} (step : ActualStep E E' i)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (past : E.Earlier E') (p : Retention E D) {u v w : ℕ → ℕ} (cofinal : StrictMono (v ∘ w))
    (data : p.NamedReplayData J (E.indexAt E' past ∘ (v ∘ w)) (u ∘ w))
    (first : D.first = J) (g : Retention E'.first J) (inserted : p.sameInsertion g)
    (corrected : FloorPlan.correctedAt (V := E') g v u) : p.NamedAdvance E' J (v ∘ w) (u ∘ w) :=
  (step.replay_named_closed calculus arrays past p cofinal data first g inserted corrected).named

#print axioms Retention.ClosedAdvance.named
#print axioms ActualStep.replay_named_closed
#print axioms ActualStep.replay_named

end Hilbert16.CleanRoom
