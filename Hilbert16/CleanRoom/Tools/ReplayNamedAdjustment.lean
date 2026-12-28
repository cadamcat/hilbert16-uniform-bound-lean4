import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestCorrectionLift
import Hilbert16.CleanRoom.Calculus.RetestFiniteCorrection
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.EmbeddedQuietSelection
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionFreeIdentity
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestCorrectionBox
import Hilbert16.CleanRoom.Tools.RetestReplayCorrection
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
/-! # Replaying a correction with retained scalar names

Source: `05-elimination.tex:138–155,383–401,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} {p : Retention E D} {sub track : ℕ → ℕ}

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Correcting the retained inputs on an admitted selected room
leaves every added reference unchanged. The new references still
have one common ordinary radius for the retained comparison. -/
theorem replay_named_adjustment [flag : Retention.StoreFlag]
    (offset : ℕ → Space (E.n+E.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (old : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a))
    {sel : ℕ → ℕ} (hsel : StrictMono sel)
    (regime : RegimeAt D.field.core (fun a =>
      D.anchors.point (sel a) + p.liftCorrection (offset (sub (sel a)))))
    (same : p.SameStage sub) (passive : p.Passive) (embedded : p.EmbeddedFreeSteps sub)
    (before : p.MatchesAlongFree) (bg : p.BackgroundSeries)
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    (keep : p.KeepsAddedAt J track)
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain)) :
    let E' := E.adjustCoordinates offset small fixed old
    Reached source fun V => V.first = D.first ∧
      ∃ out : Retention E' V,
        out.sameInsertion p ∧ (∀ x, (out.slot x).val = (p.slot x).val) ∧
        (∃ H : Endpoint source, ActualStep D H .select ∧ ActualStep H V .adjust) ∧
        out.Passive ∧ out.SameStage (sub ∘ sel) ∧ out.MatchesAlongFree ∧
        out.BackgroundSeries ∧ out.EmbeddedFreeSteps (sub ∘ sel) ∧
        (∀ a, out.project (V.anchors.point a) = E'.anchors.point (sub (sel a))) ∧
        out.KeepsAddedAt J (track ∘ sel) ∧ V.history.chain.cutsAdmit
          (fun x : Space V.k => x ∘ out.free ∈ E'.field.core.freeDomain) ∧
        p.ClosesTo out sub (sub ∘ sel) ∧
        ∃ g : D.Earlier V, D.indexAt V g = sel := by
  intro E'
  let H := D.selectAnchors sel hsel
  let r := p.selectRight hsel
  let shift (a : ℕ) : Space (H.n+H.k) := p.liftCorrection (offset (sub (sel a)))
  have shiftSmall : Tendsto shift atTop (𝓝 0) :=
    p.liftCorrection_tendsto (small.comp (same.1.comp hsel).tendsto_atTop)
  have shiftFixed : ∀ a i, shift a (Fin.natAdd H.n (H.oldFree i)) = 0 :=
    fun a i => p.liftCorrection_fixedOriginal _ (fixed _) i
  let reg : RegimeAt (H.slots 0).core (fun a => H.anchors.point a + shift a) := regime
  let V := H.adjustCoordinates shift shiftSmall shiftFixed reg
  let out := r.adjustCoordinates small shiftSmall fixed shiftFixed old reg
  have hits (a : ℕ) : out.project (V.anchors.point a) = E'.anchors.point (sub (sel a)) := by
    change p.project (reg.choose.point a) = old.choose.point (sub (sel a))
    rw [reg.choose_spec,old.choose_spec,p.project_add]
    change p.project (D.anchors.point (sel a)) + p.project (shift a) = _
    rw [hit (sel a)]
    exact congrArg (E.anchors.point (sub (sel a)) + ·) (p.project_liftCorrection _)
  have admit : ∀ᶠ a in atTop, p.FreeAdmitted (reg.choose.point a) := Eventually.of_forall fun a => by
    have project := hits a
    change p.project (reg.choose.point a) = old.choose.point (sub (sel a)) at project
    unfold FreeAdmitted
    rw [project]
    exact ((E.field.core.real_domain_product _).mp (old.choose.admissible _)).2
  have box := before.boxAt reg.choose admit
  have chron : p.Chronological sub := ⟨same,passive,Or.inr (embedded.at_anchors same)⟩
  have selected := p.selectRight_chronological hsel chron
  have stage : out.SameStage (sub ∘ sel) :=
    ⟨selected.1.1,Eventually.of_forall hits,selected.1.2.2.1,box,selected.1.2.2.2.2⟩
  have oldPath : E'.path = Position.append E E.path .adjust id id := by cases E; rfl
  have newPath : V.path = Position.append H H.path .adjust id id := by cases D; rfl
  obtain ⟨a,aMap,aTime⟩ := Endpoint.at_last_step oldPath
  obtain ⟨b,bMap,bTime⟩ := Endpoint.at_last_step newPath
  have left : E'.path = Position.append E E.path .adjust (E.inputAt E' a) (E.indexAt E' a) := by
    rw [aMap,aTime]
    exact oldPath
  have right : V.path = Position.append H H.path .adjust (H.inputAt V b) (H.indexAt V b) := by
    rw [bMap,bTime]
    exact newPath
  have tape : out.EmbeddedFreeSteps (sub ∘ sel) := by
    refine (embedded.selectRight hsel).append_nonstore selected.1 (out := out)
      ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ rfl (fun _ => rfl) a b left right ?_ rfl ?_ ?_
    · simp [Retention.step]
    · rw [aTime,bTime]
      exact fun _ => rfl
    · intro a' b'
      have mapE : E.inputAt E' a' = id := aMap
      have mapD : H.inputAt V b' = id := bMap
      rw [mapE,mapD]
      exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
  refine V.reached _ ⟨(H.first_adjustCoordinates shift shiftSmall shiftFixed reg).trans
    (D.first_selectAnchors sel hsel),out,⟨HEq.rfl,HEq.rfl,passive,rfl⟩,fun _ => rfl,
    ⟨H,ActualStep.select D sel hsel,ActualStep.adjust H shift shiftSmall shiftFixed reg⟩,
    passive,stage,before,bg,tape,hits,?_,cuts,?_,?_⟩
  · intro a
    refine ⟨(keep (sel a)).1,?_,?_⟩
    · intro i j eq fresh
      change reg.choose.point a (Fin.castAdd D.k i) = _
      rw [reg.choose_spec]
      change D.anchors.point (sel a) (Fin.castAdd D.k i) + shift a (Fin.castAdd D.k i) = _
      rw [show shift a (Fin.castAdd D.k i) = 0 from p.liftCorrection_addedOrdinary _ fresh,add_zero]
      exact (keep (sel a)).2.1 i j eq fresh
    · intro i j eq fresh
      change reg.choose.point a (Fin.natAdd D.n i) = _
      rw [reg.choose_spec]
      change D.anchors.point (sel a) (Fin.natAdd D.n i) + shift a (Fin.natAdd D.n i) = _
      rw [show shift a (Fin.natAdd D.n i) = 0 from p.liftCorrection_addedFree _ fresh,add_zero]
      exact (keep (sel a)).2.2 i j eq fresh
  · refine ⟨fun _ closed => ?_, fun _ closed => ?_⟩
    · obtain ⟨rc,rr,rpairs,rnm⟩ := closed.selectRight hsel selected.1 passive before
      refine ⟨closed.1.advance a ((D.history.subsequence_earlier sel hsel).trans b)
        ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ stage passive before
        (FrontRoomAt.of_append_adjust left right rr (fun m => m) (fun m => m)),?_⟩
      refine rpairs.append_nonstore rc rr rnm selected.1 (out := out)
        ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ rfl (fun _ => rfl) a b left right ?_ rfl ?_ ?_ (fun _ => trivial)
        (.of_not_narrow fun _ _ h => by cases h)
      · simp [Retention.step]
      · rw [aTime,bTime]
        exact fun _ => rfl
      · intro a' b'
        have mapE : E.inputAt E' a' = id := aMap
        have mapD : H.inputAt V b' = id := bMap
        rw [mapE,mapD]
        exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
    · obtain ⟨rc,rr,rpairs,rnm⟩ := closed.selectRight hsel selected.1 passive before
      refine ⟨closed.1.advance a ((D.history.subsequence_earlier sel hsel).trans b)
        ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ stage passive before
        (FrontRoomAt.of_append_adjust left right rr (fun m => m) (fun m => m)),?_⟩
      refine rpairs.append_nonstore rc rr rnm selected.1 (out := out)
        ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ rfl (fun _ => rfl) a b left right ?_ rfl ?_ ?_ (fun _ => trivial)
        (.of_not_narrow fun _ _ h => by cases h)
      · simp [Retention.step]
      · rw [aTime,bTime]
        exact fun _ => rfl
      · intro a' b'
        have mapE : E.inputAt E' a' = id := aMap
        have mapD : H.inputAt V b' = id := bMap
        rw [mapE,mapD]
        exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
  · let prior : D.Earlier H := D.history.subsequence_earlier sel hsel
    have time : D.indexAt H prior = sel := D.history.subsequence_indexAt sel hsel prior
    refine ⟨prior.trans b,?_⟩
    rw [Endpoint.indexAt_trans prior b,time,bTime,Function.comp_id]

#print axioms replay_named_adjustment

end Hilbert16.CleanRoom.Retention
