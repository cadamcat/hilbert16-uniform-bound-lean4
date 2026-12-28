import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.MatchedRoomHistory
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionFreeIdentity
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestReplayCuts
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
/-! # Replaying a product restriction with retained names

Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–58,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open private Hilbert16.CleanRoom.Retention.narrow from Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} {p : Retention E D} {sub track : ℕ → ℕ}

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The retained preimage of the old product gives an actual cut on
the named chart. The projected and added anchor values and all
previous input maps carry through the two restricted charts. -/
theorem replay_named_narrow [flag : Retention.StoreFlag] {U : Set (Space E.n)} {W : Set (Space E.k)}
    (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point a ∈ productSet U W)
    (same : p.SameStage sub) (passive : p.Passive) (embedded : p.EmbeddedFreeSteps sub)
    (before : p.MatchesAlongFree) (bg : p.BackgroundSeries)
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    (keep : p.KeepsAddedAt J track)
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain)) :
    Reached source fun V => V.first = D.first ∧
      ∃ out : Retention (E.narrowTo U W cut points) V,
        out.sameInsertion p ∧ (∃ j, p.StepRecord out (.narrow U W) j) ∧ out.Passive ∧ out.SameStage sub ∧ out.MatchesAlongFree ∧
        out.BackgroundSeries ∧ out.EmbeddedFreeSteps sub ∧
        (∀ a, out.project (V.anchors.point a) = (E.narrowTo U W cut points).anchors.point (sub a)) ∧
        out.KeepsAddedAt J track ∧ V.history.chain.cutsAdmit
          (fun x : Space V.k => x ∘ out.free ∈ (E.narrowTo U W cut points).field.core.freeDomain) ∧
        p.ClosesTo out sub sub ∧
        ∃ g : D.Earlier V, D.indexAt V g = id := by
  let O := D.field.core.ordinaryDomain ∩ (fun x : Space D.n => x ∘ p.ordinary) ⁻¹' U
  let S := D.field.core.freeDomain ∩ (fun x : Space D.k => x ∘ p.free) ⁻¹' W
  obtain ⟨_,ord,free,refined,newCut⟩ := p.narrow_rooms_exact hit (cut.choose 0) points
  let E' := E.narrowTo U W cut points
  let D' := D.narrowTo O S newCut refined
  let out := p.narrow cut newCut points refined
  have oldPath : E'.path = Position.append E E.path (.narrow U W) id id := by cases E; rfl
  have newPath : D'.path = Position.append D D.path (.narrow O S) id id := by cases D; rfl
  obtain ⟨old,oldMap,oldTime⟩ := Endpoint.at_last_step oldPath
  obtain ⟨new,newMap,newTime⟩ := Endpoint.at_last_step newPath
  have left : E'.path = Position.append E E.path (.narrow U W) (E.inputAt E' old) (E.indexAt E' old) := by
    rw [oldMap,oldTime]
    exact oldPath
  have right : D'.path = Position.append D D.path (.narrow O S) (D.inputAt D' new) (D.indexAt D' new) := by
    rw [newMap,newTime]
    exact newPath
  have path : out.EmbeddedFreeSteps sub := by
    refine embedded.append_nonstore same (out := out) ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ rfl
      (fun _ => rfl) old new left right ?_ rfl ?_ ?_
    · right; right; right; right; right; left
      exact ⟨U,W,O,S,rfl,rfl,ord,free⟩
    · rw [oldTime,newTime]
      exact fun _ => rfl
    · intro a b
      have inputE : E.inputAt E' a = id := oldMap
      have inputD : D.inputAt D' b = id := newMap
      rw [inputE,inputD]
      exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
  have action : p.step (.narrow U W) (.narrow O S) := by
    right; right; right; right; right; left
    exact ⟨U,W,O,S,rfl,rfl,ord,free⟩
  refine D'.reached _ ⟨D.first_narrowTo O S newCut refined,out,⟨HEq.rfl,HEq.rfl,passive,rfl⟩,
    ⟨.narrow O S,StepRecord.of_slots action (ActualStep.narrow D O S newCut refined)
      ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ passive rfl (fun _ => rfl) (by
        intro o n
        have inE : E.inputAt E' o = id := oldMap
        have inD : D.inputAt D' n = id := newMap
        rw [inE,inD]
        exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun x => rfl)⟩,
    passive,p.sameStage_narrow cut newCut points refined same ord free,
    MatchesAlongFree.narrow p before cut newCut points refined,bg,path,hit,keep,?_,?_,⟨new,newTime⟩⟩
  change D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ W) ∧
    ∀ x ∈ D.field.core.freeDomain, x ∘ p.free ∈ W → x ∈ S
  refine ⟨D.history.chain.cutsAdmit_mono cuts (fun x hx => ?_), fun x hx hx' => ⟨hx,hx'⟩⟩
  let y : Space (E.n+E.k) := Fin.append E.b (x ∘ p.free)
  have reading : (fun j => y (Fin.natAdd E.n j)) = x ∘ p.free := funext fun _ => Fin.append_right _ _ _
  have here : y ∈ productSet U W := by
    refine ⟨by simpa only [y,Fin.append_left] using (cut.choose 0).2.1,?_⟩
    change (fun j => y (Fin.natAdd E.n j)) ∈ W
    rwa [reading]
  have old := ((E.field.core.real_domain_product y).mp ((cut.choose 0).2.2.2 here)).2
  rwa [reading] at old
  refine ⟨fun _ closed => ?_, fun _ closed => ?_⟩
  · exact closed.advance old new ⟨HEq.rfl,HEq.rfl,passive,rfl⟩
      (p.sameStage_narrow cut newCut points refined same ord free) passive
      (MatchesAlongFree.narrow p before cut newCut points refined)
      (fun r => r.narrow cut newCut points refined ord free
        (MatchesAlongFree.narrow p before cut newCut points refined))
      (fun pairs c r nm => by
        refine pairs.append_nonstore c r nm same (out := out) ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ rfl
          (fun _ => rfl) old new left right action rfl ?_ ?_ (fun h => Bool.noConfusion h)
          (.of_preimage fun _ hx hx' => ⟨hx, hx'⟩)
        · rw [oldTime,newTime]
          exact fun _ => rfl
        · intro a b
          have inputE : E.inputAt E' a = id := oldMap
          have inputD : D.inputAt D' b = id := newMap
          rw [inputE,inputD]
          exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl)
  · exact closed.advance old new ⟨HEq.rfl,HEq.rfl,passive,rfl⟩
      (p.sameStage_narrow cut newCut points refined same ord free) passive
      (MatchesAlongFree.narrow p before cut newCut points refined)
      (fun r => r.narrow cut newCut points refined ord free
        (MatchesAlongFree.narrow p before cut newCut points refined))
      (fun pairs c r nm => by
        refine pairs.append_nonstore c r nm same (out := out) ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ rfl
          (fun _ => rfl) old new left right action rfl ?_ ?_ (fun h => Bool.noConfusion h)
          (.of_preimage fun _ hx hx' => ⟨hx, hx'⟩)
        · rw [oldTime,newTime]
          exact fun _ => rfl
        · intro a b
          have inputE : E.inputAt E' a = id := oldMap
          have inputD : D.inputAt D' b = id := newMap
          rw [inputE,inputD]
          exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl)

#print axioms replay_named_narrow

end Hilbert16.CleanRoom.Retention
