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
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.MatchedRoomHistory
import Hilbert16.CleanRoom.Tools.ReplayNamedNarrow
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionFreeIdentity
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # Replaying a product restriction with retained names, without the cut condition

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
theorem replay_free_narrow {U : Set (Space E.n)} {W : Set (Space E.k)}
    (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point a ∈ productSet U W)
    (same : p.SameStage sub) (passive : p.Passive) (embedded : p.EmbeddedFreeSteps sub)
    (before : p.MatchesAlongFree) (bg : p.BackgroundSeries)
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    (keep : p.KeepsAddedAt J track) :
    Reached source fun V => V.first = D.first ∧
      ∃ out : Retention (E.narrowTo U W cut points) V,
        out.sameInsertion p ∧ (∃ j, p.StepRecord out (.narrow U W) j) ∧ out.Passive ∧ out.SameStage sub ∧ out.MatchesAlongFree ∧
        out.BackgroundSeries ∧ out.EmbeddedFreeSteps sub ∧
        (∀ a, out.project (V.anchors.point a) = (E.narrowTo U W cut points).anchors.point (sub a)) ∧
        out.KeepsAddedAt J track ∧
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
    MatchesAlongFree.narrow p before cut newCut points refined,bg,path,hit,keep,⟨new,newTime⟩⟩

#print axioms replay_free_narrow

end Hilbert16.CleanRoom.Retention
