import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.RestrictionFreeIdentity
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
/-! # Synchronized selections with retained scalar names

Source: `05-elimination.tex:35–48,256–262,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open private Hilbert16.CleanRoom.Endpoint.selectAnchors_path from Hilbert16.CleanRoom.Calculus.RetestPairedSelection

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} {p : Retention E D} {sub track : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- A synchronized selection carries the actual input maps through
all the preceding instructions and retains all earlier name positions. -/
theorem EmbeddedFreeSteps.selectAnchors (steps : p.EmbeddedFreeSteps sub)
    (same : p.SameStage sub) (passive : p.Passive)
    {old new anchor : ℕ → ℕ} (hold : StrictMono old) (hnew : StrictMono new)
    (clock : ∀ a, sub (new a) = old (anchor a)) :
    (p.selectAnchors hold hnew).EmbeddedFreeSteps anchor := by
  let U := E.selectAnchors old hold
  let V := D.selectAnchors new hnew
  obtain ⟨prior,oldMap,oldTime⟩ := Endpoint.at_last_step (E.selectAnchors_path old hold)
  obtain ⟨later,newMap,newTime⟩ := Endpoint.at_last_step (D.selectAnchors_path new hnew)
  have left : U.path = Position.append E E.path .select (E.inputAt U prior) (E.indexAt U prior) := by
    rw [oldMap,oldTime]
    exact E.selectAnchors_path old hold
  have right : V.path = Position.append D D.path .select (D.inputAt V later) (D.indexAt V later) := by
    rw [newMap,newTime]
    exact D.selectAnchors_path new hnew
  refine steps.append_nonstore same (out := p.selectAnchors hold hnew)
    ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ rfl (fun _ => rfl) prior later left right ?_ rfl ?_ ?_
  · simp [Retention.step]
  · rwa [oldTime,newTime]
  · intro a b
    have oldInput : E.inputAt U a = id := oldMap
    have newInput : D.inputAt V b = id := newMap
    rw [oldInput,newInput]
    exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl

/-- The replay reads the selected real charts, with the original
added values on the composed reference clock. -/
theorem replay_named_selection [flag : Retention.StoreFlag] {old new anchor : ℕ → ℕ}
    (hold : StrictMono old) (hnew : StrictMono new) (hanchor : StrictMono anchor)
    (clock : ∀ a, sub (new a) = old (anchor a))
    (same : p.SameStage sub) (passive : p.Passive) (embedded : p.EmbeddedFreeSteps sub)
    (before : p.MatchesAlongFree) (bg : p.BackgroundSeries)
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    (keep : p.KeepsAddedAt J track)
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain)) :
    let out := p.selectAnchors hold hnew
    out.sameInsertion p ∧ out.Passive ∧ out.SameStage anchor ∧ out.MatchesAlongFree ∧
      out.BackgroundSeries ∧ out.EmbeddedFreeSteps anchor ∧
      (∀ a, out.project ((D.selectAnchors new hnew).anchors.point a) =
        (E.selectAnchors old hold).anchors.point (anchor a)) ∧ out.KeepsAddedAt J (track ∘ new) ∧
      (D.selectAnchors new hnew).history.chain.cutsAdmit
        (fun x : Space D.k => x ∘ out.free ∈ (E.selectAnchors old hold).field.core.freeDomain) ∧
      p.ClosesTo out sub anchor ∧
      ∃ g : D.Earlier (D.selectAnchors new hnew), D.indexAt _ g = new := by
  intro out
  refine ⟨⟨HEq.rfl,HEq.rfl,passive,rfl⟩,
    passive,p.sameStage_selectAnchors hold hnew same hanchor (Eventually.of_forall clock),
    before,bg,embedded.selectAnchors same passive hold hnew clock,?_,?_,cuts,?_,?_⟩
  · intro a
    change p.project (D.anchors.point (new a)) = E.anchors.point (old (anchor a))
    rw [← clock a]
    exact hit (new a)
  · intro a
    exact keep (new a)

  · refine ⟨fun _ closed => ?_, fun _ closed => ?_⟩
    · exact closed.advance (E.history.subsequence_earlier old hold) (D.history.subsequence_earlier new hnew)
        ⟨HEq.rfl,HEq.rfl,passive,rfl⟩
        (p.sameStage_selectAnchors hold hnew same hanchor (Eventually.of_forall clock))
        passive before (fun r => r.selectAnchors hold hnew)
        (fun pairs c r nm => pairs.selectAnchors c r nm same passive hold hnew clock)
    · exact closed.advance (E.history.subsequence_earlier old hold) (D.history.subsequence_earlier new hnew)
        ⟨HEq.rfl,HEq.rfl,passive,rfl⟩
        (p.sameStage_selectAnchors hold hnew same hanchor (Eventually.of_forall clock))
        passive before (fun r => r.selectAnchors hold hnew)
        (fun pairs c r nm => pairs.selectAnchors c r nm same passive hold hnew clock)
  · let g := D.history.subsequence_earlier new hnew
    exact ⟨g,D.history.subsequence_indexAt new hnew g⟩

#print axioms EmbeddedFreeSteps.selectAnchors
#print axioms replay_named_selection

end Hilbert16.CleanRoom.Retention
