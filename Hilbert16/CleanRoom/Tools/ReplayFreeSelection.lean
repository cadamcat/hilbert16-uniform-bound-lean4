import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.ReplayNamedSelection
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # Synchronized selections with retained scalar names, without the cut condition

Source: `05-elimination.tex:35–48,256–262,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open private Hilbert16.CleanRoom.Endpoint.selectAnchors_path from Hilbert16.CleanRoom.Calculus.RetestPairedSelection

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} {p : Retention E D} {sub track : ℕ → ℕ}

/-- The replay reads the selected real charts, with the original
added values on the composed reference clock. -/
theorem replay_free_selection {old new anchor : ℕ → ℕ}
    (hold : StrictMono old) (hnew : StrictMono new) (hanchor : StrictMono anchor)
    (clock : ∀ a, sub (new a) = old (anchor a))
    (same : p.SameStage sub) (passive : p.Passive) (embedded : p.EmbeddedFreeSteps sub)
    (before : p.MatchesAlongFree) (bg : p.BackgroundSeries)
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    (keep : p.KeepsAddedAt J track) :
    let out := p.selectAnchors hold hnew
    out.sameInsertion p ∧ out.Passive ∧ out.SameStage anchor ∧ out.MatchesAlongFree ∧
      out.BackgroundSeries ∧ out.EmbeddedFreeSteps anchor ∧
      (∀ a, out.project ((D.selectAnchors new hnew).anchors.point a) =
        (E.selectAnchors old hold).anchors.point (anchor a)) ∧ out.KeepsAddedAt J (track ∘ new) ∧
      ∃ g : D.Earlier (D.selectAnchors new hnew), D.indexAt _ g = new := by
  intro out
  refine ⟨⟨HEq.rfl,HEq.rfl,passive,rfl⟩,
    passive,p.sameStage_selectAnchors hold hnew same hanchor (Eventually.of_forall clock),
    before,bg,embedded.selectAnchors same passive hold hnew clock,?_,?_,?_⟩
  · intro a
    change p.project (D.anchors.point (new a)) = E.anchors.point (old (anchor a))
    rw [← clock a]
    exact hit (new a)
  · intro a
    exact keep (new a)

  · let g := D.history.subsequence_earlier new hnew
    exact ⟨g,D.history.subsequence_indexAt new hnew g⟩

#print axioms replay_free_selection

end Hilbert16.CleanRoom.Retention
