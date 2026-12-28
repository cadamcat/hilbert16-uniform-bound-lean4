import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RetestsFullStores
import Hilbert16.CleanRoom.Tools.RetestsStagesFull
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.RetestsStagesSelect
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The retest of the stages with quiet cuts in front

A retest of the stages whose paired comparisons have their quiet cuts in the
front run forgets to a plain retest, and so to one with quiet selections
between its pairs and to one with quiet selections and cuts; it stores only
old names. The unchanged block retests the stages of its chart.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–48,233–262,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A retest of the stages is a plain one. -/
theorem Segment.RetestsStages.toPlain {Z I V : Endpoint source} {B : Segment Z I V} (h : B.RetestsStages) :
    B.RetestsStagesPlain := by
  rcases h with same | ⟨skip, front, pairs, corrections, within⟩
  · exact .inl same
  · exact .inr ⟨skip, front, pairs.imp fun _ _ st => st.toPlain, corrections, within⟩

/-- A retest of the stages is one with quiet selections whose pairs are plain. -/
theorem Segment.RetestsStages.sel {Z I V : Endpoint source} {B : Segment Z I V} (h : B.RetestsStages) :
    B.RetestsStagesSel :=
  h.toPlain.sel

/-- A retest of the stages is one with quiet selections and cuts. -/
theorem Segment.RetestsStages.full {Z I V : Endpoint source} {B : Segment Z I V} (h : B.RetestsStages) :
    B.RetestsStagesFull :=
  h.sel.full

/-- A retest of the stages stores only old names. -/
theorem Segment.RetestsStages.noQuietStores {Z I V : Endpoint source} {B : Segment Z I V}
    (h : B.RetestsStages) : B.retention.NoQuietStores :=
  h.full.noQuietStores

/-- The unchanged block retests the stages of its chart. -/
theorem Segment.retestsStages_identity {X V : Endpoint source} (B : Segment X X V)
    (hB : B.retention = Retention.identity X) (hc : B.clock = id) : B.RetestsStages :=
  .inl ⟨rfl, by rw [hB], hc⟩

#print axioms Segment.RetestsStages.toPlain
#print axioms Segment.RetestsStages.sel
#print axioms Segment.RetestsStages.full
#print axioms Segment.RetestsStages.noQuietStores
#print axioms Segment.retestsStages_identity

end Hilbert16.CleanRoom
