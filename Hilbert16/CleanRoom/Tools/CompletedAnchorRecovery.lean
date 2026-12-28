import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedPrefixReplay
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.FixedRegularReplay
import Hilbert16.CleanRoom.Tools.MatchedThicknessPrefix
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RetestedRegularAnchors
import Hilbert16.FlagSequences.ExponentTransport
/-! # The earlier references of an actual completed regular retest

An ordinary regular suffix without adjustment retains every added
input. The matched exact original hits identify all other inputs.
Thus its actual earlier chart has the completed reference anchors
on the common completed clock. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:636–649,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W K : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual matching ancestor, its own start receipt and the
completed reference alignment are available before a new width. -/
theorem completed_anchor_recovery (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (dim : W.n = X.n) (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length)
    (noAdjust : Instruction.adjust ∉ B.changes.flatMap Change.instructions)
    (p : Retention W K) (s : ℕ → ℕ) (chron : p.chronological s)
    (primitive : ∃ (g : Retention W.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    ∃ (J : Endpoint source) (C : Segment X J K),
      C.retention.chronological C.clock ∧ p.sameInsertion C.retention ∧
      J.path.length + W.path.length = K.path.length + X.path.length ∧
      J.AnchorsKept K C.earlier ∧ J.n = K.n ∧
      (∀ c ∈ C.changes, c.Structural) ∧
      (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      ∀ᶠ a in atTop, C.clock (J.indexAt K C.earlier a) = B.index (s a) := by
  obtain ⟨J,C,ins,structural',valid,active',keep,clock,compare,literal,qchron,skip,receipt,lenJ,lenK⟩ :=
    B.replay_completed_prefix_with_alignment plain structural active p s chron primitive
  have no := no_adjust_of_retested_suffix B C receipt lenJ noAdjust
  have dimension : J.n = K.n := by
    have cardJ : X.n ≤ J.n := by simpa using Fintype.card_le_of_injective C.retention.ordinary C.retention.ordinary.injective
    have cardK : W.n ≤ K.n := by simpa using Fintype.card_le_of_injective p.ordinary p.ordinary.injective
    have same := ins.2.2.2
    omega
  have equal : ∀ᶠ a in atTop, C.input (K.anchors.point a) = X.anchors.point (C.index a) := by
    filter_upwards [compare K.anchors,clock,chron.1.2.1] with a cmp time proj
    have free : p.FreeAdmitted (K.anchors.point a) := by
      unfold Retention.FreeAdmitted
      rw [proj]
      exact ((W.field.core.real_domain_product _).mp (W.anchors.admissible _)).2
    rw [(cmp free).self_of_nhds,proj,time,hits.exact_hit]
  have anchors := anchorsKept_of_passive_regular_eventually C equal ins.2.2.1 dimension structural' keep no
  exact ⟨J,C,qchron,ins,by omega,anchors,dimension,structural',keep,clock⟩

#print axioms completed_anchor_recovery

end Hilbert16.CleanRoom.Segment
