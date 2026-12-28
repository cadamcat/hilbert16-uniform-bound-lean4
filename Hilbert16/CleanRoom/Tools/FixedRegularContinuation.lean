import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedReplayHits
import Hilbert16.CleanRoom.Tools.FixedRegularReplay
/-! # The regular continuation of a fixed matched starting chart

The active prefix is already chosen. Its chronological replay must
continue the actual matched starting chart, keeping the supplied
added-input room. A subsequent common product cut gives the exact
old values throughout the retested room, before computing a width
and a thickness. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:495–506,636–649,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The matched regular replay continues the chosen initial
history, including the actual common anchor and the added room. -/
def FixedRegularContinuation (source : RootCertificate P A) : Prop :=
  ∀ (X W J : Endpoint source) (B : Segment X X W) (plain : B.Plain) (hits : B.Hits),
    W.n = X.n → 0 < B.shape.length → (∀ c ∈ B.changes, c.Structural) →
    ∀ (p : Retention X J) (t v : ℕ → ℕ), p.Starts t → StrictMono v → t = B.index ∘ v →
    ∀ (ρ : ℕ → ℝ) (pw : ℕ), (∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) →
      Tendsto ρ atTop (𝓝 0) → RoomIn J.anchors.point ρ pw (frozenSlice p.free J.anchors.point) J.field.core.realDomain →
      Reached source fun K => ∃ (g : Retention W K) (s : ℕ → ℕ) (earlier : J.Earlier K),
        J.path.length + W.path.length = K.path.length + X.path.length ∧
        g.chronological s ∧ g.sameInsertion p ∧
        (∃ (q : Retention W.first K.first) (u : ℕ → ℕ), q.Primitive u ∧ g.sameInsertion q) ∧
        J.AnchorsKept K earlier ∧
        ∃ power : ℕ, 1 ≤ power ∧ RoomIn K.anchors.point (ρ ∘ J.indexAt K earlier) power
          (frozenSlice g.free K.anchors.point) K.field.core.realDomain

end Hilbert16.CleanRoom.InductionCases
