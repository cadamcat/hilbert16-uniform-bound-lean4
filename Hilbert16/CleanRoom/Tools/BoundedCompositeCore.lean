import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.ReplayedOnBlock
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
/-! # The fixed bounded prefix replayed on the block of the smaller family

In the coarse mode of the bounded case the fixed prefix is a plain calculation
from the active chart followed by a closed lift, and the smaller family at the
end of the lift has a closed block. The plain calculation is replayed on the
closed start of the lift, and followed by the lift it is one calculation from
the active chart to the end of the lift. That calculation is replayed on the
closed start of the smaller block, and followed by the smaller block it is one
calculation from the active chart, whose start is closed, passive and without
quiet stores, and whose index is that of the plain calculation after those of
the lift and of the smaller block.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The plain prefix `C`, the closed lift `VV` and the closed block `B` of the
smaller family composed into one calculation from the chart of `C`: the
replay `R₁` of `C` on the start of the lift, the replay `R₂` of `R₁` followed by
the lift on the start of `B`, and `R₂` followed by `B`.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,793–816`. -/
theorem bounded_composite_core (solved : SolvedRoomCofinal source)
    {X W' U' D : Endpoint source} (C : Segment X X W') (plain : C.Plain)
    (VV : Segment W' U' D) (closedV : VV.retention.Closed VV.clock) (quietV : VV.retention.NoQuietStores)
    {I' V' : Endpoint source} (B : Segment D I' V') (closedB : B.retention.Closed B.clock)
    (quietB : B.retention.NoQuietStores) :
    ∃ (X' : Endpoint source) (q₁ : Retention X X') (t₁ : ℕ → ℕ) (R₁ : Segment X X' U')
      (J : Endpoint source) (q₂ : Retention X' J) (t₂ : ℕ → ℕ) (R₂ : Segment X J I'),
      q₁.Closed t₁ ∧ VV.retention.sameInsertion q₁ ∧ VV.retention.SlotsAlong q₁ ∧
      R₁.retention = C.retention.compose q₁ ∧ R₁.clock = C.clock ∘ t₁ ∧
      VV.retention.ReplayedBy VV.clock q₁ C R₁ ∧
      q₂.Closed t₂ ∧ B.retention.sameInsertion q₂ ∧ B.retention.SlotsAlong q₂ ∧
      R₂.retention = (R₁.extend VV.suffix).retention.compose q₂ ∧
      R₂.clock = (R₁.extend VV.suffix).clock ∘ t₂ ∧
      B.retention.ReplayedBy B.clock q₂ (R₁.extend VV.suffix) R₂ ∧
      (R₂.extend B.suffix).retention.Closed (R₂.extend B.suffix).clock ∧
      (R₂.extend B.suffix).retention.NoQuietStores ∧ (R₂.extend B.suffix).retention.Passive ∧
      ∀ᶠ a in atTop, (R₂.extend B.suffix).index a = C.index (VV.index (B.index a)) := by
  have closedC : C.retention.Closed C.clock := by
    rw [plain.1, plain.2]
    exact .unchanged X
  have quietC : C.retention.NoQuietStores := by
    rw [plain.1]
    exact Retention.identity_noQuietStores X
  obtain ⟨X', _, q₁, t₁, R₁, closed₁, _, ins₁, slots₁, _, _, _, ret₁, clock₁, _, rep₁, closedW, quietW, _,
    index₁⟩ := C.replayed_on_block solved closedC quietC VV closedV quietV
  obtain ⟨J, _, q₂, t₂, R₂, closed₂, _, ins₂, slots₂, _, _, _, ret₂, clock₂, _, rep₂, closedX, quietX, passX,
    index₂⟩ := (R₁.extend VV.suffix).replayed_on_block solved closedW quietW B closedB quietB
  refine ⟨X', q₁, t₁, R₁, J, q₂, t₂, R₂, closed₁, ins₁, slots₁, ret₁, clock₁, rep₁, closed₂, ins₂, slots₂,
    ret₂, clock₂, rep₂, closedX, quietX, passX, ?_⟩
  have tend : Tendsto B.index atTop atTop := by
    have hB : StrictMono B.index :=
      closedB.strictMono.comp (Endpoint.indexAt_strictMono B.earlier)
    exact hB.tendsto_atTop
  filter_upwards [index₂, tend.eventually index₁] with a h₂ h₁
  rw [h₂, h₁]

#print axioms bounded_composite_core

end Hilbert16.CleanRoom
