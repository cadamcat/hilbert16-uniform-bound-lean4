import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.EmptyRecords
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The common root clock of the composed physical history

Every segment reads the root indices through its actual start and
suffix clocks. The two paths of a matched composite calculation
therefore have the same physical time on their common tail.
Source: `05-elimination.tex:636–659,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source} (B : Segment X X Y) (G : Segment X J K) (S : Segment Y K E)

/-- The selected root indices already imply the common physical
clock of the two actual paths. -/
theorem composite_clock_eventually :
    ∀ᶠ a in atTop, (G.extend S.suffix).index a = (B.index ∘ S.index) a := by
  filter_upwards [(G.extend S.suffix).reference_clock,
    S.index_strict.tendsto_atTop.eventually B.reference_clock,S.reference_clock] with a first second third
  apply X.history.strict.injective
  change X.index ((G.extend S.suffix).index a) = X.index (B.index (S.index a))
  exact first.trans (third.symm.trans second.symm)

#print axioms composite_clock_eventually

end Hilbert16.CleanRoom.Segment
