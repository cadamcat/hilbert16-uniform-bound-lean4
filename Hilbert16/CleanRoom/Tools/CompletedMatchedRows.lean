import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.CompletedLocalSaturation
/-! # The retained inserted rows of a complete matched history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

/-- The extra ordinary block stays fixed through every matched step.
A row with an ordinary representative on that block at the primitive
therefore retains it along every admitted regime of the completed
matched start. -/
theorem completed_rows_along (B : Segment X I E) (chron : B.retention.chronological B.clock)
    (rows : ∀ i, i ∉ range B.retention.node → i ∉ range I.F.freeNode →
      ∃ f : Space (I.n-X.n) → ℝ, AnalyticAt ℝ f 0 ∧ EndRow I.first (I.n-X.n) f i.val) :
    ∀ i, i ∉ range B.retention.node → i ∉ range I.F.freeNode →
      ∃ f : Space (I.n-X.n) → ℝ, AnalyticAt ℝ f 0 ∧ RowAlong I.field.core (I.n-X.n) f i := by
  intro i fresh dep
  obtain ⟨f,an,start⟩ := rows i fresh dep
  exact ⟨f,an,StageChain.rows_kept I.history.chain chron.keeps start i rfl dep⟩

#print axioms completed_rows_along

end Hilbert16.CleanRoom.Segment
