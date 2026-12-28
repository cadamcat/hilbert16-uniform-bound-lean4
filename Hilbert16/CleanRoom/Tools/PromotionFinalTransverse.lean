import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The prescribed transverse value of the selected numerical flag

The final ordinary coordinate is retained from the physical
reference. On the common composed clock its numerical value is
exactly the signed original transverse height.
Source: `05-elimination.tex:120–135,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V G D : Endpoint source} {B : Segment X I V} {δ : NumericalWidth} {v : ℕ → ℕ}
  (S : PhysicalLowerPlan (G := G) B δ v) (sec : SectionOf G D)

/-- The last ordinary coordinate of the calibrated expansion is
the prescribed physical value on its reference clock. -/
theorem transverse_of_physical_reference {w : ℕ → ℝ}
    (signed : ∀ a, G.anchors.point a sec.transverseIndex = w (B.clock (v a)))
    (i : ℕ) (j : Fin S.physical.extension.ordinaryCount)
    (last : j.val = S.lower.extension.ordinaryCount) :
    S.physical.extension.flag.ordinary (S.time i) j = w (B.clock (S.lower.extension.subsequence i)) := by
  let z := Fin.cast sec.1.symm (Fin.last D.n)
  have retained : S.physical.extension.retainedOrdinary z = j := by
    apply Fin.ext
    rw [S.physical.retained]
    have dim := S.ordinaryCount
    have old := sec.1
    have bound : G.n ≤ S.physical.extension.ordinaryCount := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding S.physical.extension.retainedOrdinary
    change S.physical.extension.ordinaryCount-G.n+D.n = j.val
    omega
  have read := S.physical.extension.retained_values (S.time i) z
  rw [retained] at read
  change S.physical.extension.flag.ordinary (S.time i) j =
    G.anchors.point (S.physical.extension.subsequence (S.time i)) sec.transverseIndex at read
  exact read.trans ((signed _).trans (congrArg w (congrArg B.clock (congrFun S.clock.symm i))))

#print axioms transverse_of_physical_reference

end Hilbert16.CleanRoom.FloorPlan
