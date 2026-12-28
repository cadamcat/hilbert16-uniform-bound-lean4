import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `PacketTargets.value_zero_of_actualValue_zero`

One declaration of `Hilbert16.Blueprint.Elimination.ExactZeroCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

/-- Vanishing target actual values vanish as real field values at the target
points. Source: `03-separation.tex:222–227`; `05-elimination.tex:1106–1135`. -/
theorem PacketTargets.value_zero_of_actualValue_zero
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {R : PacketRequest m n k b}
    (T : PacketTargets P.core R) (q : ℕ)
    (h0 : T.actualValue q = 0) : P.value (T.point q) = 0 := by
  have hx : T.point q ∈ P.core.realDomain := T.point_admissible q
  have htag : P.core.central.tag (T.central q).representative =
      P.core.central.tag (P.core.realCentral (T.point q) hx).representative := by
    rw [(T.central q).same_lift,
      (P.core.realCentral (T.point q) hx).same_lift, T.lift_real]
  have hmem : (fun j => ((T.point q j : ℝ) : ℂ)) ∈
      P.core.central.domain (T.central q).representative ∩
        P.core.central.domain
          (P.core.realCentral (T.point q) hx).representative :=
    ⟨(T.central q).contains, (P.core.realCentral (T.point q) hx).contains⟩
  have heq : (T.central q).value = (P.core.realCentral (T.point q) hx).value :=
    P.core.central.overlap _ _ htag hmem
  have h0' : (T.central q).value = 0 := h0
  have hPv : ((P.value (T.point q) : ℝ) : ℂ) = 0 := by
    rw [← P.actual (T.point q) hx, ← heq]
    exact h0'
  exact_mod_cast hPv
