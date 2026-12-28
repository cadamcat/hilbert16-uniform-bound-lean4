import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set

/-- A zero central value at the selected lift gives a zero value of the real field.
Source: `03-separation.tex:222–227`; `05-elimination.tex:1106–1135`. -/
theorem PacketTargets.value_zero_of_centralValue_zero
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {R : PacketRequest m n k b}
    (T : PacketTargets P.core R) (q : ℕ)
    (h0 : (T.central q).value = 0) : P.value (T.point q) = 0 := by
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
  have hPv : ((P.value (T.point q) : ℝ) : ℂ) = 0 := by
    rw [← P.actual (T.point q) hx, ← heq]
    exact h0
  exact_mod_cast hPv

#print axioms PacketTargets.value_zero_of_centralValue_zero

end Hilbert16.Blueprint.Elimination
