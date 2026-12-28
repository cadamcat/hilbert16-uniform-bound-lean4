import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Late threshold dominance past the working cut -/

set_option autoImplicit false

namespace Hilbert16.Separation

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- At the worked points of a selected history family, its forward
clock-free threshold receipt applies directly from the working cut.
Source: `03-separation.tex:91–112,1335–1392`, `04-calculus.tex:59–70`. -/
theorem lateFarDominance_atWorkingCut (S : ControlledHistoryFamily D R)
    (far : RateThreshold m) : LateFarDominance S.family far := by
  intro H hH gate
  obtain ⟨N, late⟩ := S.forward H hH gate (R.backstep + 1) le_rfl
  refine ⟨N, fun q hq u started _ => late q hq u ?_⟩
  rw [(S.family.test q).geometry_backstep] at started
  linarith

#print axioms lateFarDominance_atWorkingCut

end Hilbert16.Separation
