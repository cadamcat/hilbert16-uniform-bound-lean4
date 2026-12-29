import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorForwardStrip
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.TerminalAtlas.Pending.InitialChartData.FamilyOrderData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ForwardFamilyOrderData
/-! # The retained ordinary inputs at later Taylor orders -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Set

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {R : PacketRequest m n k b} {t : ℕ → PacketTest F n b R}
  {N J : ℕ} {width : ℝ} {ι : Type}

/-- The literal forward order data retain the common first derivative bound
from the working anchors on the same unit strip. -/
theorem ForwardFamilyOrderData.ordinaryUnitStrip (D : ForwardFamilyOrderData E t N J width) :
    OrdinaryForwardUnitStrip (fun i => (t i).ordinary) (fun i => (t i).workingAnchor) := by
  refine ⟨0, D.derivativeBound, le_rfl, D.derivativeBound_nonnegative, ?_⟩
  intro i z front thin
  have after : (t i).workingAnchor ≤ z.re := by simpa using front
  exact ⟨D.ordinary_forward i z after thin, D.derivative i z after thin⟩

/-- The original full-strip data also supply the common forward bound. -/
theorem FamilyOrderData.ordinaryUnitStrip (D : FamilyOrderData E t N J width) :
    OrdinaryForwardUnitStrip (fun i => (t i).ordinary) (fun i => (t i).workingAnchor) := by
  refine ⟨0, D.derivativeBound, le_rfl, D.derivativeBound_nonnegative, ?_⟩
  intro i z _ thin
  exact ⟨by rw [D.ordinary_domain i]; exact thin, D.derivative i z thin⟩

end Hilbert16.TerminalAtlas.InitialChartData
