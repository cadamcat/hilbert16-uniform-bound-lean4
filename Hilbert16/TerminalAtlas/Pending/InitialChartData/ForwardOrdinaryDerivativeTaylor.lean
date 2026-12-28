import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorForwardStrip
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.Pending.InitialChartData.FamilyOrderData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ForwardFamilyOrderData
/-! # The retained ordinary inputs at later Taylor orders -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Set

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {R : PacketRequest m n k b} {t : ℕ → PacketTest F n b R}
  {N J : ℕ} {width : ℝ} {ι : Type}

/-- The forward order data already bound ordinary derivatives on the unit
strip from the old working anchors. The same ordinary functions serve at
every finite Taylor order wherever the later rooms leave a fixed margin. -/
theorem ForwardFamilyOrderData.ordinaryDerivativeTaylor
    (D : ForwardFamilyOrderData E t N J width) (index : ι → ℕ)
    (room : ι → Bool → Fin m → Set ℂ) (M : ℕ)
    (margin : ∀ i sign j z, z ∈ room i sign j →
      (t (index i)).workingAnchor + 1 ≤ z.re ∧ |z.im| ≤ 1 / 2) :
    OrdinaryDerivativeTaylor (fun i => (t (index i)).ordinary) room M :=
  OrdinaryDerivativeTaylor.of_forwardUnitStrip (fun i => (t i).ordinary) index room
    (fun i => (t i).workingAnchor) M D.derivativeBound_nonnegative
    D.ordinary_forward D.derivative margin

/-- Earlier data on the whole unit strip give the same higher-order control on
later rooms through the original tests. -/
theorem FamilyOrderData.ordinaryDerivativeTaylor (D : FamilyOrderData E t N J width)
    (index : ι → ℕ) (room : ι → Bool → Fin m → Set ℂ) (M : ℕ)
    (margin : ∀ i sign j z, z ∈ room i sign j →
      (t (index i)).workingAnchor + 1 ≤ z.re ∧ |z.im| ≤ 1 / 2) :
    OrdinaryDerivativeTaylor (fun i => (t (index i)).ordinary) room M :=
  OrdinaryDerivativeTaylor.of_forwardUnitStrip (fun i => (t i).ordinary) index room
    (fun i => (t i).workingAnchor) M D.derivativeBound_nonnegative
    (fun i z _ hz => by rw [D.ordinary_domain i]; exact hz)
    (fun i z _ hz => D.derivative i z hz) margin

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

#print axioms ForwardFamilyOrderData.ordinaryDerivativeTaylor
#print axioms FamilyOrderData.ordinaryDerivativeTaylor
#print axioms ForwardFamilyOrderData.ordinaryUnitStrip
#print axioms FamilyOrderData.ordinaryUnitStrip

end Hilbert16.TerminalAtlas.InitialChartData
