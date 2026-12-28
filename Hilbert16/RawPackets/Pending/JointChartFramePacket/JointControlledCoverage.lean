import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PacketTestControls
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Transfers
/-! # Controlled coverage under a joint frame plan -/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Apply the context coverage at the same request, constant, power and modulus.
Pass each test through `reroomTestDown T (hl R)`. Its path, ordinary test and geometry are unchanged,
so `PacketTestControls`, `ChartTestRooms` and the raw coverage conclusion are unchanged. Use exactly
the context threshold and comparisons; no test, control or evaluation is produced by this transfer.
Source: `04-calculus.tex:46–88`; `08-mixed.tex:1227–1246`. -/
theorem jointControlledCoverage
    {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    {β : Type} [Fintype β] {C₀ : PacketCore (FlagLift F) F n b}
    {M : β → PacketCore (FlagLift F) F n b}
    {plan₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₀ R}
    {O : PacketRequest m n k b → OrdinaryRoom n b} {w : PacketRequest m n k b → ℝ}
    (hs : ∀ R, (O R).smaller ⊆ (plan₀ R).working.ordinary.smaller)
    (hl : ∀ R, (O R).larger ⊆ (plan₀ R).working.ordinary.larger)
    {box : Set (ComplexSpace n)}
    (hcov₀ : ∀ (R : PacketRequest m n k b) (M_const : ℝ) (p : ℕ)
        (εm : VanishingModulus),
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b (plan₀ R).working,
          Hilbert16.MixedLayers.PacketTestControls E.background box M_const p εm T →
          ChartTestRooms E T → ChartRawCovered C₀.toPacketAtlas T H) :
    ∀ (R : PacketRequest m n k b) (M_const : ℝ) (p : ℕ) (εm : VanishingModulus),
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b
          (roomPlan C₀ M R (plan₀ R) (O R) (hs R) (hl R) (w R)).working,
          Hilbert16.MixedLayers.PacketTestControls E.background box M_const p εm T →
          ChartTestRooms E T → ChartRawCovered (jointFrameCore C₀ M).toPacketAtlas T H := by
  intro R M_const p εm
  obtain ⟨H, hcomp, hcov⟩ := hcov₀ R M_const p εm
  exact ⟨H, hcomp, fun T hctrl hrooms =>
    hcov (reroomTestDown T (hl R)) hctrl hrooms⟩

end Hilbert16.RawPackets
