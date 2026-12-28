import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Transfers
/-! # Family coverage under a joint frame plan -/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Apply context family coverage to `reroomFamilyDown Tf (hl R)` and the same chart
room witnesses. This changes only the ordinary-room and side-weight guards of each test; every
field read by `ChartTestRooms` and `ChartRawCovered` is unchanged. Retain exactly the context
threshold, comparisons and member coverage, with no new evaluation or control premise.
Source: `04-calculus.tex:46–88`; `08-mixed.tex:1227–1246`. -/
theorem jointFamilyCoverage
    {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    {β : Type} [Fintype β] {C₀ : PacketCore (FlagLift F) F n b}
    {M : β → PacketCore (FlagLift F) F n b}
    {plan₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₀ R}
    {O : PacketRequest m n k b → OrdinaryRoom n b} {w : PacketRequest m n k b → ℝ}
    (hs : ∀ R, (O R).smaller ⊆ (plan₀ R).working.ordinary.smaller)
    (hl : ∀ R, (O R).larger ⊆ (plan₀ R).working.ordinary.larger)
    (hcov₀ : ∀ (R : PacketRequest m n k b) {ι : Type}
        (Tf : ControlledPacketTests F b (plan₀ R).working ι),
      (∀ i, ChartTestRooms E (Tf.test i)) →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ i, ChartRawCovered C₀.toPacketAtlas (Tf.test i) H) :
    ∀ (R : PacketRequest m n k b) {ι : Type}
        (Tf : ControlledPacketTests F b
          (roomPlan C₀ M R (plan₀ R) (O R) (hs R) (hl R) (w R)).working ι),
      (∀ i, ChartTestRooms E (Tf.test i)) →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ i, ChartRawCovered (jointFrameCore C₀ M).toPacketAtlas (Tf.test i) H := by
  intro R ι Tf hrooms
  obtain ⟨H, hcomp, hcov⟩ := hcov₀ R (reroomFamilyDown Tf (hl R)) hrooms
  exact ⟨H, hcomp, hcov⟩

end Hilbert16.RawPackets
