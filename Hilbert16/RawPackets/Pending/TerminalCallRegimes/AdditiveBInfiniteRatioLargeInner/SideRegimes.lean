import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SegmentAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.TerminalMixedRatioRegimes
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Common independent rooms for two original additive segments

Compact selection retains the full signed endpoint profiles and actual
input states of each previously chosen source. The second selection
restricts the first room without changing either independent domain.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- Two admitted original segments with half-room margins acquire strict
ordinary limits on one common subsequence. Both rooms use the same source
kernels as the original transfers, on their whole independent domains. -/
theorem original_segment_pair_rooms
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    {w δl δr Ml Mr : ℝ} {χl χr : Space S.slow.count} {η : Space S.ordinaryDimension}
    {Rl : SegmentFieldRoom S w χl η δl Ml} (Ql : SegmentKernel Rl)
    {Rr : SegmentFieldRoom S w χr η δr Mr} (Qr : SegmentKernel Rr)
    (x : ℕ → Space a) (sl hl sr hr : ℕ → ℝ)
    (hclockl : Tendsto hl atTop atTop) (hclockr : Tendsto hr atTop atTop)
    (hpl : Tendsto (fun n => (segmentLayout C (x n) w (sl n) (hl n)).2.2.2.2)
      atTop (𝓝 (normalCenter S χl η δl Ml)))
    (hpr : Tendsto (fun n => (segmentLayout C (x n) w (sr n) (hr n)).2.2.2.2)
      atTop (𝓝 (normalCenter S χr η δr Mr)))
    (hsources : ∀ᶠ n in atTop,
      OriginalSegmentSourceFacts C Ql (x n) (sl n) (hl n) ∧
      OriginalSegmentSourceFacts C Qr (x n) (sr n) (hr n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Nonempty (LargeTerminalCallRoom Ql.call (fun n =>
        segmentPoint C (x (σ n)) w (sl (σ n)) (hl (σ n)))) ∧
      Nonempty (LargeTerminalCallRoom Qr.call (fun n =>
        segmentPoint C (x (σ n)) w (sr (σ n)) (hr (σ n)))) ∧
      ∀ᶠ n in atTop,
        OriginalSegmentSourceFacts C Ql (x (σ n)) (sl (σ n)) (hl (σ n)) ∧
        OriginalSegmentSourceFacts C Qr (x (σ n)) (sr (σ n)) (hr (σ n)) := by
  let zl := fun n => segmentPoint C (x n) w (sl n) (hl n)
  let zr := fun n => segmentPoint C (x n) w (sr n) (hr n)
  have hcl : Tendsto (fun n => (layerEquiv _ _ _ (zl n)).1) atTop atTop := by
    simpa only [zl, segmentPoint_layout, segmentLayout] using hclockl
  have hcr : Tendsto (fun n => (layerEquiv _ _ _ (zr n)).1) atTop atTop := by
    simpa only [zr, segmentPoint_layout, segmentLayout] using hclockr
  have hpl' : Tendsto (fun n => (layerEquiv _ _ _ (zl n)).2.2.2.2) atTop
      (𝓝 (normalCenter S χl η δl Ml)) := by
    simpa only [zl, segmentPoint_layout] using hpl
  have hpr' : Tendsto (fun n => (layerEquiv _ _ _ (zr n)).2.2.2.2) atTop
      (𝓝 (normalCenter S χr η δr Mr)) := by
    simpa only [zr, segmentPoint_layout] using hpr
  have hbl : ∀ᶠ n in atTop,
      ‖(layerEquiv _ _ _ (zl n)).2.1‖ ≤ Ql.room.amp / 2 ∧
      ‖(layerEquiv _ _ _ (zl n)).2.2.1‖ ≤ Ql.room.amp / 2 ∧
      |(layerEquiv _ _ _ (zl n)).2.2.2.1| ≤ Ql.room.inRad / 2 := by
    filter_upwards [hsources] with n hn
    simpa only [zl, segmentPoint_layout] using hn.1.2.2
  have hbr : ∀ᶠ n in atTop,
      ‖(layerEquiv _ _ _ (zr n)).2.1‖ ≤ Qr.room.amp / 2 ∧
      ‖(layerEquiv _ _ _ (zr n)).2.2.1‖ ≤ Qr.room.amp / 2 ∧
      |(layerEquiv _ _ _ (zr n)).2.2.2.1| ≤ Qr.room.inRad / 2 := by
    filter_upwards [hsources] with n hn
    simpa only [zr, segmentPoint_layout] using hn.2.2.2
  obtain ⟨σ, hσ, ⟨L⟩⟩ := Ql.subsequence_room zl hcl hpl' hbl
  obtain ⟨τ, hτ, R⟩ := Qr.subsequence_room (fun n => zr (σ n))
    (hcr.comp hσ.tendsto_atTop) (hpr'.comp hσ.tendsto_atTop)
    (hσ.tendsto_atTop.eventually hbr)
  exact ⟨fun n => σ (τ n), hσ.comp hτ, ⟨L.reindex τ hτ⟩, R,
    (hσ.comp hτ).tendsto_atTop.eventually hsources⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
