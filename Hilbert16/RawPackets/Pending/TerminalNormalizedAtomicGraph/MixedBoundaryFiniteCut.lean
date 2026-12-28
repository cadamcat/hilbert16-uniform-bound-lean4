import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # One fixed cut admits the original whole middle path to the chosen source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryFiniteSource D limit)

namespace MixedBoundaryFiniteSource

theorem clock_large (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    Tendsto (fun n => F.clock (sequence (F.index n))) atTop atTop :=
  F.normalization.clock_large _ (large.comp F.index_strictMono.tendsto_atTop)

theorem parameter_limit (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) (A : ℝ) :
    Tendsto (fun n => mixedIntegerParameter (F.shift A (sequence (F.index n)))
      (D.parameters (sequence (F.index n)))) atTop
      (𝓝 (F.fieldRoom.integerSpec F.normalization).base.parameterCenter) := by
  exact mixedIntegerParameter_tendsto
    (F.parameters_limit.comp F.interior.strictMono.tendsto_atTop)
    (layer_middle_clock_and_shift_limits _ (F.clock_large large) A).2

/-- The source is already fixed when the cut is chosen. The same cut
controls all independent old amplitudes and the entire old middle path.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem fixed_cut (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    ∃ A : ℝ, 0 < A ∧ C.amplitude*Real.exp (-A) < F.source.room.amp/2 ∧
      ∀ᶠ n in atTop,
        let x := sequence (F.index n)
        let δ := F.shift A x
        0 ≤ δ ∧ δ < 1/2 ∧
        ∀ t ∈ Icc δ (1-δ), |K.solution x t-F.interior.center| < F.source.room.inRad/2 := by
  obtain ⟨B,hB,hstates⟩ := F.interior.interior (F.source.room.inRad/2) (half_pos F.source.room.inRad_pos)
  have hexp : Tendsto (fun A : ℝ => C.amplitude*Real.exp (-A)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C.amplitude)).mul
      Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨A,hBA,hsmall⟩ := ((eventually_ge_atTop B).and
    (hexp.eventually (Iio_mem_nhds (half_pos F.source.room.amp_pos)))).exists
  have hA := hB.trans_le hBA
  have hscale : (1 : ℝ) ≤ (F.normalization.scale : ℝ) := by exact_mod_cast F.normalization.scale_positive
  have hδ := (layer_middle_clock_and_shift_limits _ (F.clock_large large) A).2.eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  refine ⟨A,hA,hsmall,?_⟩
  filter_upwards [hstates,hδ] with n hn hcut
  let x := sequence (F.index n)
  have hL : 0 < (C.layout x).1 := ((C.admitted _).mp (admitted _)).1
  have hq : 0 < F.clock x := F.normalization.clock_positive hL
  have hnonneg : 0 ≤ F.shift A x := div_nonneg hA.le hq.le
  have helapsed : B ≤ (C.layout x).1*F.shift A x := by
    have heq : (C.layout x).1*F.shift A x = A*(F.normalization.scale : ℝ) := by
      dsimp only [shift,clock,MixedChargeNormalization.clock]
      field_simp
      <;> ring
    rw [heq]
    exact hBA.trans (le_mul_of_one_le_right hA.le hscale)
  refine ⟨hnonneg,hcut,?_⟩
  intro t ht
  apply hn t ⟨hnonneg.trans ht.1,by linarith only [ht.2,hnonneg]⟩
  · exact helapsed.trans (mul_le_mul_of_nonneg_left ht.1 hL.le)
  · exact helapsed.trans (mul_le_mul_of_nonneg_left (by linarith only [ht.2]) hL.le)

end MixedBoundaryFiniteSource
end Hilbert16.RawPackets
