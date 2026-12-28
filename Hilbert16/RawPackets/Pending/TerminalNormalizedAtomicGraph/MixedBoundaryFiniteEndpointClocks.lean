import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
/-! # Finite endpoint clock limits retain the same shifted source and cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryFiniteSource D limit)

namespace MixedBoundaryFiniteSource

theorem endpoint_length (A : ℝ) {x : Space a} (hx : x ∈ K.domain) :
    (D.arguments x).1*F.shift A x = A*(F.normalization.scale : ℝ) := by
  have hL : (C.layout x).1 ≠ 0 := ((C.admitted x).mp hx).1.ne'
  have hs : (F.normalization.scale : ℝ) ≠ 0 := by exact_mod_cast F.normalization.scale_positive.ne'
  change (C.layout x).1*(A/((C.layout x).1/(F.normalization.scale : ℝ))) = _
  field_simp [hL,hs]
  <;> ring

theorem endpoint_clock_limits
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) (A : ℝ) :
    Tendsto (fun n => F.shift A (sequence (F.index n))) atTop (𝓝 0) ∧
    Tendsto (fun n => (D.arguments (sequence (F.index n))).2.1*F.shift A (sequence (F.index n)))
      atTop (𝓝 0) := by
  have hshift := (layer_middle_clock_and_shift_limits _ (F.clock_large large) A).2
  have hsecond : Tendsto (fun n => (D.arguments (sequence (F.index n))).2.1) atTop (𝓝 F.second) :=
    F.second_limit.comp F.interior.strictMono.tendsto_atTop
  exact ⟨hshift,by simpa only [mul_zero] using! hsecond.mul hshift⟩

theorem endpoint_shifts {A : ℝ} (hA : 0 ≤ A)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    ∀ᶠ n in atTop, F.shift A (sequence (F.index n)) ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [(F.endpoint_clock_limits large A).1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with n hn
  exact ⟨div_nonneg hA (F.normalization.clock_positive ((C.admitted _).mp (admitted _)).1).le,hn.le⟩

end MixedBoundaryFiniteSource
end Hilbert16.RawPackets
