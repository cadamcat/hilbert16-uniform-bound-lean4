import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerIndependentField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerOriginalFieldBounds
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripProfiles
import Hilbert16.TerminalAnnuli.LayerField
/-! # Uniform approximation of the actual middle trajectory by the base field -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- The middle forcing is bounded by a constant times q exp(-A), on the
whole independent state interval. At a logarithmic cut this error vanishes.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem layer_middle_unforced_error {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (r : ℝ) (hr : 0 < r) (hrS : r < S.base.stateBound) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ x ∈ K.domain, ∀ A : ℝ, 0 ≤ A → 2 * A ≤ (C.layout x).1 →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| ≤ r →
        |layerMiddleField S (layerMiddleOriginalParameters C A x, s, z) -
          layerBaseField S (((C.layout x).2.2.2.2, A / (C.layout x).1), s, z)| ≤
          N * ((C.layout x).1 * Real.exp (-A)) := by
  obtain ⟨L, B, hL, hB, hb⟩ := layer_independent_amplitude_bounds C r hr hrS
  refine ⟨2 * L * C.amplitude, mul_nonneg (mul_nonneg (by norm_num) hL) C.amplitude_positive.le, ?_⟩
  intro x hx A hA hAq s hs z hz
  have h := (C.admitted x).mp hx
  have hq : 0 < (C.layout x).1 := C.threshold_positive.trans h.1
  let e₀ := layerProfiles S.left A 1 (C.layout x).2.1
  let d₀ := layerProfiles S.right A 1 (C.layout x).2.2.1
  let e := layerProfiles S.left ((C.layout x).1 - 2 * A) s e₀
  let d := layerProfiles S.right ((C.layout x).1 - 2 * A) (1 - s) d₀
  have he₀ : ‖e₀‖ ≤ C.amplitude := (layerProfiles_norm_le _ _ _ _ hA zero_le_one).trans h.2.1.le
  have hd₀ : ‖d₀‖ ≤ C.amplitude := (layerProfiles_norm_le _ _ _ _ hA zero_le_one).trans h.2.2.1.le
  have he : ‖e‖ ≤ ‖e₀‖ := layerProfiles_norm_le _ _ _ _ (sub_nonneg.mpr hAq) hs.1
  have hd : ‖d‖ ≤ ‖d₀‖ := layerProfiles_norm_le _ _ _ _ (sub_nonneg.mpr hAq) (sub_nonneg.mpr hs.2)
  have hedecay : ‖e‖ ≤ C.amplitude * Real.exp (-A) :=
    (he.trans (layerProfiles_norm_le_exponential S.left A (C.layout x).2.1 hA)).trans
      (mul_le_mul_of_nonneg_right h.2.1.le (Real.exp_nonneg _))
  have hddecay : ‖d‖ ≤ C.amplitude * Real.exp (-A) :=
    (hd.trans (layerProfiles_norm_le_exponential S.right A (C.layout x).2.2.1 hA)).trans
      (mul_le_mul_of_nonneg_right h.2.2.1.le (Real.exp_nonneg _))
  have htime := layerMiddleTime_original_mem C A hA x hx hAq s hs
  have hfield := (hb e d (C.layout x).2.2.2.2 (layerMiddleTime (A / (C.layout x).1) s) z
    (he.trans he₀) (hd.trans hd₀) h.2.2.2.2.le htime hz).2
  have hid : layerMiddleField S (layerMiddleOriginalParameters C A x, s, z) -
      layerBaseField S (((C.layout x).2.2.2.2, A / (C.layout x).1), s, z) =
      ((C.layout x).1 - 2 * A) * layerIndependentField S
        ((0, e, d, S.base.stateCenter, (C.layout x).2.2.2.2), layerMiddleTime (A / (C.layout x).1) s, z) := by
    rw [layerBaseField_formula, layerIndependentField_formula]
    simp only [layerMiddleField, layerMiddleBaseArgument, layerMiddleArgument, layerMiddleOriginalParameters, e, d, e₀, d₀]
    ring
  rw [hid, abs_mul, abs_of_nonneg (sub_nonneg.mpr hAq)]
  calc
    _ ≤ ((C.layout x).1 - 2 * A) * (L * (‖e‖ + ‖d‖)) :=
      mul_le_mul_of_nonneg_left hfield (sub_nonneg.mpr hAq)
    _ ≤ (C.layout x).1 * (L * (‖e‖ + ‖d‖)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hL (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ ≤ (C.layout x).1 * (L * (2 * C.amplitude * Real.exp (-A))) := by
      apply mul_le_mul_of_nonneg_left ?_ hq.le
      apply mul_le_mul_of_nonneg_left ?_ hL
      linarith
    _ = _ := by ring

end Hilbert16.RawPackets
