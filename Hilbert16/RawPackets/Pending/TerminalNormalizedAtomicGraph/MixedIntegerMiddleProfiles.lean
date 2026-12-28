import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOriginalField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
/-! # Exact shifted middle profiles with the same rational charge scale -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem mixedIntegerParameter_tendsto {p : ℕ} {ξ : ℕ → Space p} {δ : ℕ → ℝ}
    {ξ₀ : Space p} {δ₀ : ℝ} (hξ : Tendsto ξ atTop (𝓝 ξ₀)) (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n => mixedIntegerParameter (δ n) (ξ n)) atTop (𝓝 (mixedIntegerParameter δ₀ ξ₀)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa only [mixedIntegerParameter, Fin.cons_zero] using hδ
  · simpa only [mixedIntegerParameter, Fin.cons_succ] using tendsto_pi_nhds.mp hξ j

def mixedIntegerMiddleArguments {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A : ℝ) (x : Space a) (s y : ℝ) :
    MixedIntegerPoint S ℝ :=
  mixedIntegerPack S s
    (layerProfiles N.left (N.clock (C.layout x).1-2*A) s
      (layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout x).2.2.1)))
    (layerProfiles N.right (N.clock (C.layout x).1-2*A) (1-s)
      (layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1))) y
    (mixedIntegerParameter (A/N.clock (C.layout x).1) (mixedBoundedWParameters C x))

/-- Both reanchored endpoints use q-2A and the SAME fixed charge lists.
The shift is an independent ordinary argument until this exact identity.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedIntegerMiddleArguments_gauge {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A : ℝ) (x : Space a) (s y : ℝ)
    (hL : (C.layout x).1 ≠ 0) :
    mixedIntegerToGauge S (mixedIntegerMiddleArguments C N A x s y) =
      mixedBoundedWPack S (layerMiddleTime (A/N.clock (C.layout x).1) s) y
        (mixedBoundedWFastProfiles S.left (C.layout x).1
          (layerMiddleTime (A/N.clock (C.layout x).1) s) (C.layout x).2.2.1)
        (mixedBoundedWFastProfiles S.right (C.layout x).1
          (1-layerMiddleTime (A/N.clock (C.layout x).1) s) (C.layout x).2.2.2.1)
        (mixedBoundedWParameters C x) := by
  have hq : N.clock (C.layout x).1 ≠ 0 :=
    div_ne_zero hL (Nat.cast_ne_zero.mpr N.scale_positive.ne')
  rw [mixedIntegerMiddleArguments, mixedIntegerToGauge_pack]
  change mixedBoundedWPack S (layerMiddleTime _ s) y _ _ _ = _
  rw [← layerProfiles_middle_reanchor N.left A _ s _ hq,
    ← layerProfiles_middle_reanchor N.right A _ (1-s) _ hq,
    ← layerMiddleTime_complement, N.left_profiles, N.right_profiles]

/-- Every fixed cut has a divergent residual clock and a convergent
ordinary parameter tuple with independent shift tending to zero.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem MixedChargeNormalization.original_middle_limits {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (sequence : ℕ → Space a)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (ξ : Space (mixedBoundedWParameterCount S))
    (hξ : Tendsto (fun n => mixedBoundedWParameters C (sequence n)) atTop (𝓝 ξ)) (A : ℝ) :
    Tendsto (fun n => N.clock (C.layout (sequence n)).1-2*A) atTop atTop ∧
      Tendsto (fun n => mixedIntegerParameter (A/N.clock (C.layout (sequence n)).1)
        (mixedBoundedWParameters C (sequence n))) atTop (𝓝 (mixedIntegerParameter 0 ξ)) := by
  obtain ⟨hq, hδ⟩ := layer_middle_clock_and_shift_limits _ (N.clock_large _ large) A
  exact ⟨hq, mixedIntegerParameter_tendsto hξ hδ⟩

end Hilbert16.RawPackets
