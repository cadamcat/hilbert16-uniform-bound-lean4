import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWActualDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
/-! # Exact original generators after rational charge normalization -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

theorem MixedBoundedWFieldRoom.integerField_realValue {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) (x : MixedIntegerPoint S ℝ) :
    (R.integerField N).realValue x = (N.scale : ℝ) * R.field.realValue (mixedIntegerToGauge S x) := by
  change ((N.scale : ℂ) * R.field.value (mixedIntegerToGauge S (complexify x))).re = _
  rw [mixedIntegerToGauge_real, Complex.mul_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  rfl

theorem MixedBoundedWFieldRoom.integerField_realValue_pack {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) (t y δ : ℝ) (E : Space S.left.count) (H : Space S.right.count)
    (α : Space (mixedBoundedWParameterCount S)) :
    (R.integerField N).realValue (mixedIntegerPack S t E H y (mixedIntegerParameter δ α)) =
      (N.scale : ℝ) * R.field.realValue (mixedBoundedWPack S (δ+(1-2*δ)*t) y E H α) := by
  rw [R.integerField_realValue, mixedIntegerToGauge_pack]

/-- These are the actual independent integer-charge arguments at the
old physical time. The old coefficient copies are retained in addition
to the new fast amplitude copies.
Source: 10-terminal.tex:846–945,1085–1105. -/
def mixedIntegerOriginalArguments {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (v : ℝ) (x : Space a) (t z : ℝ) :
    MixedIntegerPoint S ℝ :=
  mixedIntegerPack S t
    (layerProfiles N.left (N.clock (C.layout x).1) t (mixedPositiveAmplitudes S.left (C.layout x).2.2.1))
    (layerProfiles N.right (N.clock (C.layout x).1) (1-t) (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1))
    ((if S.damped then Real.exp ((C.layout x).2.1*t) else 1)*z-v)
    (mixedIntegerParameter 0 (mixedBoundedWParameters C x))

theorem mixedIntegerOriginalArguments_gauge {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (v : ℝ) (x : Space a) (t z : ℝ) :
    mixedIntegerToGauge S (mixedIntegerOriginalArguments C N v x t z) =
      mixedBoundedWActualArguments C v x t z := by
  rw [mixedIntegerOriginalArguments, mixedIntegerToGauge_pack, N.left_profiles, N.right_profiles]
  simp only [mul_zero, sub_zero, one_mul, zero_add]
  rfl

/-- The exact old generator has the integer-charge clock q=L/D and the
same bounded forcing multiplied by D. This identity holds on the old
independent domain, before any physical coefficient tie or endpoint cut.
Source: 10-terminal.tex:846–945,973–1029,1085–1105. -/
theorem MixedBoundedWFieldRoom.integer_original_field {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (rates : MixedBoundedWRateData S) {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) (x : Space a) (hx : x ∈ K.domain) (t z : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : |z-S.stateCenter| < S.stateRadius)
    (hstate : (x,t,z) ∈ K.stateDomain) :
    K.field (x,t,z) = (if S.damped then -(C.layout x).2.1*z else 0) +
      N.clock (C.layout x).1 * (if S.damped then Real.exp (-(C.layout x).2.1*t) else 1) *
        (R.integerSpec N).field.realValue (mixedIntegerOriginalArguments C N v x t z) := by
  rw [R.original_field C rates x hx t z ht hz hstate]
  change _ = _ + N.clock _ * _ * (R.integerField N).realValue _
  rw [R.integerField_realValue, mixedIntegerOriginalArguments_gauge]
  have hs := N.scale_mul_clock (C.layout x).1
  linear_combination -(if S.damped then Real.exp (-(C.layout x).2.1*t) else 1) *
    R.field.realValue (mixedBoundedWActualArguments C v x t z) * hs

/-- Actual old trajectory points retain BOTH original source-domain links
under the independent shift coordinates, without entering a new small
state or amplitude room.
Source: 10-terminal.tex:973–1029,1085–1105. -/
theorem mixedIntegerOriginalArguments_source_domain {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (rates : MixedBoundedWRateData S) (N : MixedChargeNormalization S)
    (v : ℝ) (x : Space a) (hx : x ∈ K.domain) (t z : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : |z-S.stateCenter| < S.stateRadius) :
    complexify (mixedIntegerOriginalArguments C N v x t z) ∈
      mixedIntegerToGauge S ⁻¹' mixedBoundedWDomain S v := by
  change mixedIntegerToGauge S (complexify _) ∈ mixedBoundedWDomain S v
  rw [mixedIntegerToGauge_real, mixedIntegerOriginalArguments_gauge]
  exact mixedBoundedWActualArguments_domain C rates v x hx t z ht hz

end Hilbert16.RawPackets
