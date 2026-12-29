import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
/-! # Exact original generators after rational charge normalization -/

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

end Hilbert16.RawPackets
