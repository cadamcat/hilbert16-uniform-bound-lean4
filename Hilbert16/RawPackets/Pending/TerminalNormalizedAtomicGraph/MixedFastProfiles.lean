import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInitialStripLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
/-! # Decaying fast copies and the retained pure mixed profiles -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

theorem mixedFiniteProfiles_time_zero (R : MixedRateList) (L W : ℝ) (e : Space R.count) :
    mixedFiniteProfiles R L W 0 e = e := by
  ext j
  simp [mixedFiniteProfiles]

/-- Only the positive-intercept part of the initial profile decays. The
zero-intercept copies cancel against the pure profile exactly.
Source: 08-mixed.tex:18–39; 10-terminal.tex:846–889,973–1029. -/
theorem MixedChargeNormalization.initial_profile_difference {S : MixedSpec}
    (N : MixedChargeNormalization S) (rates : MixedBoundedWRateData S)
    (W u : ℝ) (e : Space S.left.count) :
    mixedFiniteProfiles S.left (N.scale : ℝ) 0 u e-
        mixedBoundedWProfiles Real.exp S.left W 0 0 e =
      layerProfiles N.left u 1 (mixedPositiveAmplitudes S.left e) := by
  ext j
  by_cases hp : 0 < S.left.intercept j
  · simp only [Pi.sub_apply,mixedFiniteProfiles,mixedBoundedWProfiles,mixedPositiveAmplitudes,
      layerProfiles,hp,ite_true,Pi.zero_apply,zero_mul,sub_zero,mul_one]
    rw [N.left_identity j hp]
    congr 2
    ring
  · have hz : S.left.intercept j = 0 := le_antisymm (le_of_not_gt hp) (rates.1 j).1
    simp [mixedFiniteProfiles,mixedBoundedWProfiles,mixedPositiveAmplitudes,layerProfiles,hp,hz]

/-- The half-line field can be read at physical time zero with its
current left profile, keeping the old pure right profile unchanged.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixedInitialFastField_as_point {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (rates : MixedBoundedWRateData S)
    (W : ℝ) (limit : Space a) (u z : ℝ) :
    mixedInitialFastField C N W limit u z = mixedFiniteField S
      (((N.scale : ℝ),0,mixedFiniteProfiles S.left (N.scale : ℝ) 0 u (C.layout limit).2.2.1,
        mixedBoundedWProfiles Real.exp S.right W 1 0 (C.layout limit).2.2.2.1,
        S.stateCenter,(C.layout limit).2.2.2.2.2),0,z) := by
  simp only [mixedInitialFastField,mixedFiniteField,mixedFiniteArgument,mixedInitialStripLimit,
    neg_zero,zero_mul,ite_self,zero_add,one_mul]
  rw [mixedFiniteProfiles_time_zero,
    mixedFiniteProfiles_pure_constant S.right (fun j => (rates.2.1 j).1),
    mixedFiniteProfiles_pure_constant S.right (fun j => (rates.2.1 j).1)]

end Hilbert16.RawPackets
