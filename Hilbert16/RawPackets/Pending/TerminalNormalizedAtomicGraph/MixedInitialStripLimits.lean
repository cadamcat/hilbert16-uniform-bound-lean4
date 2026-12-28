import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedOppositeLayerLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOriginal
/-! # Compatible limiting parameters for all initial mixed fast strips -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def mixedInitialStripLimit {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A W : ℝ) (limit : Space a) :
    MixedFiniteParameters S :=
  (A*(N.scale : ℝ),0,(C.layout limit).2.2.1,
    mixedBoundedWProfiles Real.exp S.right W 1 0 (C.layout limit).2.2.2.1,
    (C.layout limit).2.2.2.2.1,(C.layout limit).2.2.2.2.2)

/-- No cut-dependent subsequence is needed: every initial fast strip has
the same original nonclock limits, with the actual NONZERO slow part of
the opposite profile retained.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945,973–1029. -/
theorem mixedInitialStripParameters_limit {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit)) (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W)) (A : ℝ) :
    Tendsto (fun n => mixedStripParameters C N A true (sequence n)) atTop
      (𝓝 (mixedInitialStripLimit C N A W limit)) := by
  have htuple : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 (C.layout limit).2.2) := by
    simpa only [Function.comp_def, PrimitiveCertificate.withoutClocks, ContinuousLinearEquiv.apply_symm_apply]
      using (C.layout.continuous.snd.snd.tendsto limit).comp converges
  obtain ⟨_,rates⟩ := mixed_bounded_W_actual_rates C sequence admitted large W finite
  have hδ := (layer_middle_clock_and_shift_limits _ (N.clock_large _ large) A).2
  have hscaled : Tendsto (fun n => (A/N.clock (C.layout (sequence n)).1)*(C.layout (sequence n)).2.1)
      atTop (𝓝 (0 : ℝ)) := by simpa only [zero_mul] using hδ.mul finite
  have hright := N.opposite_profile_limit S.right (fun j => (rates.2.1 j).1) A
    (fun n => (C.layout (sequence n)).1) (fun n => (C.layout (sequence n)).2.1)
    (fun n => ((C.admitted _).mp (admitted n)).1.ne') large W finite
    (fun n => (C.layout (sequence n)).2.2.2.1) (C.layout limit).2.2.2.1
    htuple.snd_nhds.fst_nhds
  have hi (n : ℕ) : K.solution (sequence n) 0 = (C.layout (sequence n)).2.2.2.2.1 :=
    (K.solution_initial _ (admitted n)).trans (C.input_identity _ (admitted n))
  have h := (tendsto_const_nhds (x := A*(N.scale : ℝ))).prodMk_nhds
    (hscaled.prodMk_nhds (htuple.fst_nhds.prodMk_nhds
      (hright.prodMk_nhds (htuple.snd_nhds.snd_nhds.fst_nhds.prodMk_nhds
        htuple.snd_nhds.snd_nhds.snd_nhds))))
  simpa only [mixedStripParameters, mixedInitialStripLimit, ite_true, layerStripTime,
    mul_zero, hi] using! h

theorem mixedFiniteProfiles_pure_constant (R : MixedRateList) (ha : ∀ j, 0 ≤ R.intercept j)
    (D W t : ℝ) (e : Space R.count) :
    mixedFiniteProfiles R D 0 t (mixedBoundedWProfiles Real.exp R W 1 0 e) =
      mixedBoundedWProfiles Real.exp R W 1 0 e := by
  ext j
  by_cases hp : 0 < R.intercept j
  · simp [mixedFiniteProfiles, mixedBoundedWProfiles, hp]
  · have hz : R.intercept j = 0 := le_antisymm (le_of_not_gt hp) (ha j)
    simp [mixedFiniteProfiles,hz]

def mixedInitialFastField {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (W : ℝ) (limit : Space a)
    (u z : ℝ) : ℝ := mixedFiniteField S (mixedInitialStripLimit C N 1 W limit,u,z)

/-- The limiting finite strips use one single half-line field, including
the same original slow coefficient and opposite-profile copies.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixedInitialStripLimit_field {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (rates : MixedBoundedWRateData S)
    (W A s z : ℝ) (limit : Space a) :
    mixedFiniteField S (mixedInitialStripLimit C N A W limit,s,z) =
      A*mixedInitialFastField C N W limit (A*s) z := by
  have hleft : mixedFiniteProfiles S.left (A*(N.scale : ℝ)) 0 s (C.layout limit).2.2.1 =
      mixedFiniteProfiles S.left (N.scale : ℝ) 0 (A*s) (C.layout limit).2.2.1 := by
    ext j
    simp only [mixedFiniteProfiles]
    congr 2
    ring
  simp only [mixedInitialFastField,mixedFiniteField,mixedFiniteArgument,mixedInitialStripLimit,
    neg_zero,zero_mul,ite_self,zero_add,one_mul]
  rw [hleft,mixedFiniteProfiles_pure_constant S.right (fun j => (rates.2.1 j).1),
    mixedFiniteProfiles_pure_constant S.right (fun j => (rates.2.1 j).1)]
  ring

end Hilbert16.RawPackets
