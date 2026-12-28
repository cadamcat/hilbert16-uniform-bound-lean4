import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedCutProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalEndpointLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedMiddle
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # Damped mixed sources with concrete plan sources

Both large clocks recenter the ordinary parameter. The canonical damped
factory supplies the concrete plan, and the fixed cut keeps that source.
Source: 08-mixed.tex:3–65,54–65; 10-terminal.tex:890–945,973–1029;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

theorem mixed_damped_original_prepared_source_forwardPlan (hdamp : S.damped = true)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratio : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
      (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop atTop) :
    ∃ P : MixedDampedPreparedSource C sequence limit,
      PrimitiveLibraryForwardPlanSources P.source.library := by
  obtain ⟨hη, hbound⟩ := mixed_original_parameter_limit C sequence admitted limit converges
  obtain ⟨Q, hQ⟩ := mixed_damped_middle_source_with_forwardPlanSources
    (mixedRecenteredSpec S (C.layout limit).2.2.2.2.2 C.parameterSlack C.parameterSlack_small hbound)
    hdamp
  have hdecay : Tendsto (fun A : ℝ => C.amplitude * Real.exp (-S.fastLower * A)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, neg_mul, id_eq] using
      (tendsto_const_nhds (x := C.amplitude)).mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop S.fastLower_positive))
  obtain ⟨A, hA, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hdecay.eventually (gt_mem_nhds (half_pos Q.room.amp_pos)))).exists
  have positive (n : ℕ) : 0 < (C.layout (sequence n)).1 ∧ 0 < (C.layout (sequence n)).2.1 :=
    ⟨((C.admitted _).mp (admitted n)).1, ((C.admitted _).mp (admitted n)).2.1⟩
  have hnorm : Tendsto (fun n => ‖(C.layout (sequence n)).2.2.2.2.2 - (C.layout limit).2.2.2.2.2‖)
      atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hη.sub_const (C.layout limit).2.2.2.2.2).norm
  obtain ⟨hml, hmw⟩ := mixedReciprocalMiddle_large A _ _ positive largeL largeW
  refine ⟨⟨hbound, Q, A, hA, hsmall, hη,
      hnorm.eventually (gt_mem_nhds (half_pos Q.room.pSlack_pos)), ?_,
      mixedReciprocalCut_tendsto A _ _ largeL largeW, hml, hmw,
      mixed_reciprocal_endpoint_regime A hA _ _ positive ratio⟩, hQ⟩
  intro x hx
  have hb := mixed_damped_reciprocal_cut_profiles C hdamp A hA.le hx
  exact ⟨hb.1.trans_lt hsmall, hb.2.trans_lt hsmall⟩

theorem mixed_damped_original_prepared_source_concrete (hdamp : S.damped = true)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratio : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
      (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop atTop) :
    ∃ P : MixedDampedPreparedSource C sequence limit,
      PrimitiveLibraryConcretePlanSources P.source.library := by
  obtain ⟨prepared, source⟩ :=
    mixed_damped_original_prepared_source_forwardPlan C hdamp sequence admitted limit converges largeL largeW ratio
  exact ⟨prepared, source.concretePlans⟩

#print axioms mixed_damped_original_prepared_source_forwardPlan

end Hilbert16.RawPackets
