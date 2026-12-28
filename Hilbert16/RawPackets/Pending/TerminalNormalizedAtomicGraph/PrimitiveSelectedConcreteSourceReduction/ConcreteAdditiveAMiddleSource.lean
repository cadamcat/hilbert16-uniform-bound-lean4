import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleFixedScale
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddle
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # A concrete plan on the original infinite-ratio middle source

The middle library is chosen before the cut. Its concrete plan stays with
that library; the cohort field is only the projection stored on the source.
Source: 10-terminal.tex:316–330,890–945,973–1029;
11-counting.tex:724–778,838–871; 04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.BoxKernels
open scoped Topology

/-- Original admission, the already selected ordinary tuple and the
infinite original clock ratio construct a SAME-source independent middle
family and one fixed cut with strict clock, coefficient, profile and
parameter margins. No smallness or source service is supplied by the
original caller. Source: 10-terminal.tex:316–330,890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem additiveA_original_middle_forward_source_controls {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).withoutClocks
      (sequence n)) atTop (𝓝 limit))
    (ratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1)
      atTop atTop) :
    ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
      (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
      PrimitiveLibraryForwardPlanSources Q.library ∧
      ∃ A : ℝ, 1 < A ∧ Q.room.thr < A * C.threshold ∧
        Tendsto (fun n => (C.layout (sequence n)).2.2.2.2.2) atTop (𝓝 η₀) ∧
        Tendsto (fun n => additiveMiddleOuter A (C.layout (sequence n)).1
          (C.layout (sequence n)).2.1 (C.layout (sequence n)).2.2.1 /
            additiveMiddleInner A (C.layout (sequence n)).1) atTop atTop ∧
        ∀ᶠ n in atTop, ∀ v : ℝ, |v| < Q.room.amp →
          Q.room.certificate.layout.symm
            (additiveMiddleInner A (C.layout (sequence n)).1,
              additiveMiddleOuter A (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
                (C.layout (sequence n)).2.2.1,
              additiveMiddleDelta A (C.layout (sequence n)).2.2.1,
              additiveReanchoredSlow S.slow (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
                (additiveMiddleInner A (C.layout (sequence n)).1)
                (additiveMiddleOuter A (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
                  (C.layout (sequence n)).2.2.1) (C.layout (sequence n)).2.2.2.1,
              v, (C.layout (sequence n)).2.2.2.2.2) ∈ Q.room.kernel.domain := by
  obtain ⟨hη, hη₀⟩ := additiveA_original_parameter_limit C sequence admitted limit converges
  let T := additiveARecenteredSpec S (C.layout limit).2.2.2.2.2 C.parameterSlack C.parameterSlack_small hη₀
  obtain ⟨Q, hQ⟩ := additiveA_middle_source_with_forwardPlanSources T
  have htuple : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 (C.layout limit).2.2) := by
    simpa only [Function.comp_def, PrimitiveCertificate.withoutClocks,
      ContinuousLinearEquiv.apply_symm_apply] using
      (C.layout.continuous.snd.snd.tendsto limit).comp converges
  have hδ := htuple.fst_nhds
  have hχ := htuple.snd_nhds.fst_nhds
  have hq (n : ℕ) : 0 < (C.layout (sequence n)).1 := by
    have h : C.threshold < (C.layout (sequence n)).1 := ((C.admitted _).mp (admitted n)).1
    linarith [C.threshold_large]
  have houterPos (n : ℕ) : 0 < (C.layout (sequence n)).2.1 := by
    have h : 4 * (C.layout (sequence n)).1 < (C.layout (sequence n)).2.1 :=
      ((C.admitted _).mp (admitted n)).2.1
    linarith [hq n]
  have hinverse := tendsto_inv_atTop_zero.comp ratio
  simp only [Function.comp_def, inv_div] at hinverse
  obtain ⟨A, hA, hthr, hδsmall, hχsmall⟩ := additiveMiddle_fixed_scale S.slow
    (C.layout limit).2.2.2.1 C.threshold Q.room.thr C.amplitude Q.room.amp
    (by linarith [C.threshold_large]) Q.room.amp_pos
  have hApos : 0 < A := lt_trans zero_lt_one hA
  obtain ⟨hnewratio, houter⟩ := additiveMiddle_clock_limits
    (fun n => (C.layout (sequence n)).1) (fun n => (C.layout (sequence n)).2.1)
    (fun n => (C.layout (sequence n)).2.2.1) (C.layout limit).2.2.1 A hApos hq houterPos ratio hinverse hδ
  have hprofiles := additiveMiddle_slow_limits S.slow
    (fun n => (C.layout (sequence n)).1) (fun n => (C.layout (sequence n)).2.1)
    (fun n => (C.layout (sequence n)).2.2.1) (fun n => (C.layout (sequence n)).2.2.2.1)
    (C.layout limit).2.2.2.1 A hApos hq hχ houter
  have hprofileTail := hprofiles.norm.eventually
    (Iio_mem_nhds (hχsmall.trans (half_lt_self Q.room.amp_pos)))
  have hparameter : Tendsto (fun n => ‖(C.layout (sequence n)).2.2.2.2.2 - (C.layout limit).2.2.2.2.2‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using
      (hη.sub_const (C.layout limit).2.2.2.2.2).norm
  refine ⟨(C.layout limit).2.2.2.2.2, hη₀, Q, hQ, A, hA, hthr, hη, hnewratio, ?_⟩
  filter_upwards [hprofileTail, hparameter.eventually (Iio_mem_nhds Q.room.pSlack_pos),
    hnewratio.eventually_gt_atTop 4] with n hχn hηn hratio
  intro v hv
  apply (Q.admitted_layout _ _ _ _ _ _).mpr
  refine ⟨?_, ?_, ?_, hχn, hv, hηn⟩
  · exact hthr.trans (mul_lt_mul_of_pos_left (((C.admitted _).mp (admitted n)).1) hApos)
  · exact (lt_div_iff₀ (mul_pos hApos (hq n))).mp hratio
  · change |(C.layout (sequence n)).2.2.1 / A| < Q.room.amp
    rw [abs_div, abs_of_pos hApos]
    exact ((div_lt_div_iff_of_pos_right hApos).mpr
      ((C.admitted _).mp (admitted n)).2.2.1).trans
        (hδsmall.trans (half_lt_self Q.room.amp_pos))

theorem additiveA_original_middle_concrete_source_controls {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).withoutClocks
      (sequence n)) atTop (𝓝 limit))
    (ratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1)
      atTop atTop) :
    ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
      (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
      PrimitiveLibraryConcretePlanSources Q.library ∧
      ∃ A : ℝ, 1 < A ∧ Q.room.thr < A * C.threshold ∧
        Tendsto (fun n => (C.layout (sequence n)).2.2.2.2.2) atTop (𝓝 η₀) ∧
        Tendsto (fun n => additiveMiddleOuter A (C.layout (sequence n)).1
          (C.layout (sequence n)).2.1 (C.layout (sequence n)).2.2.1 /
            additiveMiddleInner A (C.layout (sequence n)).1) atTop atTop ∧
        ∀ᶠ n in atTop, ∀ v : ℝ, |v| < Q.room.amp →
          Q.room.certificate.layout.symm
            (additiveMiddleInner A (C.layout (sequence n)).1,
              additiveMiddleOuter A (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
                (C.layout (sequence n)).2.2.1,
              additiveMiddleDelta A (C.layout (sequence n)).2.2.1,
              additiveReanchoredSlow S.slow (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
                (additiveMiddleInner A (C.layout (sequence n)).1)
                (additiveMiddleOuter A (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
                  (C.layout (sequence n)).2.2.1) (C.layout (sequence n)).2.2.2.1,
              v, (C.layout (sequence n)).2.2.2.2.2) ∈ Q.room.kernel.domain := by
  obtain ⟨η₀, hη₀, Q, hQ, hrest⟩ :=
    additiveA_original_middle_forward_source_controls C sequence admitted limit converges ratio
  exact ⟨η₀, hη₀, Q, hQ.concretePlans, hrest⟩

#print axioms additiveA_original_middle_forward_source_controls

theorem additiveA_layout_inner_clock {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (x : Space a) :
    (PrimitiveCertificate.additiveA S C).clock 0 x = (C.layout x).1 := by
  simp [PrimitiveCertificate.clock]

theorem additiveA_layout_clock_ratio {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (x : Space a) :
    (PrimitiveCertificate.additiveA S C).clock 1 x /
        (PrimitiveCertificate.additiveA S C).clock 0 x =
      (C.layout x).2.1 / (C.layout x).1 := by
  simp [PrimitiveCertificate.clock]

def additiveA_remaining_middle_concrete {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).withoutClocks
      (sequence n)) atTop (𝓝 limit))
    (ratio : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 1 (sequence n) /
      (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop) := by
  have hratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1)
      atTop atTop :=
    ratio.congr' (Filter.Eventually.of_forall fun n => additiveA_layout_clock_ratio C (sequence n))
  exact additiveA_original_middle_concrete_source_controls C sequence admitted limit converges hratio

theorem additiveA_layout_outer_clock {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (x : Space a) :
    (PrimitiveCertificate.additiveA S C).clock 1 x = (C.layout x).2.1 := by
  simp [PrimitiveCertificate.clock]

def additiveA_outer_linear {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) : Space a →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp C.layout.toContinuousLinearMap)

theorem additiveA_outer_linear_eval {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (x : Space a) :
    additiveA_outer_linear C x = (C.layout x).2.1 := rfl

theorem additiveA_remaining_outer_diverges {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (sequence : ℕ → Space a)
    (h : ∀ c : ℝ, Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 1 (sequence n) -
      c * (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop) :
    Tendsto (fun n => additiveA_outer_linear C (sequence n)) atTop atTop := by
  have h0 := h 0
  simp only [zero_mul, sub_zero] at h0
  have houter : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop :=
    h0.congr' (Filter.Eventually.of_forall fun n => additiveA_layout_outer_clock C (sequence n))
  exact houter.congr' (Filter.Eventually.of_forall fun n =>
    (additiveA_outer_linear_eval C (sequence n)).symm)

end Hilbert16.RawPackets
