import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleDecayEnvelope
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleStrictControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddle
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # Concrete plan sources at the strict middle margins

The same source is fixed before the scale. Its concrete plan is retained
with the half-radius coefficient and profile limits.
Source: 10-terminal.tex:316–330,973–1029; 11-counting.tex:724–778;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Choose the actual source before one fixed scale, retaining strict
half-radius limits of the coefficient and every signed slow profile.
The actual old middle input has the same half-radius bound.
Source: 10-terminal.tex:316–330,973–1029; 11-counting.tex:724–778. -/
theorem additiveA_original_middle_forward_strict_controls {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).withoutClocks
      (sequence n)) atTop (𝓝 limit))
    (ratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1)
      atTop atTop) :
    ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
      (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
      PrimitiveLibraryForwardPlanSources Q.library ∧
      ∃ (A δ₀ : ℝ) (χ₀ : Space S.slow.count), 8 < A ∧ Q.room.thr < A * C.threshold ∧
      Tendsto (fun n => (C.layout (sequence n)).2.2.2.2.2) atTop (𝓝 η₀) ∧
      Tendsto (fun n => additiveMiddleDelta A (C.layout (sequence n)).2.2.1) atTop (𝓝 δ₀) ∧
      Tendsto (fun n => additiveReanchoredSlow S.slow (C.layout (sequence n)).1
        (C.layout (sequence n)).2.1 (additiveMiddleInner A (C.layout (sequence n)).1)
        (additiveMiddleOuter A (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
          (C.layout (sequence n)).2.2.1) (C.layout (sequence n)).2.2.2.1) atTop (𝓝 χ₀) ∧
      |δ₀| < Q.room.amp / 2 ∧ ‖χ₀‖ < Q.room.amp / 2 ∧
      Tendsto (fun n => additiveMiddleOuter A (C.layout (sequence n)).1
        (C.layout (sequence n)).2.1 (C.layout (sequence n)).2.2.1 /
          additiveMiddleInner A (C.layout (sequence n)).1) atTop atTop ∧
      (∀ᶠ n in atTop, ∀ v : ℝ, |v| < Q.room.amp →
        additiveAMiddleArguments C Q A (sequence n) v ∈ Q.room.kernel.domain) ∧
      ∀ᶠ n in atTop, |additiveAMiddleInput C A (sequence n)| < Q.room.amp / 2 := by
  obtain ⟨hη, hη₀⟩ := additiveA_original_parameter_limit C sequence admitted limit converges
  let T := additiveARecenteredSpec S (C.layout limit).2.2.2.2.2 C.parameterSlack C.parameterSlack_small hη₀
  obtain ⟨Q, hQ⟩ := additiveA_middle_source_with_forwardPlanSources T
  have htuple : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 (C.layout limit).2.2) := by
    simpa only [Function.comp_def, PrimitiveCertificate.withoutClocks,
      ContinuousLinearEquiv.apply_symm_apply] using
      (C.layout.continuous.snd.snd.tendsto limit).comp converges
  have hδ := htuple.fst_nhds
  have hχ := htuple.snd_nhds.fst_nhds
  have hthreshold : 0 < C.threshold := by linarith [C.threshold_large]
  have hq (n : ℕ) : 0 < (C.layout (sequence n)).1 := by
    have h : C.threshold < (C.layout (sequence n)).1 := ((C.admitted _).mp (admitted n)).1
    linarith only [hthreshold, h]
  have houterPos (n : ℕ) : 0 < (C.layout (sequence n)).2.1 := by
    have h : 4 * (C.layout (sequence n)).1 < (C.layout (sequence n)).2.1 :=
      ((C.admitted _).mp (admitted n)).2.1
    linarith only [hq n, h]
  have hscale : Tendsto (fun A : ℝ => A * C.threshold / 2) atTop atTop :=
    (tendsto_id.atTop_mul_const hthreshold).atTop_div_const (by norm_num)
  have henv := (additiveADecayEnvelope_tendsto_zero S).comp hscale
  obtain ⟨B, hB⟩ := eventually_atTop.mp (henv.eventually (Iio_mem_nhds (half_pos Q.room.amp_pos)))
  obtain ⟨A, hA, habove, hthr, hδsmall, hχsmall⟩ := additiveMiddle_fixed_scale_above S.slow
    (C.layout limit).2.2.2.1 C.threshold Q.room.thr C.amplitude Q.room.amp (max 8 B)
    hthreshold Q.room.amp_pos
  have hApos : 0 < A := zero_lt_one.trans hA
  have hAeight : 8 < A := (le_max_left _ _).trans_lt habove
  have hinverse := tendsto_inv_atTop_zero.comp ratio
  simp only [Function.comp_def, inv_div] at hinverse
  obtain ⟨hnewratio, houter⟩ := additiveMiddle_clock_limits
    (fun n => (C.layout (sequence n)).1) (fun n => (C.layout (sequence n)).2.1)
    (fun n => (C.layout (sequence n)).2.2.1) (C.layout limit).2.2.1 A hApos hq houterPos ratio hinverse hδ
  have hmiddle : ∀ᶠ n in atTop, additiveMiddleInner A (C.layout (sequence n)).1 <
      additiveMiddleOuter A (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
        (C.layout (sequence n)).2.2.1 := by
    filter_upwards [hnewratio.eventually_gt_atTop 1] with n hn
    simpa only [one_mul, additiveMiddleInner] using (lt_div_iff₀ (mul_pos hApos (hq n))).mp hn
  have hsmall := additiveA_original_middle_input_small C working sequence admitted ratio A hAeight.le
    (Q.room.amp / 2) (half_pos Q.room.amp_pos)
    (hB A ((le_max_right _ _).trans habove.le)) hmiddle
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
  have hδbound : |(C.layout limit).2.2.1| ≤ C.amplitude :=
    le_of_tendsto hδ.abs (Eventually.of_forall fun n =>
      ((C.admitted _).mp (admitted n)).2.2.1.le)
  have hδlimit : |(C.layout limit).2.2.1 / A| < Q.room.amp / 2 := by
    rw [abs_div, abs_of_pos hApos]
    exact (div_le_div_of_nonneg_right hδbound hApos.le).trans_lt hδsmall
  refine ⟨(C.layout limit).2.2.2.2.2, hη₀, Q, hQ, A,
    (C.layout limit).2.2.1 / A, additiveMiddleSlowLimit S.slow A (C.layout limit).2.2.2.1,
    hAeight, hthr, hη, hδ.div_const A, hprofiles, hδlimit, hχsmall, hnewratio, ?_, hsmall⟩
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

theorem additiveA_original_middle_concrete_strict_controls {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).withoutClocks
      (sequence n)) atTop (𝓝 limit))
    (ratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1)
      atTop atTop) :
    ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
      (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
      PrimitiveLibraryConcretePlanSources Q.library ∧
      ∃ (A δ₀ : ℝ) (χ₀ : Space S.slow.count), 8 < A ∧ Q.room.thr < A * C.threshold ∧
      Tendsto (fun n => (C.layout (sequence n)).2.2.2.2.2) atTop (𝓝 η₀) ∧
      Tendsto (fun n => additiveMiddleDelta A (C.layout (sequence n)).2.2.1) atTop (𝓝 δ₀) ∧
      Tendsto (fun n => additiveReanchoredSlow S.slow (C.layout (sequence n)).1
        (C.layout (sequence n)).2.1 (additiveMiddleInner A (C.layout (sequence n)).1)
        (additiveMiddleOuter A (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
          (C.layout (sequence n)).2.2.1) (C.layout (sequence n)).2.2.2.1) atTop (𝓝 χ₀) ∧
      |δ₀| < Q.room.amp / 2 ∧ ‖χ₀‖ < Q.room.amp / 2 ∧
      Tendsto (fun n => additiveMiddleOuter A (C.layout (sequence n)).1
        (C.layout (sequence n)).2.1 (C.layout (sequence n)).2.2.1 /
          additiveMiddleInner A (C.layout (sequence n)).1) atTop atTop ∧
      (∀ᶠ n in atTop, ∀ v : ℝ, |v| < Q.room.amp →
        additiveAMiddleArguments C Q A (sequence n) v ∈ Q.room.kernel.domain) ∧
      ∀ᶠ n in atTop, |additiveAMiddleInput C A (sequence n)| < Q.room.amp / 2 := by
  obtain ⟨η₀, hη₀, Q, hQ, hrest⟩ :=
    additiveA_original_middle_forward_strict_controls C working sequence admitted limit converges ratio
  exact ⟨η₀, hη₀, Q, hQ.concretePlans, hrest⟩

#print axioms additiveA_original_middle_forward_strict_controls

end Hilbert16.RawPackets
