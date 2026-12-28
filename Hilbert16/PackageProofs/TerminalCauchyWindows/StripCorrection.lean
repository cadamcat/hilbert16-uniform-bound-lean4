import Hilbert16.Blueprint.ComplexCorrection.HolomorphicCauchyCorrection
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalCauchyWindows.CauchyDecay
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Envelope
import Hilbert16.Separation.Maximum
import Hilbert16.Separation.RateDefects
/-!
# Uniform strip corrections of actual smooth defects

The source is the zero extension of the actual derivative defect. Its
measurability follows from smoothness, without assumptions on the individual
source summands. The common strip envelope gives a uniform norm bound and
absolute decay on each fixed domain.
Source: 03-separation.tex:337–377,1128–1147.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalCauchyWindows

open Set Filter MeasureTheory Hilbert16.Separation
open scoped Topology

/-- The actual defect of a smooth function is continuous on its open domain.
Source: 03-separation.tex:349–362. -/
theorem continuousOn_path_defect {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (pathDefect f) U := by
  have hd := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  exact (hd.clm_apply continuousOn_const).sub
    (continuousOn_const.mul (hd.clm_apply continuousOn_const))

/-- Zero extension preserves measurability of the actual smooth defect.
Source: 03-separation.tex:349–362. -/
theorem aestronglyMeasurable_defect_source {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    AEStronglyMeasurable (U.indicator (pathDefect f)) volume := by
  exact (aestronglyMeasurable_indicator_iff hU.measurableSet).mpr
    ((continuousOn_path_defect hU hf).aestronglyMeasurable hU.measurableSet)

/-- Extending a strip-supported defect by zero preserves its common envelope.
Source: 03-separation.tex:337–350,1128–1147. -/
theorem norm_defect_source_le {U : Set ℂ} {f : ℂ → ℂ}
    {lo hi left M : ℝ} (hM : 0 ≤ M)
    (hstrip : ∀ z ∈ U, left < z.re ∧ z.im ∈ Icc lo hi)
    (hbound : ∀ z ∈ U, ‖pathDefect f z‖ ≤ M * Real.exp (-z.re)) (z : ℂ) :
    ‖U.indicator (pathDefect f) z‖ ≤ M * stripSourceEnvelope lo hi left z := by
  classical
  by_cases hz : z ∈ U
  · obtain ⟨hleft, him⟩ := hstrip z hz
    simpa only [indicator_of_mem hz, stripSourceEnvelope,
      indicator_of_mem (show z.re ∈ Ioi left from hleft), indicator_of_mem him, mul_one]
      using hbound z hz
  · simp only [indicator_of_notMem hz, norm_zero]
    exact mul_nonneg hM (stripSourceEnvelope_nonneg _ _ _ _)

/-- One constant controls the corrections before the domain, function and
left start are chosen. Each fixed-domain correction tends to zero as its
evaluation point escapes horizontally. Holomorphy uses the holomorphic
correction theorem for the actual derivative defect.
Source: 03-separation.tex:337–377,1128–1147. -/
theorem exists_strip_defect_correction :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set ℂ) (f : ℂ → ℂ) (lo hi left M : ℝ),
      IsOpen U → ContDiffOn ℝ 1 f U → lo ≤ hi → 0 ≤ M →
      (∀ z ∈ U, left < z.re ∧ z.im ∈ Icc lo hi) →
      (∀ z ∈ U, ‖pathDefect f z‖ ≤ M * Real.exp (-z.re)) →
      Integrable (U.indicator (pathDefect f)) ∧
      (∀ᵐ z, ‖U.indicator (pathDefect f) z‖ ≤ M * Real.exp (-left)) ∧
      DifferentiableOn ℂ (fun z => f z - (Complex.I / 2) *
        areaCauchyTransform (U.indicator (pathDefect f)) z) U ∧
      (∀ z, ‖(Complex.I / 2) * areaCauchyTransform (U.indicator (pathDefect f)) z‖ ≤
        C * (1 + (hi - lo)) * M * Real.exp (-left)) ∧
      Tendsto (fun z => (Complex.I / 2) *
        areaCauchyTransform (U.indicator (pathDefect f)) z)
        (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨C, hC, hCauchy⟩ := exists_areaCauchyTransform_strip_bound
  refine ⟨C, hC, ?_⟩
  intro U f lo hi left M hU hf hwidth hM hstrip hbound
  have hmeas := aestronglyMeasurable_defect_source hU hf
  have henv : ∀ᵐ z, ‖U.indicator (pathDefect f) z‖ ≤ M * stripSourceEnvelope lo hi left z :=
    Eventually.of_forall (norm_defect_source_le hM hstrip hbound)
  obtain ⟨hint, hnorm⟩ := hCauchy lo hi left M (U.indicator (pathDefect f))
    hwidth hM hmeas henv
  have hglobal : ∀ᵐ z, ‖U.indicator (pathDefect f) z‖ ≤ M * Real.exp (-left) := by
    filter_upwards [henv] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_left (stripSourceEnvelope_le lo hi left z) hM)
  refine ⟨hint, hglobal, ?_, ?_, ?_⟩
  · apply Hilbert16.Blueprint.Packages.holomorphic_cauchy_correction U hU f
      (U.indicator (pathDefect f)) hf hint (M * Real.exp (-left))
      (mul_nonneg hM (Real.exp_pos _).le) hglobal
    intro z hz
    exact (indicator_of_mem hz (pathDefect f)).symm
  · intro z
    calc
      _ ≤ ‖areaCauchyTransform (U.indicator (pathDefect f)) z‖ := by
        rw [norm_mul]
        apply mul_le_of_le_one_left (norm_nonneg _)
        norm_num [norm_div]
      _ ≤ _ := (hnorm z).2
  · simpa only [mul_zero] using
      (tendsto_areaCauchyTransform_of_strip_envelope hwidth hM hmeas henv).const_mul
        (Complex.I / 2)

end Hilbert16.PackageProofs.TerminalCauchyWindows

#print axioms Hilbert16.PackageProofs.TerminalCauchyWindows.exists_strip_defect_correction
