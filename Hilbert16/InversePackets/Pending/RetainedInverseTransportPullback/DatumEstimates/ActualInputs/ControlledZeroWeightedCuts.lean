import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.BoundedSafeCuts
import Hilbert16.PackageProofs.WeightedMaximum.DefectCalculus
import Hilbert16.PackageProofs.WeightedMaximum.DomainArea
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutContinuity
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutCoordinates
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WeightedMaximum.NonnegativeScale
import Hilbert16.PackageProofs.WeightedMaximum.ProxyCoercivity
import Hilbert16.PackageProofs.WeightedMaximum.RealBound
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.PackageProofs.WeightedMaximum.SourceIntegrability
import Hilbert16.PackageProofs.WeightedMaximum.TwoStageMaximum
import Hilbert16.PackageProofs.WeightedMaximum.WeightedDefect
import Hilbert16.PackageProofs.WeightedMaximum.WeightedGrowth
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.ComplexCorrectionPackage
/-! # Weighted estimates on bounded safe columns -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.FirstLeafTargetFamilies Hilbert16.PackageProofs.WeightedMaximum
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The selected left cut is past the prescribed backward interval.
The bound for the correction is uniform in all such cuts.
Source: 03-separation.tex:91–112,149–172,321–362,822–851 and 04-calculus.tex:46–77. -/
private theorem bounded_cauchy_correction (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (ratios : CoupledSourceRatios G B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i : ι) (left H D : ℝ), 0 < H → 0 ≤ D →
      (A.test i).workingAnchor - R.backstep ≤ left →
      DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}) →
      (∀ z ∈ B.domain i ∩ {w : ℂ | left < w.re}, 0 ≤ (B.scale i p z).re) →
      Integrable (weightedSource B i left H D) ∧
      DifferentiableOn ℂ (fun z => weightedValue B i H D z -
        (Complex.I / 2) * areaCauchyTransform (weightedSource B i left H D) z)
          (B.domain i ∩ {w : ℂ | left < w.re}) ∧
      ∀ z : ℂ, ‖(Complex.I / 2) * areaCauchyTransform (weightedSource B i left H D) z‖ ≤
        K * Real.exp (sSup (sourceHeightSet B i left H G.sourcePrecision)) := by
  let amplitude := (G.sourceCount : ℝ) * G.commonBound
  let mass := 4 * A.commonBound * amplitude
  obtain ⟨c, hc, transform⟩ := exists_areaCauchyTransform_bound
  refine ⟨max 1 (c * (amplitude + mass)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro i left H D pos nonneg floor barrier scale
  let weight := Real.exp (sSup (sourceHeightSet B i left H G.sourcePrecision))
  let source := weightedSource B i left H D
  have hw : 0 < weight := Real.exp_pos _
  have supBound : 0 ≤ amplitude * weight :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le) hw.le
  have controlled : ∀ᵐ w, ‖source w‖ ≤ amplitude * weight := Eventually.of_forall
    (norm_weightedSource_le_height Q B ratios i left H D pos nonneg barrier floor scale)
  obtain ⟨integrable, area⟩ :=
    integrable_weightedSource_of_finite_area Q B ratios i left H D pos nonneg barrier floor scale
  have both : amplitude * weight + (∫ w : ℂ, ‖source w‖) ≤ (amplitude + mass) * weight := by
    rw [add_mul]
    exact add_le_add le_rfl area
  have normBound (z : ℂ) : ‖(Complex.I / 2) * areaCauchyTransform source z‖ ≤
      max 1 (c * (amplitude + mass)) * weight := by
    have unit : ‖Complex.I / 2‖ ≤ 1 := by norm_num [norm_div]
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) unit).trans ?_
    refine (transform source _ supBound integrable controlled z).2.trans ?_
    refine (mul_le_mul_of_nonneg_left both hc.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le
  refine ⟨integrable, ?_, normBound⟩
  have smooth := contDiffOn_weightedValue_on_cut B i left H D barrier floor
  exact Hilbert16.Blueprint.Packages.holomorphic_cauchy_correction_proof _
    ((B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re))
    _ source smooth integrable _ supBound controlled
    (fun z hz => (indicator_of_mem hz (valueDefect (weightedValue B i H D))).symm)

/-- Preliminary decay bounds the weighted function on the real slice.
Only the side and left bounds survive the maximum on the full domain.
Source: 03-separation.tex:821–899,1396–1407 and 04-calculus.tex:46–77. -/
private theorem bounded_weighted_value (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (i : ι) (left H height error : ℝ)
    (hH : 0 < H) (hheight : 0 ≤ height) (herror0 : 0 ≤ error)
    (hstart : (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left)
    (hready : ∀ u, left ≤ u → growth.far.threshold.Ready (A.test i).path u)
    (hbarrier : DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hsafe : ∀ z ∈ closure (B.domain i), z.re = left →
      logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re)
    (hfrontier : ∀ z ∈ frontier (B.domain i ∩ {w : ℂ | left < w.re}),
      z.re = left ∨ B.x i z = 0)
    (hcolumn : ∀ z ∈ closure (B.domain i), z.re = left → B.x i z ≤ height)
    (preliminary : ∀ N : ℝ, 0 < N → ∃ M start : ℝ, 0 < M ∧ ∀ u : ℝ,
      start ≤ u → (u : ℂ) ∈ B.domain i →
      ‖B.value i u‖ ≤ M * Real.exp (-N * (A.test i).path.scale p u))
    (hhol : DifferentiableOn ℂ (fun w => weightedValue B i H growth.constant w -
      (Complex.I / 2) * areaCauchyTransform (weightedSource B i left H growth.constant) w)
      (B.domain i ∩ {w : ℂ | left < w.re}))
    (herror : ∀ z : ℂ,
      ‖(Complex.I / 2) * areaCauchyTransform (weightedSource B i left H growth.constant) z‖ ≤ error)
    {z : ℂ} (hz : z ∈ B.domain i ∩ {w : ℂ | left < w.re}) :
    ‖weightedValue B i H growth.constant z‖ ≤ Real.exp (H * height) + 2 * error := by
  let cut := B.domain i ∩ {w : ℂ | left < w.re}
  let f := weightedValue B i H growth.constant
  let g := fun w => f w -
    (Complex.I / 2) * areaCauchyTransform (weightedSource B i left H growth.constant) w
  have floor := (le_add_of_nonneg_right growth.backstep_nonnegative).trans hstart
  have paid (u : ℝ) (hu : left ≤ u) := growth.proxy_ready i u (hready u hu)
  have hc : ContinuousOn f (closure cut) :=
    continuousOn_weightedValue_cut_closure B i left H growth.constant hbarrier floor paid
  have scale (w : ℂ) (hw : w ∈ cut) : 0 ≤ (B.scale i p w).re :=
    proxy_scale_re_nonneg_on_cut_closure B growth i left hstart hready
      (fun _ hv => proxy_scale_re_nonneg_on_cut_frontier B growth i left hstart hready
        hsafe hfrontier hv) (subset_closure hw)
  have regular : DiffContOnCl ℂ g cut :=
    ⟨hhol, hc.sub (continuous_weightedCorrection Q B ratios i left H growth.constant hH
      growth.constant_positive.le hbarrier.1 floor scale).continuousOn⟩
  have gap (w : ℂ) (_ : w ∈ closure cut) : ‖f w - g w‖ ≤ error := by
    dsimp only [g]
    rw [sub_sub_cancel]
    exact herror w
  have side (w : ℂ) (hw : w ∈ frontier cut) : ‖f w‖ ≤ Real.exp (H * height) :=
    norm_weightedValue_le_on_cut_frontier B growth i left H height hH.le hheight
      hstart hready hsafe hfrontier hcolumn hw
  have proper (T : ℝ) : ∃ r : ℝ, ∀ w ∈ closure cut, r ≤ ‖w‖ → T ≤ w.re := by
    obtain ⟨r, hr⟩ := re_coercive_on_proxy_closure B i T
    exact ⟨r, fun w hw => hr w (closure_mono inter_subset_left hw)⟩
  obtain ⟨bound, _, ray⟩ := exists_weightedValue_real_locus_bound B i left H growth.constant
    hH.le growth.constant_positive.le floor paid preliminary scale
  have infinity := exists_weightedValue_growth_on_cut_tail B growth i left hstart hready H hH.le
  have logarithm := diffContOnCl_proxy_logarithm_cut B i p le_rfl left
  exact norm_le_of_holomorphic_correction_of_right_strip
    (a := 3 / 2) (δ := Real.pi / 16) (D := bound)
    ((B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)) regular logarithm
    (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg hH.le B.comparison_positive.le) (Real.exp_pos _).le)
    (Real.exp_pos _).le herror0
    (proxy_logarithm_eventual_half_ranges_on_fixed_cut B i p le_rfl left (Real.pi / 16)
      (by linarith [Real.pi_pos]))
    (proxy_logarithm_coercive_on_cut_closure B i p le_rfl left)
    (fun w hw => (proxy_closure_common_right_strip B (closure_mono inter_subset_left hw)).1)
    proper infinity ray side gap hz

/-- Use the same bounded safe cuts for the antiholomorphic correction and
the weighted maximum on the given proxy family.
Source: 03-separation.tex:799–899,1396–1407. -/
theorem controlled_bounded_weighted_cuts (Q : CoupledQuantitativeControl G) (hp : 0 < p.val)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (preliminary : PreliminaryCoupledDecay G B)
    (Kstart : ℝ) (starts : ∀ i,
      (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + Kstart) :
    ∃ (M : ℝ) (left : ι → ℝ) (C₀ : ℝ), 0 ≤ M ∧ 0 ≤ C₀ ∧
      (∀ i, (A.test i).workingAnchor - R.backstep ≤ left i ∧
        left i ≤ (A.test i).workingAnchor + M ∧
        (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left i ∧
        (B.narrowing i).geometry.commonStart < left i ∧
        BddAbove (leftProxyHeights B i (left i)) ∧
        (leftProxyHeights B i (left i)).Nonempty ∧
        0 ≤ sSup (leftProxyHeights B i (left i))) ∧
      ∀ i H, 0 < H → ∀ z ∈ B.domain i, left i < z.re →
        ‖B.value i z‖ ≤ Real.exp (C₀ + growth.constant * (B.scale i p z).re +
          max (H * sSup (leftProxyHeights B i (left i)))
            (sSup (weightedSourceHeights B i (left i) H G.sourcePrecision)) - H * B.x i z) := by
  obtain ⟨M, left, hM, hleft⟩ := leaf_bounded_safe_cuts Q hp B growth Kstart starts
  obtain ⟨K, hK, hcorrection⟩ := bounded_cauchy_correction Q B ratios
  refine ⟨M, left, Real.log (1 + 2 * K), hM, Real.log_nonneg (by linarith), ?_, ?_⟩
  · intro i
    obtain ⟨hback, hupper, hstart, hnarrow, -, -, -, hbounded, hnonempty, hnonneg, -⟩ := hleft i
    exact ⟨hback, hupper, hstart, hnarrow, hbounded, hnonempty, hnonneg⟩
  · intro i H hH z hz hleftz
    obtain ⟨hback, hupper, hstart, hnarrow, hready, hregular, hsafe,
      hbounded, hnonempty, hnonneg, hfront⟩ := hleft i
    have hscale (w : ℂ) (hw : w ∈ B.domain i ∩ {w : ℂ | left i < w.re}) :
        0 ≤ (B.scale i p w).re := by
      apply proxy_scale_re_nonneg_on_cut_closure B growth i (left i) hstart hready
        ?_ (subset_closure hw)
      intro v hv
      exact proxy_scale_re_nonneg_on_cut_frontier B growth i (left i) hstart hready hsafe hfront hv
    have hactual := hcorrection i (left i) H growth.constant hH growth.constant_positive.le
      hback hregular.1 hscale
    apply norm_proxy_value_le_of_weighted_bound B i H growth.constant K
      (sSup (leftProxyHeights B i (left i)))
      (sSup (weightedSourceHeights B i (left i) H G.sourcePrecision)) hK.le
    apply bounded_weighted_value Q B growth ratios i (left i) H
      (sSup (leftProxyHeights B i (left i)))
      (K * Real.exp (sSup (weightedSourceHeights B i (left i) H G.sourcePrecision)))
      hH hnonneg (mul_nonneg hK.le (Real.exp_pos _).le) hstart hready hregular hsafe hfront
      ?_ (preliminary i) hactual.2.1 hactual.2.2 ⟨hz, hleftz⟩
    intro w hw hcolumn
    exact le_csSup hbounded ⟨w, hw, hcolumn, rfl⟩

#print axioms controlled_bounded_weighted_cuts

end Hilbert16.InversePackets.DatumEstimates
