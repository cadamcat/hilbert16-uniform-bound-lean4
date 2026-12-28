import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WeightedMaximum.DomainArea
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutContinuity
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutCoordinates
import Hilbert16.PackageProofs.WeightedMaximum.NonnegativeScale
import Hilbert16.PackageProofs.WeightedMaximum.ProxyCoercivity
import Hilbert16.PackageProofs.WeightedMaximum.RealBound
import Hilbert16.PackageProofs.WeightedMaximum.TwoStageMaximum
import Hilbert16.PackageProofs.WeightedMaximum.WeightedDefect
import Hilbert16.PackageProofs.WeightedMaximum.WeightedGrowth
import Hilbert16.Separation.Cauchy
/-!
# The weighted maximum on the original fixed cut

The original safe column and zero-height sides bound the weighted frontier.
The two maximum principles remove every preliminary real-decay constant,
while the cut and its chosen column stay fixed.
Source: 03-separation.tex:823–832,855–886.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WeightedMaximum

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The safe column and zero-height sides give a weighted frontier bound
with no path exceptional constant. -/
theorem norm_weightedValue_le_on_cut_frontier (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (i : ι) (left H height : ℝ)
    (hH : 0 ≤ H) (hheight : 0 ≤ height)
    (hstart : (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left)
    (hready : ∀ u, left ≤ u → growth.far.threshold.Ready (A.test i).path u)
    (hsafe : ∀ z ∈ closure (B.domain i), z.re = left →
      logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re)
    (hfrontier : ∀ z ∈ frontier (B.domain i ∩ {w : ℂ | left < w.re}),
      z.re = left ∨ B.x i z = 0)
    (hcolumn : ∀ z ∈ closure (B.domain i), z.re = left → B.x i z ≤ height)
    {z : ℂ} (hz : z ∈ frontier (B.domain i ∩ {w : ℂ | left < w.re})) :
    ‖weightedValue B i H growth.constant z‖ ≤ Real.exp (H * height) := by
  have hx : B.x i z ≤ height := by
    rcases hfrontier z hz with hleft | hzero
    · exact hcolumn z (closure_mono inter_subset_left (frontier_subset_closure hz)) hleft
    · simpa only [hzero] using hheight
  have hvalue := norm_le_exp_of_logPlusNorm_le
    (logPlusNorm_proxy_value_le_on_cut_frontier B growth i left hstart hready hsafe hfrontier hz)
  rw [norm_weightedValue]
  calc
    _ ≤ Real.exp (growth.constant * (B.scale i p z).re) *
        Real.exp (H * B.x i z - growth.constant * (B.scale i p z).re) :=
      mul_le_mul_of_nonneg_right hvalue (Real.exp_pos _).le
    _ = Real.exp (H * B.x i z) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hH)

/-- The original fixed-cut data give a bound independent of the arbitrary
preliminary real constants. The sole remaining loss is twice the actual
uniform Cauchy correction bound. -/
theorem weightedValue_le_of_fixed_cut_data (Q : CoupledQuantitativeControl G)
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
    (herror : ∀ z : ℂ,
      ‖(Complex.I / 2) * areaCauchyTransform (weightedSource B i left H growth.constant) z‖ ≤ error)
    {z : ℂ} (hz : z ∈ B.domain i ∩ {w : ℂ | left < w.re}) :
    ‖weightedValue B i H growth.constant z‖ ≤ Real.exp (H * height) + 2 * error := by
  let U := B.domain i ∩ {w : ℂ | left < w.re}
  have hwin : (A.test i).workingAnchor - R.backstep ≤ left :=
    (le_add_of_nonneg_right growth.backstep_nonnegative).trans hstart
  have hreadyB : ∀ u, left ≤ u → B.far.threshold.Ready (A.test i).path u :=
    fun u hu => growth.proxy_ready i u (hready u hu)
  have hscale (w : ℂ) (hw : w ∈ U) : 0 ≤ (B.scale i p w).re := by
    apply proxy_scale_re_nonneg_on_cut_closure B growth i left hstart hready ?_ (subset_closure hw)
    intro v hv
    exact proxy_scale_re_nonneg_on_cut_frontier B growth i left hstart hready hsafe hfrontier hv
  obtain ⟨D, hD, hreal⟩ := exists_weightedValue_real_locus_bound B i left H growth.constant
    hH.le growth.constant_positive.le hwin hreadyB preliminary hscale
  have hcorrected := diffContOnCl_corrected_weightedValue Q B ratios i left H growth.constant
    hH growth.constant_positive.le hbarrier hwin hreadyB hscale
  apply norm_le_of_holomorphic_correction_of_right_strip
    ((B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re))
    hcorrected (diffContOnCl_proxy_logarithm_cut B i p le_rfl left)
    (a := 3 / 2) (δ := Real.pi / 16) (D := D)
    (by norm_num) (by positivity) (by nlinarith [Real.pi_pos])
    (Real.exp_pos _).le (by positivity [B.comparison_positive]) (Real.exp_pos _).le herror0
    (proxy_logarithm_eventual_half_ranges_on_fixed_cut B i p le_rfl left (Real.pi / 16)
      (by positivity [Real.pi_pos]))
    (proxy_logarithm_coercive_on_cut_closure B i p le_rfl left)
    (fun w hw => (proxy_closure_common_right_strip B (closure_mono inter_subset_left hw)).1)
    ?_ (exists_weightedValue_growth_on_cut_tail B growth i left hstart hready H hH.le)
    hreal ?_ ?_ hz
  · intro T
    obtain ⟨radius, hradius⟩ := re_coercive_on_proxy_closure B i T
    exact ⟨radius, fun w hw hnorm => hradius w (closure_mono inter_subset_left hw) hnorm⟩
  · intro w hw
    exact norm_weightedValue_le_on_cut_frontier B growth i left H height hH.le hheight
      hstart hready hsafe hfrontier hcolumn hw
  · intro w _hw
    simpa only [sub_sub_cancel] using herror w

end Hilbert16.PackageProofs.WeightedMaximum
