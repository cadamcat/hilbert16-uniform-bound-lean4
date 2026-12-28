import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BranchAvoidance
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.FixedColumnMaximum
import Hilbert16.Separation.WeightedCorrection
import Hilbert16.Separation.WeightedFrontier
import Hilbert16.Separation.WeightedRealBounds
/-!
The original coupled growth cancels the damping on the whole fixed-cut
closure. The reference-scale comparison then gives the weighted growth
in the actual holomorphic logarithmic coordinate used by the maximum
principle. Source: §3, lines 823–832 and 855–898.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The continuous damped modulus obeys its path-constant bound on the
entire fixed-cut closure, without any continuity assumption on the barrier. -/
theorem damped_proxy_value_le_on_cut_closure (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (L : CoupledLeftColumns G B growth)
    (i : ι) {z : ℂ}
    (hz : z ∈ closure (B.domain i ∩ {w : ℂ | L.column i < w.re})) :
    ‖B.value i z‖ * Real.exp (-growth.constant * (B.scale i p z).re) ≤
      Real.exp (growth.constant * (A.test i).path.enteringExceptional p) := by
  let U := B.domain i ∩ {w : ℂ | L.column i < w.re}
  have hscale : ContinuousOn (fun w => (B.scale i p w).re) (closure U) :=
    Complex.continuous_re.comp_continuousOn
      ((B.scale_holomorphic i p le_rfl).continuousOn.mono (closure_mono inter_subset_left))
  have hcontinuous : ContinuousOn
      (fun w => ‖B.value i w‖ * Real.exp (-growth.constant * (B.scale i p w).re))
      (closure U) :=
    ((B.value_continuous i).mono (B.cut_closure_window i (L.backstep i)
      fun u hu => growth.proxy_ready i u (L.ready_forward i u hu))).norm.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hscale))
  apply le_on_closure (s := U) ?_ hcontinuous continuousOn_const hz
  intro w hw
  have hvalue := norm_le_exp_of_logPlusNorm_le
    (growth.growth i w hw.1 (L.ready_forward i w.re hw.2.le)
      ((L.commonStart_backstep i).trans hw.2.le))
  calc
    _ ≤ Real.exp (growth.constant * (B.scale i p w).re +
        growth.constant * (A.test i).path.enteringExceptional p) *
        Real.exp (-growth.constant * (B.scale i p w).re) :=
      mul_le_mul_of_nonneg_right hvalue (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The actual weighted value has its original reference-scale growth
on every point of the fixed-cut closure. -/
theorem norm_coupledWeightedValue_le_growth_on_cut_closure (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (L : CoupledLeftColumns G B growth)
    (i : ι) (H : ℝ) (hH : 0 ≤ H) {z : ℂ}
    (hz : z ∈ closure (B.domain i ∩ {w : ℂ | L.column i < w.re})) :
    ‖coupledWeightedValue B i H growth.constant z‖ ≤
      Real.exp (growth.constant * (A.test i).path.enteringExceptional p) *
        Real.exp (H * B.comparison * (A.test i).path.scale p z.re) := by
  have hx : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
    B.barrier_bound i z (closure_mono inter_subset_left hz)
  rw [norm_coupledWeightedValue]
  calc
    _ = (‖B.value i z‖ * Real.exp (-growth.constant * (B.scale i p z).re)) *
        Real.exp (H * B.x i z) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (growth.constant * (A.test i).path.enteringExceptional p) *
        Real.exp (H * B.x i z) := mul_le_mul_of_nonneg_right
      (damped_proxy_value_le_on_cut_closure B growth L i hz) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hx hH)) (Real.exp_pos _).le

/-- On the whole closed-domain tail, every retained real reference scale
is controlled by the exponential of its actual proxy logarithm. Numerical
tail errors are transferred by continuity, without extending the moduli. -/
theorem exists_proxy_reference_scale_bound_on_closure_tail (B : CoupledProxyFamily G)
    (i : ι) (r : Fin m) (hpr : p ≤ r) :
    ∃ radius : ℝ, ∀ z ∈ closure (B.domain i), radius ≤ ‖z‖ →
      (A.test i).path.scale r z.re ≤ Real.exp 2 * Real.exp (B.logarithm i r z).re := by
  have hevent : ∀ᶠ u : ℝ in atTop,
      (A.test i).geometry.error.value u ≤ 1 ∧ B.error.value u ≤ 1 := by
    filter_upwards [(A.test i).geometry.error.tends_zero.eventually (gt_mem_nhds zero_lt_one),
      B.error.tends_zero.eventually (gt_mem_nhds zero_lt_one)] with u hgeo herr
    exact ⟨hgeo.le, herr.le⟩
  obtain ⟨start, hstart⟩ := eventually_atTop.mp hevent
  let V := B.domain i ∩ {w : ℂ | start < w.re}
  have hreference : Continuous (fun w : ℂ => (A.test i).path.scale r w.re) :=
    Real.continuous_exp.comp
      (((A.test i).path.referenceLog_smooth r).continuous.comp Complex.continuous_re)
  have hlog : ContinuousOn (fun w => (B.logarithm i r w).re) (closure V) :=
    Complex.continuous_re.comp_continuousOn
      ((B.logarithm_holomorphic i r (Or.inl hpr)).continuousOn.mono
        (closure_mono inter_subset_left))
  have hbound (w : ℂ) (hw : w ∈ V) :
      (A.test i).path.scale r w.re ≤ Real.exp 2 * Real.exp (B.logarithm i r w).re := by
    obtain ⟨hgeo, herr⟩ := hstart w.re hw.2.le
    have hlogLower := proxy_logarithm_re_lower B hpr hw.1
    calc
      _ ≤ Real.exp ((B.logarithm i r w).re + 2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_add, mul_comm]
  refine ⟨start + A.commonBound ^ 2 + 1, ?_⟩
  intro z hz hnorm
  obtain ⟨hre, him⟩ := proxy_closure_common_right_strip B hz
  have hnormUpper : ‖z‖ ≤ z.re + A.commonBound ^ 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hre] at h
    linarith
  have hlate : start < z.re := by linarith
  have hzV : z ∈ closure V :=
    (isOpen_lt continuous_const Complex.continuous_re).closure_inter ⟨hz, hlate⟩
  exact le_on_closure hbound hreference.continuousOn
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hlog)) hzV

/-- The actual weighted tail growth required by the two-stage maximum
principle holds on the closure of the original fixed cut. -/
theorem exists_coupledWeightedValue_growth_on_cut_tail (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (L : CoupledLeftColumns G B growth)
    (i : ι) (H : ℝ) (hH : 0 ≤ H) :
    ∃ radius : ℝ, ∀ z ∈ closure (B.domain i ∩ {w : ℂ | L.column i < w.re}),
      radius ≤ ‖z‖ → ‖coupledWeightedValue B i H growth.constant z‖ ≤
        Real.exp (growth.constant * (A.test i).path.enteringExceptional p) *
          Real.exp ((H * B.comparison * Real.exp 2) * Real.exp (B.logarithm i p z).re) := by
  obtain ⟨radius, hradius⟩ := exists_proxy_reference_scale_bound_on_closure_tail B i p le_rfl
  refine ⟨radius, ?_⟩
  intro z hz hnorm
  have href := hradius z (closure_mono inter_subset_left hz) hnorm
  apply (norm_coupledWeightedValue_le_growth_on_cut_closure B growth L i H hH hz).trans
  apply mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (H * B.comparison) * (Real.exp 2 * Real.exp (B.logarithm i p z).re) :=
      mul_le_mul_of_nonneg_left href (mul_nonneg hH B.comparison_positive.le)
    _ = _ := by ring

/-- With actual growth and safe-column data, only the holomorphic
correction and its norm bound remain as inputs to the weighted maximum.
Every growth and real-ray constant disappears from its conclusion. -/
theorem norm_coupledWeightedValue_le_boundary_add_correction
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (L : CoupledLeftColumns G B growth) (preliminary : PreliminaryCoupledDecay G B)
    (i : ι) (H : ℝ) (hH : 0 ≤ H) {g : ℂ → ℂ} {correction : ℝ}
    (hg : DiffContOnCl ℂ g (B.domain i ∩ {w : ℂ | L.column i < w.re}))
    (hCorrection : 0 ≤ correction)
    (herror : ∀ z ∈ closure (B.domain i ∩ {w : ℂ | L.column i < w.re}),
      ‖coupledWeightedValue B i H growth.constant z - g z‖ ≤ correction)
    {z : ℂ} (hz : z ∈ B.domain i ∩ {w : ℂ | L.column i < w.re}) :
    ‖coupledWeightedValue B i H growth.constant z‖ ≤
      Real.exp (H * sSup (leftProxyHeights B i (L.column i))) + 2 * correction := by
  exact norm_coupledWeightedValue_le_of_holomorphic_correction B preliminary i
    (L.column i) H growth.constant hH growth.constant_positive.le (L.backstep i)
    (fun u hu => growth.proxy_ready i u (L.ready_forward i u hu)) hg
    (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg hH B.comparison_positive.le) (Real.exp_pos _).le)
    (Real.exp_pos _).le hCorrection
    (exists_coupledWeightedValue_growth_on_cut_tail B growth L i H hH)
    (fun w hw => norm_coupledWeightedValue_le_on_cut_frontier B growth L i H hH hw) herror hz

end Hilbert16.Separation

#print axioms Hilbert16.Separation.damped_proxy_value_le_on_cut_closure
#print axioms Hilbert16.Separation.norm_coupledWeightedValue_le_growth_on_cut_closure
#print axioms Hilbert16.Separation.exists_proxy_reference_scale_bound_on_closure_tail
#print axioms Hilbert16.Separation.exists_coupledWeightedValue_growth_on_cut_tail
#print axioms Hilbert16.Separation.norm_coupledWeightedValue_le_boundary_add_correction
