import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WeightedMaximum.DomainArea
import Hilbert16.PackageProofs.WeightedMaximum.ProxyAngularClosure
import Hilbert16.PackageProofs.WeightedMaximum.ProxyCoercivity
import Hilbert16.PackageProofs.WeightedMaximum.ProxyLogarithms
/-!
# Logarithmic coordinates on an unchanged cut

The eventual angular ranges and reference-scale comparison are measured
on the closure of the original cut. A norm radius restricts only the tail;
the selected left column stays fixed.
Source: 03-separation.tex:855–883.
-/

noncomputable section

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.PackageProofs.WeightedMaximum

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every positive angular enlargement gives the actual proxy's
eventual half-strip ranges on ANY chosen fixed-cut closure. -/
theorem proxy_logarithm_eventual_half_ranges_on_fixed_cut (B : CoupledProxyFamily G)
    (i : ι) (r : Fin m) (hpr : p ≤ r) (left δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re}), R ≤ ‖z‖ →
      (0 ≤ z.im → -δ ≤ (B.logarithm i r z).im ∧
        (B.logarithm i r z).im ≤ Real.pi / 2 + δ) ∧
      (z.im ≤ 0 → -(Real.pi / 2 + δ) ≤ (B.logarithm i r z).im ∧
        (B.logarithm i r z).im ≤ δ) := by
  obtain ⟨start, hstart⟩ := exists_proxy_logarithm_angular_closure_tail B δ hδ i
  refine ⟨start + A.commonBound + 1, ?_⟩
  intro z hz hnorm
  have hzFull : z ∈ closure (B.domain i) := closure_mono inter_subset_left hz
  obtain ⟨hre, him⟩ := proxy_closure_common_right_strip B hzFull
  have hnormUpper : ‖z‖ ≤ z.re + A.commonBound := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hre] at h
    linarith
  have hlate : start < z.re := by linarith
  have hzLate : z ∈ closure (B.domain i ∩ {w : ℂ | start < w.re}) :=
    (isOpen_lt continuous_const Complex.continuous_re).closure_inter ⟨hzFull, hlate⟩
  exact (hstart start le_rfl r hpr z hzLate).2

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
  refine ⟨start + A.commonBound + 1, ?_⟩
  intro z hz hnorm
  obtain ⟨hre, him⟩ := proxy_closure_common_right_strip B hz
  have hnormUpper : ‖z‖ ≤ z.re + A.commonBound := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hre] at h
    linarith
  have hlate : start < z.re := by linarith
  have hzV : z ∈ closure V :=
    (isOpen_lt continuous_const Complex.continuous_re).closure_inter ⟨hz, hlate⟩
  exact le_on_closure hbound hreference.continuousOn
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hlog)) hzV

end Hilbert16.PackageProofs.WeightedMaximum
