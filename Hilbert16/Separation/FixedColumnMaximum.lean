import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.AngularMaximum
import Hilbert16.Separation.EventualTwoStageMaximum
import Hilbert16.Separation.ProxyAngularClosure
import Hilbert16.Separation.ProxyCoercivity
import Hilbert16.Separation.WeightedCorrection
import Hilbert16.Separation.WeightedRealBounds
/-!
Actual proxy coordinates give the two-stage corrected maximum estimate
on every fixed left-cut domain. Only their eventual angular ranges are
used, so the selected left column is preserved throughout the proof.
Source: §3, lines 833–899.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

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
  refine ⟨start + A.commonBound ^ 2 + 1, ?_⟩
  intro z hz hnorm
  have hzFull : z ∈ closure (B.domain i) := closure_mono inter_subset_left hz
  obtain ⟨hre, him⟩ := proxy_closure_common_right_strip B hzFull
  have hnormUpper : ‖z‖ ≤ z.re + A.commonBound ^ 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hre] at h
    linarith
  have hlate : start < z.re := by linarith
  have hzLate : z ∈ closure (B.domain i ∩ {w : ℂ | start < w.re}) :=
    (isOpen_lt continuous_const Complex.continuous_re).closure_inter ⟨hzFull, hlate⟩
  exact (hstart start le_rfl r hpr z hzLate).2

/-- A bounded holomorphic correction of the ACTUAL weighted value
gives the final maximum estimate on its original fixed left domain.
All preliminary decay and growth constants disappear. -/
theorem norm_coupledWeightedValue_le_of_holomorphic_correction
    (B : CoupledProxyFamily G) (preliminary : PreliminaryCoupledDecay G B)
    (i : ι) (left H D : ℝ) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hwleft : (A.test i).workingAnchor - R.backstep ≤ left)
    (hwready : ∀ u, left ≤ u → B.far.threshold.Ready (A.test i).path u)
    {g : ℂ → ℂ} {growthAmplitude growthCoefficient boundary correction : ℝ}
    (hg : DiffContOnCl ℂ g (B.domain i ∩ {w : ℂ | left < w.re}))
    (hAmplitude : 0 ≤ growthAmplitude) (hCoefficient : 0 ≤ growthCoefficient)
    (hBoundary : 0 ≤ boundary) (hCorrection : 0 ≤ correction)
    (hgrowth : ∃ R : ℝ, ∀ z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re}), R ≤ ‖z‖ →
      ‖coupledWeightedValue B i H D z‖ ≤ growthAmplitude *
        Real.exp (growthCoefficient * Real.exp (B.logarithm i p z).re))
    (hfront : ∀ z ∈ frontier (B.domain i ∩ {w : ℂ | left < w.re}),
      ‖coupledWeightedValue B i H D z‖ ≤ boundary)
    (herror : ∀ z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re}),
      ‖coupledWeightedValue B i H D z - g z‖ ≤ correction)
    {z : ℂ} (hz : z ∈ B.domain i ∩ {w : ℂ | left < w.re}) :
    ‖coupledWeightedValue B i H D z‖ ≤ boundary + 2 * correction := by
  obtain ⟨δ, hδ, hhalf, hfull⟩ := exists_common_angular_margin
    (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨realBound, _, hreal⟩ := exists_coupledWeightedValue_real_locus_bound
    B preliminary i left H D hH hD hwleft hwready
  exact norm_le_of_holomorphic_correction_of_eventual_angles
    ((B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)) hg
    (diffContOnCl_proxy_logarithm_cut B i p le_rfl left)
    (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    hδ.le hhalf hfull hAmplitude hCoefficient hBoundary hCorrection
    (proxy_logarithm_eventual_half_ranges_on_fixed_cut B i p le_rfl left δ hδ)
    (proxy_logarithm_coercive_on_cut_closure B i p le_rfl left)
    hgrowth hreal hfront herror hz

end Hilbert16.Separation

#print axioms Hilbert16.Separation.proxy_logarithm_eventual_half_ranges_on_fixed_cut
#print axioms Hilbert16.Separation.norm_coupledWeightedValue_le_of_holomorphic_correction
