import Mathlib.Analysis.Complex.Liouville
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.DomainArea
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.ProxyIdentities
/-!
The actual analytic triangular remainder is uniformly bounded on a
common forward tail. Cauchy estimates therefore apply on every admitted
disk, with its real start margin retained explicitly.
Source: §3, lines 321–433 and 959–1001.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The analytic remainder after removing the strict later triangular sum. -/
noncomputable def proxyTriangularRemainder (B : CoupledProxyFamily G)
    (i : ι) (r : Fin m) (z : ℂ) : ℂ :=
  B.logarithm i r z -
    ∑ l ∈ Finset.univ.filter (r < ·), (F.coefficient r l : ℂ) * B.scale i l z

/-- The remainder is analytic near the entire actual closure, including
at the preceding index. -/
theorem analyticOnNhd_proxyTriangularRemainder (B : CoupledProxyFamily G)
    (i : ι) (r : Fin m) (hindex : p.val ≤ r.val + 1) :
    AnalyticOnNhd ℂ (proxyTriangularRemainder B i r) (closure (B.domain i)) :=
  analyticOnNhd_proxy_triangular_remainder B i r hindex

/-- The original common real reference jets bound the actual finite
background polynomial at any real anchor after the original start. -/
theorem norm_reference_background_realTaylor_le (i : ι) (r : Fin m)
    {u v : ℝ} (hu : (A.test i).geometry.commonStart < u) (hv : |v| ≤ 1) :
    ‖realTaylor R.taylorOrder (fun w => ((A.test i).path.referenceBackground w r : ℂ)) u v‖ ≤
      (R.taylorOrder + 1 : ℝ) * A.commonBound := by
  have href : (A.backgroundControl i true r r).reference =
      fun w => ((A.test i).path.referenceBackground w r : ℂ) := by
    funext w
    exact A.background_reference i true r r w
  apply norm_realTaylor_le hv
  intro a ha
  rw [← href]
  exact controlled_background_reference_jet_bound A i true r r (by omega) hu

/-- Unit correction error and unit physical height give a bound depending
only on the original background constant and finite Taylor order. -/
theorem norm_proxyTriangularRemainder_le (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} (hindex : p.val ≤ r.val + 1) (hr : r ∉ Set.range F.freeNode)
    {z : ℂ} (hz : z ∈ B.domain i) (him : |z.im| ≤ 1)
    (herror : (coupledIdentityError B).value z.re ≤ 1) :
    ‖proxyTriangularRemainder B i r z‖ ≤ 1 + (R.taylorOrder + 1 : ℝ) * A.commonBound := by
  obtain ⟨sign, hsign⟩ := hz
  obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hband.1
  have hresidual := norm_proxy_dependent_residual_le_error B hindex hr ⟨sign, hsign⟩
  have htaylor := norm_reference_background_realTaylor_le i r hstart him
  calc
    _ ≤ ‖proxyTriangularRemainder B i r z - realTaylor R.taylorOrder
        (fun w => ((A.test i).path.referenceBackground w r : ℂ)) z.re z.im‖ +
        ‖realTaylor R.taylorOrder
          (fun w => ((A.test i).path.referenceBackground w r : ℂ)) z.re z.im‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (proxyTriangularRemainder B i r z - realTaylor R.taylorOrder
          (fun w => ((A.test i).path.referenceBackground w r : ℂ)) z.re z.im)
        (realTaylor R.taylorOrder
          (fun w => ((A.test i).path.referenceBackground w r : ℂ)) z.re z.im)
    _ ≤ _ := add_le_add (hresidual.trans herror) htaylor

/-- One real floor bounds every dependent retained or preceding analytic
remainder on the full closed tail. Error moduli need no continuity. -/
theorem exists_proxyTriangularRemainder_tail_bound (B : CoupledProxyFamily G) :
    ∃ U : ℝ, ∀ (i : ι) (r : Fin m), p.val ≤ r.val + 1 →
      r ∉ Set.range F.freeNode → ∀ z ∈ closure (B.domain i ∩ {w : ℂ | U < w.re}),
        ‖proxyTriangularRemainder B i r z‖ ≤
          1 + (R.taylorOrder + 1 : ℝ) * A.commonBound := by
  have hheight : Tendsto (fun u : ℝ => A.commonBound * Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      Real.tendsto_exp_neg_atTop_nhds_zero.const_mul A.commonBound
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (((coupledIdentityError B).tends_zero.eventually (gt_mem_nhds zero_lt_one)).and
      (hheight.eventually (gt_mem_nhds zero_lt_one)))
  refine ⟨U, ?_⟩
  intro i r hindex hr z hz
  have hcontinuous : ContinuousOn (fun w => ‖proxyTriangularRemainder B i r w‖)
      (closure (B.domain i ∩ {w : ℂ | U < w.re})) :=
    ((analyticOnNhd_proxyTriangularRemainder B i r hindex).continuousOn.mono
      (closure_mono inter_subset_left)).norm
  apply le_on_closure (s := B.domain i ∩ {w : ℂ | U < w.re}) ?_
    hcontinuous continuousOn_const hz
  intro w hw
  obtain ⟨herr, hsmall⟩ := hU w.re hw.2.le
  exact norm_proxyTriangularRemainder_le B hindex hr hw.1
    ((proxy_domain_exponential_width B hw.1).2.trans hsmall.le) herr.le

/-- The same common remainder bound can be imposed by the permitted
smallest-logarithm comparisons while preserving any previous threshold. -/
theorem exists_proxyTriangularRemainder_threshold (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r : Fin m), p.val ≤ r.val + 1 → r ∉ Set.range F.freeNode →
        ∀ z ∈ B.domain i, far.threshold.Ready (A.test i).path z.re →
          ‖proxyTriangularRemainder B i r z‖ ≤
            1 + (R.taylorOrder + 1 : ℝ) * A.commonBound := by
  obtain ⟨U, hU⟩ := exists_proxyTriangularRemainder_tail_bound B
  obtain ⟨far, hbase, hfloor⟩ := exists_coupled_threshold_real_floor base U
  refine ⟨far, hbase, ?_⟩
  intro i r hindex hr z hz hready
  have hstart : (A.test i).path.start < z.re := by
    obtain ⟨sign, hsign⟩ := hz
    obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
    exact path_start_lt_of_band_mem (A.test i).geometry hband
  exact hU i r hindex hr z (subset_closure ⟨hz, hfloor i z.re hstart.le hready⟩)

/-- Cauchy estimates of every order for the actual remainder on admitted
disks. The radius must fit both the physical domain and the common tail. -/
theorem exists_proxyTriangularRemainder_cauchy_bound (B : CoupledProxyFamily G) :
    ∃ U : ℝ, ∀ (i : ι) (r : Fin m), p.val ≤ r.val + 1 →
      r ∉ Set.range F.freeNode → ∀ (s : ℕ) (z : ℂ) (radius : ℝ), 0 < radius →
        Metric.closedBall z radius ⊆ B.domain i → U + radius < z.re →
          ‖iteratedDeriv s (proxyTriangularRemainder B i r) z‖ ≤
            s.factorial * (1 + (R.taylorOrder + 1 : ℝ) * A.commonBound) / radius ^ s := by
  obtain ⟨U, hU⟩ := exists_proxyTriangularRemainder_tail_bound B
  refine ⟨U, ?_⟩
  intro i r hindex hr s z radius hradius hdisc hmargin
  have htail : Metric.closedBall z radius ⊆ B.domain i ∩ {w : ℂ | U < w.re} := by
    intro w hw
    refine ⟨hdisc hw, ?_⟩
    have hdist : ‖w - z‖ ≤ radius := mem_closedBall_iff_norm.mp hw
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (w - z)).trans hdist)).1
    simp only [Complex.sub_re] at hre
    change U < w.re
    linarith
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s hradius
  · exact (analyticOnNhd_proxyTriangularRemainder B i r hindex).differentiableOn.diffContOnCl_ball
      (hdisc.trans subset_closure)
  · intro w hw
    exact hU i r hindex hr w (subset_closure (htail (Metric.sphere_subset_closedBall hw)))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.analyticOnNhd_proxyTriangularRemainder
#print axioms Hilbert16.Separation.norm_reference_background_realTaylor_le
#print axioms Hilbert16.Separation.norm_proxyTriangularRemainder_le
#print axioms Hilbert16.Separation.exists_proxyTriangularRemainder_tail_bound
#print axioms Hilbert16.Separation.exists_proxyTriangularRemainder_threshold
#print axioms Hilbert16.Separation.exists_proxyTriangularRemainder_cauchy_bound
