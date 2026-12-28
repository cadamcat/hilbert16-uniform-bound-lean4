import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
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
import Hilbert16.Separation.ProxyRemainder
import Hilbert16.Separation.ReciprocalDisks
/-!
The analytic triangular remainder follows its specified real background
with one common vanishing error on the entire domain. Its vertical
oscillation is therefore small even without a disk margin. On admitted
disks, Cauchy's estimate gives a small coefficient of the owning rate.
Source: §3, lines 321–433 and 959–1001.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- Removing the constant term leaves only positive height powers in
the actual finite imaginary Taylor polynomial, at every physical height. -/
theorem norm_realTaylor_sub_reference_le {N : ℕ} {reference : ℝ → ℂ} {u v M : ℝ}
    (hjet : ∀ h, h ≤ N → ‖realJet h reference u‖ ≤ M) :
    ‖realTaylor N reference u v - reference u‖ ≤
      ∑ h ∈ Finset.range N, |v| ^ (h + 1) * M := by
  have heq : realTaylor N reference u v - reference u =
      ∑ h ∈ Finset.range N,
        (Complex.I * (v : ℂ)) ^ (h + 1) / ((h + 1).factorial : ℂ) *
          realJet (h + 1) reference u := by
    unfold realTaylor
    rw [Finset.sum_range_succ']
    simp [realJet]
  rw [heq]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro h hh
  have hfac : (1 : ℝ) ≤ (h + 1).factorial := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (h + 1))
  have hcoeff : |v| ^ (h + 1) / ((h + 1).factorial : ℝ) ≤ |v| ^ (h + 1) :=
    div_le_self (pow_nonneg (abs_nonneg _) _) hfac
  have hj := hjet (h + 1) (by have := Finset.mem_range.mp hh; omega)
  simpa only [norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, norm_natCast, one_mul] using
    mul_le_mul hcoeff hj (norm_nonneg _) (pow_nonneg (abs_nonneg _) _)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

private theorem original_start_lt_of_proxy_mem (B : CoupledProxyFamily G)
    {i : ι} {z : ℂ} (hz : z ∈ B.domain i) : (A.test i).geometry.commonStart < z.re := by
  obtain ⟨sign, hsign⟩ := hz
  obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
  simpa only [(A.test i).geometry.common_start] using hband.1

/-- Every specified real background is uniformly Lipschitz on the
original forward real ray, using the shared first reference jet. -/
theorem norm_reference_background_sub_le (i : ι) (r : Fin m) {u v : ℝ}
    (hu : (A.test i).geometry.commonStart < u) (hv : (A.test i).geometry.commonStart < v) :
    ‖((A.test i).path.referenceBackground v r : ℂ) -
      ((A.test i).path.referenceBackground u r : ℂ)‖ ≤ A.commonBound * |v - u| := by
  let control := A.backgroundControl i true r r
  have href : control.reference = fun w => ((A.test i).path.referenceBackground w r : ℂ) := by
    funext w
    exact A.background_reference i true r r w
  have hdiff : Differentiable ℝ control.reference := control.reference_smooth.differentiable
    (by simp)
  have hbound (w : ℝ) (hw : w ∈ uIcc u v) : ‖deriv control.reference w‖ ≤ A.commonBound := by
    have hstart := (lt_min hu hv).trans_le hw.1
    simpa only [realJet, Function.iterate_one] using
      controlled_background_reference_jet_bound A i true r r (a := 1) (by omega) hstart
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w (_hw : w ∈ uIcc u v) => hdiff w) hbound
    (convex_uIcc u v) left_mem_uIcc right_mem_uIcc
  simpa only [href, Real.norm_eq_abs] using h

/-- One explicit common error absorbs the absolute correction, finite
Taylor residual and all positive-height background Taylor terms. -/
noncomputable def remainderBackgroundError (B : CoupledProxyFamily G) : VanishingModulus where
  value u := (coupledIdentityError B).value u +
    ∑ h ∈ Finset.range R.taylorOrder,
      (A.commonBound * Real.exp (-u)) ^ (h + 1) * A.commonBound
  nonnegative u := add_nonneg ((coupledIdentityError B).nonnegative u)
    (Finset.sum_nonneg fun h _ => mul_nonneg
      (pow_nonneg (mul_nonneg A.commonBound_positive.le (Real.exp_pos _).le) _) A.commonBound_positive.le)
  tends_zero := by
    have hbase : Tendsto (fun u : ℝ => A.commonBound * Real.exp (-u)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        Real.tendsto_exp_neg_atTop_nhds_zero.const_mul A.commonBound
    have hsum : Tendsto (fun u : ℝ => ∑ h ∈ Finset.range R.taylorOrder,
        (A.commonBound * Real.exp (-u)) ^ (h + 1) * A.commonBound) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.range R.taylorOrder) (a := fun _ => (0 : ℝ))
        (fun h _ => by simpa only [zero_pow (Nat.succ_ne_zero _), zero_mul] using
          (hbase.pow (h + 1)).mul_const A.commonBound)
      simpa only [Finset.sum_const_zero] using h
    simpa only [add_zero] using (coupledIdentityError B).tends_zero.add hsum

/-- The actual dependent retained or preceding remainder differs from
its specified REAL background by one common vanishing modulus throughout
the full domain, with no unit-height or left-margin restriction. -/
theorem norm_proxyTriangularRemainder_sub_background_le (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} (hindex : p.val ≤ r.val + 1) (hr : r ∉ Set.range F.freeNode)
    {z : ℂ} (hz : z ∈ B.domain i) :
    ‖proxyTriangularRemainder B i r z - ((A.test i).path.referenceBackground z.re r : ℂ)‖ ≤
      (remainderBackgroundError B).value z.re := by
  let reference : ℝ → ℂ := fun w => ((A.test i).path.referenceBackground w r : ℂ)
  have href : (A.backgroundControl i true r r).reference = reference := by
    funext w
    exact A.background_reference i true r r w
  have hjet (a : ℕ) (ha : a ≤ R.taylorOrder) : ‖realJet a reference z.re‖ ≤ A.commonBound := by
    rw [← href]
    exact controlled_background_reference_jet_bound A i true r r (by omega)
      (original_start_lt_of_proxy_mem B hz)
  have htaylor := norm_realTaylor_sub_reference_le (v := z.im) hjet
  have hwidth := (proxy_domain_exponential_width B hz).2
  have htail : (∑ h ∈ Finset.range R.taylorOrder, |z.im| ^ (h + 1) * A.commonBound) ≤
      ∑ h ∈ Finset.range R.taylorOrder,
        (A.commonBound * Real.exp (-z.re)) ^ (h + 1) * A.commonBound :=
    Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hwidth _) A.commonBound_positive.le
  exact (norm_sub_le_norm_sub_add_norm_sub (proxyTriangularRemainder B i r z)
    (realTaylor R.taylorOrder reference z.re z.im) (reference z.re)).trans
      (add_le_add (norm_proxy_dependent_residual_le_error B hindex hr hz) (htaylor.trans htail))

/-- The entire actual imaginary remainder is uniformly vanishing. -/
theorem abs_im_proxyTriangularRemainder_le (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} (hindex : p.val ≤ r.val + 1) (hr : r ∉ Set.range F.freeNode)
    {z : ℂ} (hz : z ∈ B.domain i) :
    |(proxyTriangularRemainder B i r z).im| ≤ (remainderBackgroundError B).value z.re := by
  simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
    (Complex.abs_im_le_norm (proxyTriangularRemainder B i r z -
      ((A.test i).path.referenceBackground z.re r : ℂ))).trans
        (norm_proxyTriangularRemainder_sub_background_le B hindex hr hz)

/-- Same-real vertical oscillation of the actual analytic remainder
is uniformly small throughout the full domain, even near the real start. -/
theorem norm_proxyTriangularRemainder_sub_of_same_real (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} (hindex : p.val ≤ r.val + 1) (hr : r ∉ Set.range F.freeNode)
    {z w : ℂ} (hz : z ∈ B.domain i) (hw : w ∈ B.domain i) (hreal : w.re = z.re) :
    ‖proxyTriangularRemainder B i r z - proxyTriangularRemainder B i r w‖ ≤
      2 * (remainderBackgroundError B).value z.re := by
  have h₁ := norm_proxyTriangularRemainder_sub_background_le B hindex hr hz
  have h₂ := norm_proxyTriangularRemainder_sub_background_le B hindex hr hw
  rw [hreal] at h₂
  have h := (norm_sub_le_norm_sub_add_norm_sub (proxyTriangularRemainder B i r z)
    ((A.test i).path.referenceBackground z.re r : ℂ) (proxyTriangularRemainder B i r w))
  rw [norm_sub_rev ((A.test i).path.referenceBackground z.re r : ℂ)] at h
  linarith only [h, h₁, h₂]

/-- Cauchy's estimate after subtracting the fixed real background has
a small error divided by radius plus the original common jet constant. -/
theorem norm_deriv_proxyTriangularRemainder_le_of_background_error (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} (hindex : p.val ≤ r.val + 1) (hr : r ∉ Set.range F.freeNode)
    {z : ℂ} {radius ε : ℝ} (hradius : 0 < radius)
    (hdisc : Metric.closedBall z radius ⊆ B.domain i)
    (herror : ∀ w ∈ Metric.sphere z radius, (remainderBackgroundError B).value w.re ≤ ε) :
    ‖deriv (proxyTriangularRemainder B i r) z‖ ≤ ε / radius + A.commonBound := by
  let c : ℂ := ((A.test i).path.referenceBackground z.re r : ℂ)
  have han : AnalyticOnNhd ℂ (fun w => proxyTriangularRemainder B i r w - c)
      (closure (B.domain i)) :=
    fun w hw => (analyticOnNhd_proxyTriangularRemainder B i r hindex w hw).sub analyticAt_const
  have hz : z ∈ B.domain i := hdisc (Metric.mem_closedBall_self hradius.le)
  have hcircle (w : ℂ) (hw : w ∈ Metric.sphere z radius) :
      ‖proxyTriangularRemainder B i r w - c‖ ≤ ε + A.commonBound * radius := by
    have hwdom := hdisc (Metric.sphere_subset_closedBall hw)
    have hdist : ‖w - z‖ = radius := mem_sphere_iff_norm.mp hw
    have hre : |w.re - z.re| ≤ radius := by
      simpa only [Complex.sub_re, hdist] using Complex.abs_re_le_norm (w - z)
    have hbg := norm_reference_background_sub_le i r
      (original_start_lt_of_proxy_mem B hz) (original_start_lt_of_proxy_mem B hwdom)
    exact (norm_sub_le_norm_sub_add_norm_sub (proxyTriangularRemainder B i r w)
      ((A.test i).path.referenceBackground w.re r : ℂ) c).trans (add_le_add
        ((norm_proxyTriangularRemainder_sub_background_le B hindex hr hwdom).trans (herror w hw))
        (hbg.trans (mul_le_mul_of_nonneg_left hre A.commonBound_positive.le)))
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hradius
    (han.differentiableOn.diffContOnCl_ball (hdisc.trans subset_closure)) hcircle
  rw [deriv_sub_const] at h
  exact h.trans_eq (by rw [add_div, mul_div_cancel_right₀ _ hradius.ne'])

/-- One permitted center threshold makes the coefficient of the owning
rate in the actual remainder derivative as small as prescribed. -/
theorem exists_proxyTriangularRemainder_small_derivative (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) {ε : ℝ} (hε : 0 < ε) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r : Fin m), p.val ≤ r.val + 1 → r ∉ Set.range F.freeNode →
        ∀ z : ℂ, (B.narrowing i).geometry.commonStart < z.re →
          far.threshold.Ready (A.test i).path z.re →
          (B.narrowing i).geometry.commonStart + 1 / (32 * (A.test i).path.rate p z.re) < z.re →
          |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) →
          ‖deriv (proxyTriangularRemainder B i r) z‖ ≤
            32 * ε * (A.test i).path.rate p z.re + A.commonBound := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((remainderBackgroundError B).tends_zero.eventually (gt_mem_nhds hε))
  obtain ⟨disk, hdiskBase, hdisk⟩ := exists_proxy_reciprocal_rate_disk_threshold B base
  obtain ⟨clock, hclock, hfloor⟩ := exists_coupled_threshold_real_floor disk (T + 1)
  let far := enlargeCoupledFarThreshold clock 1
  refine ⟨far, fun i u h => hdiskBase i u (hclock i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i r hindex hr z hstart hready hmargin hheight
  have hpath := (B.narrowing i).geometry.path_start.trans_lt hstart
  have htime := hfloor i z.re hpath.le (raiseComparisonThreshold_ready_base hready)
  have hrate : 1 ≤ (A.test i).path.rate p z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact h
  have hradius : 0 < 1 / (32 * (A.test i).path.rate p z.re) := by positivity
  have hradiusSmall : 1 / (32 * (A.test i).path.rate p z.re) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have h := norm_deriv_proxyTriangularRemainder_le_of_background_error B hindex hr hradius
    (hdisk i z hstart (hclock i z.re (raiseComparisonThreshold_ready_base hready)) hmargin hheight)
    (ε := ε) (by
      intro w hw
      have hdist : ‖w - z‖ = 1 / (32 * (A.test i).path.rate p z.re) := mem_sphere_iff_norm.mp hw
      have hre := (abs_le.mp (by simpa only [hdist] using Complex.abs_re_le_norm (w - z))).1
      simp only [Complex.sub_re] at hre
      exact (hT w.re (by linarith only [hre, hradiusSmall, htime])).le)
  exact h.trans_eq (by
    simp only [div_eq_mul_inv, one_mul, inv_inv]
    ring)

/-- A sufficiently large actual preceding slope puts the whole wider
previous-rate tube within the admitted disk-center height range. -/
theorem preceding_tube_height_le_disk_center_height (B : CoupledProxyFamily G)
    {i : ι} (hp : 0 < p.val) {W : ℝ} {z : ℂ}
    (hstart : (B.narrowing i).geometry.commonStart < z.re)
    (hslope : 64 * W ≤ precedingSlope (A.test i).path p hp z.re)
    (hheight : |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) :
    |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) := by
  have hrate := (B.narrowing i).geometry.rates_positive true p z.re (by
    rwa [(B.narrowing i).geometry.common_start])
  have hprevious := (B.narrowing i).geometry.rates_positive true (previousLevel p hp) z.re (by
    rwa [(B.narrowing i).geometry.common_start])
  have h := (le_div_iff₀ hrate).mp hslope
  dsimp only [precedingSlope, precedingGapSpeed] at h
  apply hheight.trans
  apply (div_le_div_iff₀ hprevious (by positivity : 0 < 32 * (A.test i).path.rate p z.re)).mpr
  nlinarith only [h, hrate]

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_realTaylor_sub_reference_le
#print axioms Hilbert16.Separation.norm_reference_background_sub_le
#print axioms Hilbert16.Separation.remainderBackgroundError
#print axioms Hilbert16.Separation.norm_proxyTriangularRemainder_sub_background_le
#print axioms Hilbert16.Separation.abs_im_proxyTriangularRemainder_le
#print axioms Hilbert16.Separation.norm_proxyTriangularRemainder_sub_of_same_real
#print axioms Hilbert16.Separation.norm_deriv_proxyTriangularRemainder_le_of_background_error
#print axioms Hilbert16.Separation.exists_proxyTriangularRemainder_small_derivative
#print axioms Hilbert16.Separation.preceding_tube_height_le_disk_center_height
