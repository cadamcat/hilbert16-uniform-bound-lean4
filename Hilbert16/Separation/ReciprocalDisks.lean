import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CoupledSlices
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.ProxyRemainder
import Hilbert16.Separation.RateTransport
import Hilbert16.Separation.SideWidth
/-!
Reciprocal-rate transport admits physical disks inside the actual coupled
domain. Numerical logarithm and gap floors are transported from the center;
the disk retains its explicit margin to the selected real start.
Source: §3, lines 959–1001 and 1017–1031.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The small second-rate estimate bounds the derivative of the actual
reciprocal rate in the physical real coordinate. -/
theorem abs_deriv_inv_path_rate_le (geometry : AngularGeometry P) (j : Fin m)
    {u : ℝ} (hu : geometry.commonStart < u) :
    |deriv (fun v => (P.rate j v)⁻¹) u| ≤ geometry.error.value u := by
  have hroom : (geometry.room true j).start < u := by rwa [geometry.common_start]
  have hrate := geometry.rates_positive true j u hroom
  have hsecond := geometry.second_rate_small true j j u hroom
  rw [((differentiable_path_rate P j u).hasDerivAt.fun_inv hrate.ne').deriv,
    abs_div, abs_neg, abs_of_nonneg (sq_nonneg (P.rate j u))]
  exact (div_le_iff₀ (sq_pos_of_pos hrate)).mpr hsecond

/-- The actual reciprocal rate is Lipschitz on every real interval with
a common error bound; the endpoints may occur in either order. -/
theorem abs_inv_path_rate_sub_le (geometry : AngularGeometry P) (j : Fin m)
    {u v η : ℝ} (hu : geometry.commonStart < u) (hv : geometry.commonStart < v)
    (herror : ∀ w ∈ uIcc u v, geometry.error.value w ≤ η) :
    |(P.rate j v)⁻¹ - (P.rate j u)⁻¹| ≤ η * |v - u| := by
  have hstart (w : ℝ) (hw : w ∈ uIcc u v) : geometry.commonStart < w :=
    (lt_min hu hv).trans_le hw.1
  have hrate (w : ℝ) (hw : w ∈ uIcc u v) : P.rate j w ≠ 0 :=
    (geometry.rates_positive true j w (by rw [geometry.common_start]; exact hstart w hw)).ne'
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => (P.rate j w)⁻¹)
    (fun w hw => ((differentiable_path_rate P j w).hasDerivAt.fun_inv (hrate w hw)).differentiableAt)
    (fun w hw => by simpa only [Real.norm_eq_abs] using
      (abs_deriv_inv_path_rate_le geometry j (hstart w hw)).trans (herror w hw))
    (convex_uIcc u v) left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using h

/-- On a physical interval shorter than half a reciprocal center rate,
every actual rate is at most twice its center value. -/
theorem path_rate_le_two_mul_on_reciprocal_interval (geometry : AngularGeometry P)
    (j : Fin m) {u radius : ℝ} (hradius : 0 ≤ radius)
    (hstart : geometry.commonStart < u - radius)
    (herror : ∀ v ∈ Icc (u - radius) (u + radius), geometry.error.value v ≤ 1)
    (hsmall : radius ≤ 1 / (2 * P.rate j u)) :
    ∀ v ∈ Icc (u - radius) (u + radius), P.rate j v ≤ 2 * P.rate j u := by
  have hu : geometry.commonStart < u := hstart.trans_le (by linarith)
  have hrateu := geometry.rates_positive true j u (by rwa [geometry.common_start])
  have huI : u ∈ Icc (u - radius) (u + radius) := ⟨by linarith, by linarith⟩
  intro v hv
  have hvstart := hstart.trans_le hv.1
  have hratev := geometry.rates_positive true j v (by rwa [geometry.common_start])
  have hnear : |v - u| ≤ radius := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hdiff := abs_inv_path_rate_sub_le geometry j hu hvstart
    (fun w hw => herror w (uIcc_subset_Icc huI hv hw))
  rw [one_mul] at hdiff
  have hbound := hdiff.trans (hnear.trans hsmall)
  have hidentity : 1 / P.rate j u = 1 / (2 * P.rate j u) + 1 / (2 * P.rate j u) := by
    field_simp; ring
  have hinverse : 1 / (2 * P.rate j u) ≤ 1 / P.rate j v := by
    have h := (abs_le.mp hbound).1
    simp only [← one_div] at h
    linarith only [h, hidentity]
  exact (one_div_le_one_div (by positivity) hratev).mp hinverse

/-- On that same interval both the owning reference logarithm and all
its later gaps lose at most twice the center rate times the radius. -/
theorem reference_log_and_gaps_local_variation (geometry : AngularGeometry P)
    (j : Fin m) {u radius : ℝ} (hradius : 0 ≤ radius)
    (hstart : geometry.commonStart < u - radius)
    (herror : ∀ v ∈ Icc (u - radius) (u + radius), geometry.error.value v ≤ 1)
    (hsmall : radius ≤ 1 / (2 * P.rate j u)) :
    ∀ v ∈ Icc (u - radius) (u + radius),
      |P.referenceLog j v - P.referenceLog j u| ≤ 2 * P.rate j u * radius ∧
      ∀ l, j < l →
        |(P.referenceLog j v - P.referenceLog l v) -
          (P.referenceLog j u - P.referenceLog l u)| ≤ 2 * P.rate j u * radius := by
  let S := Icc (u - radius) (u + radius)
  have hu : u ∈ S := ⟨by linarith, by linarith⟩
  have hstartS (v : ℝ) (hv : v ∈ S) : (geometry.room true j).start < v := by
    rw [geometry.common_start]
    exact hstart.trans_le hv.1
  have hrate := path_rate_le_two_mul_on_reciprocal_interval geometry j hradius hstart herror hsmall
  have hrateu := geometry.rates_positive true j u (hstartS u hu)
  have href (l : Fin m) (v : ℝ) : HasDerivAt (P.referenceLog l) (P.rate l v) v :=
    ((P.referenceLog_smooth l).differentiable (by simp) v).hasDerivAt
  intro v hv
  have hnear : |v - u| ≤ radius := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
  constructor
  · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * P.rate j u)
      (fun w (_hw : w ∈ S) => (href j w).hasDerivWithinAt)
      (fun w hw => by
        rw [Real.norm_eq_abs, abs_of_pos (geometry.rates_positive true j w (hstartS w hw))]
        exact hrate w hw) (convex_Icc _ _) hu hv
    simp only [Real.norm_eq_abs] at h
    exact h.trans
      (mul_le_mul_of_nonneg_left hnear (by positivity))
  · intro l hjl
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * P.rate j u)
      (fun w (_hw : w ∈ S) => ((href j w).sub (href l w)).hasDerivWithinAt)
      (fun w hw => by
        have horder := geometry.real_rate_order true j j l w (hstartS w hw) hjl
        have hpositive := geometry.rates_positive true l w (by
          rw [geometry.common_start]
          exact hstart.trans_le hw.1)
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr horder)]
        linarith only [hrate w hw, hpositive]) (convex_Icc _ _) hu hv
    simp only [Real.norm_eq_abs] at h
    exact h.trans
      (mul_le_mul_of_nonneg_left hnear (by positivity))

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- Local common error bounds and center logarithm/gap floors put an
entire closed disk inside the domain, with a strict margin to its left start. -/
theorem closedBall_subset_proxy_domain_of_local_errors (B : CoupledProxyFamily G)
    {i : ι} {z : ℂ}
    (hstart : (B.narrowing i).geometry.commonStart < z.re)
    (hmargin : (B.narrowing i).geometry.commonStart + 1 / (32 * (A.test i).path.rate p z.re) < z.re)
    (herror : ∀ v ∈ Icc (z.re - 1 / (32 * (A.test i).path.rate p z.re))
        (z.re + 1 / (32 * (A.test i).path.rate p z.re)),
      (A.test i).geometry.error.value v ≤ 1 ∧ B.error.value v ≤ 1 / 4)
    (hreference : 19 ≤ (A.test i).path.referenceLog p z.re)
    (hgap : ∀ l, p < l → 4 + Real.log (8 * (1 + |B.sideWeight| * (m : ℝ))) ≤
      (A.test i).path.referenceLog p z.re - (A.test i).path.referenceLog l z.re)
    (hheight : |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re)) :
    Metric.closedBall z (1 / (32 * (A.test i).path.rate p z.re)) ⊆ B.domain i := by
  let rate := (A.test i).path.rate p z.re
  let radius := 1 / (32 * rate)
  have hrate : 0 < rate := (B.narrowing i).geometry.rates_positive true p z.re (by
    rwa [(B.narrowing i).geometry.common_start])
  have hradius : 0 < radius := by dsimp only [radius]; positivity
  have hleft : (A.test i).geometry.commonStart < z.re - radius := by
    have h := commonStart_le_narrowing (A.test i).geometry p (B.narrowing i)
    change (B.narrowing i).geometry.commonStart + radius < z.re at hmargin
    linarith
  have hsmall : radius ≤ 1 / (2 * rate) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hpay : 2 * rate * radius = 1 / 16 := by dsimp only [radius]; field_simp; ring
  have hwide : 2 * radius < 1 / (8 * rate) := by
    apply (lt_div_iff₀ (by positivity : 0 < 8 * rate)).mpr
    nlinarith only [hpay]
  have hrates := path_rate_le_two_mul_on_reciprocal_interval (A.test i).geometry p
    hradius.le hleft (fun v hv => (herror v hv).1) hsmall
  have hvariation := reference_log_and_gaps_local_variation (A.test i).geometry p
    hradius.le hleft (fun v hv => (herror v hv).1) hsmall
  intro w hw
  have hdist : ‖w - z‖ ≤ radius := mem_closedBall_iff_norm.mp hw
  have hre := abs_le.mp ((Complex.abs_re_le_norm (w - z)).trans hdist)
  simp only [Complex.sub_re] at hre
  have hwI : w.re ∈ Icc (z.re - radius) (z.re + radius) := ⟨by linarith, by linarith⟩
  have hwstart : (B.narrowing i).geometry.commonStart < w.re := by
    change (B.narrowing i).geometry.commonStart + radius < z.re at hmargin
    linarith [hwI.1]
  have hlocal := hvariation w.re hwI
  rw [hpay] at hlocal
  have hreferencew : 18 ≤ (A.test i).path.referenceLog p w.re := by
    linarith only [hreference, (abs_le.mp hlocal.1).1]
  have hsides (sign : Bool) : 1 / (4 * (A.test i).path.rate p w.re) ≤
      ((B.narrowing i).geometry.room sign p).side w.re := by
    apply proxy_side_width_of_numerical_bounds B i sign hwstart
      (herror w.re hwI).1 (herror w.re hwI).2 hreferencew
    intro l hpl
    linarith only [hgap l hpl, (abs_le.mp (hlocal.2 l hpl)).1]
  have hratew := (B.narrowing i).geometry.rates_positive true p w.re (by
    rwa [(B.narrowing i).geometry.common_start])
  have hwidth : 1 / (8 * rate) ≤ 1 / (4 * (A.test i).path.rate p w.re) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hrates w.re hwI])
  have him : |w.im| ≤ 2 * radius := by
    have himdiff := (Complex.abs_im_le_norm (w - z)).trans hdist
    simp only [Complex.sub_im] at himdiff
    have htriangle : |w.im| ≤ |w.im - z.im| + |z.im| := by
      simpa only [sub_zero] using abs_sub_le w.im z.im 0
    change |z.im| ≤ radius at hheight
    linarith
  have himsmall := (him.trans_lt hwide).trans_le hwidth
  apply outerSideStrip_subset_fullCoupledDomain (B.narrowing i).geometry p
  exact ⟨hwstart, by linarith [(abs_lt.mp himsmall).1, hsides false],
    (abs_lt.mp himsmall).2.trans_le (hsides true)⟩

/-- One permitted target threshold admits all these physical disks. No
readiness hypothesis is needed at intermediate real columns. -/
theorem exists_proxy_reciprocal_rate_disk_threshold (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (z : ℂ), (B.narrowing i).geometry.commonStart < z.re →
        far.threshold.Ready (A.test i).path z.re →
        (B.narrowing i).geometry.commonStart + 1 / (32 * (A.test i).path.rate p z.re) < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) →
        Metric.closedBall z (1 / (32 * (A.test i).path.rate p z.re)) ⊆ B.domain i := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((A.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one)).and
      (B.error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))))
  obtain ⟨clock, hclock, hfloor⟩ := exists_coupled_threshold_real_floor base (T + 1)
  let level := max 19 (4 + Real.log (8 * (1 + |B.sideWeight| * (m : ℝ))))
  let far := enlargeCoupledFarThreshold clock level
  refine ⟨far, fun i u h => hclock i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i z hstart hready hmargin hheight
  have hpath := (B.narrowing i).geometry.path_start.trans_lt hstart
  have htime := hfloor i z.re hpath.le (raiseComparisonThreshold_ready_base hready)
  have hreference : 19 ≤ (A.test i).path.referenceLog p z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  have hrate : 1 ≤ (A.test i).path.rate p z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    change level ≤ (A.test i).path.rate p z.re at h
    have hlevel : 19 ≤ level := le_max_left _ _
    linarith
  have hradius : 1 / (32 * (A.test i).path.rate p z.re) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  apply closedBall_subset_proxy_domain_of_local_errors B hstart hmargin ?_ hreference ?_ hheight
  · intro v hv
    have htv : T ≤ v := by linarith only [htime, hradius, hv.1]
    have hcv : (A.test i).geometry.commonStart < v := by
      have h := commonStart_le_narrowing (A.test i).geometry p (B.narrowing i)
      linarith only [h, hmargin, hv.1]
    exact ⟨(A.geometry_error_bound i v ((A.test i).cut_lt_of_commonStart_lt hcv).le).trans
      (hT v htv).1.le, (hT v htv).2.le⟩
  · intro l hpl
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons p l hpl
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    have hlevel : 4 + Real.log (8 * (1 + |B.sideWeight| * (m : ℝ))) ≤ level := le_max_right _ _
    linarith

/-- Actual dependent retained and preceding remainders have common
all-order derivative bounds at the reciprocal owning-rate scale. -/
theorem exists_proxyTriangularRemainder_rate_derivatives (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r : Fin m), p.val ≤ r.val + 1 → r ∉ Set.range F.freeNode →
        ∀ (s : ℕ) (z : ℂ), (B.narrowing i).geometry.commonStart < z.re →
          far.threshold.Ready (A.test i).path z.re →
          (B.narrowing i).geometry.commonStart + 1 / (32 * (A.test i).path.rate p z.re) < z.re →
          |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) →
          ‖iteratedDeriv s (proxyTriangularRemainder B i r) z‖ ≤
            s.factorial * (1 + (R.taylorOrder + 1 : ℝ) * A.commonBound) *
              (32 * (A.test i).path.rate p z.re) ^ s := by
  obtain ⟨U, hU⟩ := exists_proxyTriangularRemainder_cauchy_bound B
  obtain ⟨disk, hdiskBase, hdisk⟩ := exists_proxy_reciprocal_rate_disk_threshold B base
  obtain ⟨clock, hclock, hfloor⟩ := exists_coupled_threshold_real_floor disk (U + 1)
  let far := enlargeCoupledFarThreshold clock 1
  refine ⟨far, fun i u h => hdiskBase i u (hclock i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i r hindex hr s z hstart hready hmargin hheight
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
  have h := hU i r hindex hr s z _ hradius
    (hdisk i z hstart (hclock i z.re (raiseComparisonThreshold_ready_base hready)) hmargin hheight)
    (by linarith only [htime, hradiusSmall])
  simpa only [one_div, inv_pow, div_eq_mul_inv, one_mul, inv_inv] using h

end Hilbert16.Separation

#print axioms Hilbert16.Separation.abs_deriv_inv_path_rate_le
#print axioms Hilbert16.Separation.abs_inv_path_rate_sub_le
#print axioms Hilbert16.Separation.path_rate_le_two_mul_on_reciprocal_interval
#print axioms Hilbert16.Separation.reference_log_and_gaps_local_variation
#print axioms Hilbert16.Separation.closedBall_subset_proxy_domain_of_local_errors
#print axioms Hilbert16.Separation.exists_proxy_reciprocal_rate_disk_threshold
#print axioms Hilbert16.Separation.exists_proxyTriangularRemainder_rate_derivatives
