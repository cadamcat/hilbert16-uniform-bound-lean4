import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.CoupledSlices
import Hilbert16.Separation.DerivativeBudget
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.FreeCorrections
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.ReciprocalDisks
/-!
The good-contour cosine equation gives original disks at each scale's own
rate. The original free exponentials are holomorphic and uniformly bounded
there, so Cauchy's estimates retain the child's rate rather than an earlier
owning rate. A margin to the original real start is kept explicit.
Source: §2, lines 581–634; §3, lines 321–433 and 959–981.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A good contour with small cosine cannot have physical height less
than one quarter of its own reciprocal rate. -/
theorem good_height_ge_quarter_reciprocal_rate (geometry : AngularGeometry P)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : geometry.commonStart < u)
    (herror : geometry.error.value u ≤ 1) (hepsilon : 2 * geometry.epsilon j ≤ P.rate j u) :
    1 / (4 * P.rate j u) ≤ (geometry.room sign j).good u := by
  have hroom : (geometry.room sign j).start < u := by rwa [geometry.common_start]
  have hrate := geometry.rates_positive sign j u hroom
  have hgood := ((geometry.room sign j).collar_small u hroom).1
  let z := atHeight sign u ((geometry.room sign j).good u)
  have hz : z ∈ (geometry.room sign j).domain := good_height_mem_band _ hroom
  have habs : |z.im| = (geometry.room sign j).good u := by
    dsimp only [z]
    cases sign <;> simp [atHeight_im, lateralSign, abs_of_pos hgood]
  have hangle := geometry.angular_imaginary sign j j z le_rfl hz
  rw [show z.re = u from atHeight_re _ _ _, habs] at hangle
  have hlinear : |z.im * P.rate j u| = (geometry.room sign j).good u * P.rate j u := by
    rw [abs_mul, habs, abs_of_pos hrate]
  have hphase : |((geometry.determination sign j).logarithm j z).im| ≤
      2 * (geometry.room sign j).good u * P.rate j u := by
    have htriangle := abs_add_le
      (((geometry.determination sign j).logarithm j z).im - z.im * P.rate j u)
      (z.im * P.rate j u)
    rw [sub_add_cancel, hlinear] at htriangle
    have hpay := mul_le_mul_of_nonneg_right herror (mul_nonneg hgood.le hrate.le)
    nlinarith only [htriangle, hangle, hpay]
  by_contra hnot
  have hsmall := (lt_div_iff₀ (show 0 < 4 * P.rate j u by positivity)).mp (lt_of_not_ge hnot)
  have hphaseSmall : |((geometry.determination sign j).logarithm j z).im| < 1 / 2 := by
    nlinarith only [hphase, hsmall]
  have hcos := geometry.good_equation sign j u hroom
  change Real.cos (((geometry.determination sign j).logarithm j z).im) = _ at hcos
  have hcosSmall : geometry.epsilon j / P.rate j u ≤ 1 / 2 :=
    (div_le_iff₀ hrate).mpr (by linarith only [hepsilon])
  have hcosLower := Real.one_sub_sq_div_two_le_cos
    (x := ((geometry.determination sign j).logarithm j z).im)
  rw [hcos] at hcosLower
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hphaseSmall
  nlinarith only [hcosLower, hcosSmall, hlo, hhi]

/-- The original side lies still farther out than the good contour. -/
theorem side_height_gt_quarter_reciprocal_rate (geometry : AngularGeometry P)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : geometry.commonStart < u)
    (herror : geometry.error.value u ≤ 1) (hepsilon : 2 * geometry.epsilon j ≤ P.rate j u) :
    1 / (4 * P.rate j u) < (geometry.room sign j).side u := by
  have hroom : (geometry.room sign j).start < u := by rwa [geometry.common_start]
  have hgood := good_height_ge_quarter_reciprocal_rate geometry sign j hu herror hepsilon
  have horder := (geometry.room sign j).ordered u hroom
  have hc := (geometry.room sign j).collar_positive u hroom
  have hs := (geometry.room sign j).side_positive u hroom
  linarith only [hgood, horder.2.1, hc, hs]

/-- Local second-rate and cosine controls give an original closed disk
at the selected child's own rate, with its original left margin. -/
theorem closedBall_subset_original_coupled_of_local_bounds (geometry : AngularGeometry P)
    (j : Fin m) {z : ℂ} (hstart : geometry.commonStart < z.re)
    (hmargin : geometry.commonStart + 1 / (32 * P.rate j z.re) < z.re)
    (herror : ∀ v ∈ Icc (z.re - 1 / (32 * P.rate j z.re))
      (z.re + 1 / (32 * P.rate j z.re)), geometry.error.value v ≤ 1)
    (hepsilon : ∀ v ∈ Icc (z.re - 1 / (32 * P.rate j z.re))
      (z.re + 1 / (32 * P.rate j z.re)), 2 * geometry.epsilon j ≤ P.rate j v)
    (hheight : |z.im| ≤ 1 / (32 * P.rate j z.re)) :
    Metric.closedBall z (1 / (32 * P.rate j z.re)) ⊆ fullCoupledDomain geometry j := by
  let rate := P.rate j z.re
  let radius := 1 / (32 * rate)
  have hrate : 0 < rate := geometry.rates_positive true j z.re (by rwa [geometry.common_start])
  have hradius : 0 < radius := by dsimp only [radius]; positivity
  have hleft : geometry.commonStart < z.re - radius := by
    change geometry.commonStart + radius < z.re at hmargin
    linarith
  have hsmall : radius ≤ 1 / (2 * rate) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hpay : 2 * rate * radius = 1 / 16 := by dsimp only [radius]; field_simp; ring
  have hrates := path_rate_le_two_mul_on_reciprocal_interval geometry j hradius.le hleft herror hsmall
  intro w hw
  have hdist : ‖w - z‖ ≤ radius := mem_closedBall_iff_norm.mp hw
  have hre := (Complex.abs_re_le_norm (w - z)).trans hdist
  simp only [Complex.sub_re] at hre
  have hwreal : w.re ∈ Icc (z.re - radius) (z.re + radius) := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hre
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hwstart := hleft.trans_le hwreal.1
  have hwRate := geometry.rates_positive true j w.re (by rwa [geometry.common_start])
  have himdist := (Complex.abs_im_le_norm (w - z)).trans hdist
  simp only [Complex.sub_im] at himdist
  have hwheight : |w.im| ≤ 2 * radius := by
    have h := abs_add_le (w.im - z.im) z.im
    rw [sub_add_cancel] at h
    change |z.im| ≤ radius at hheight
    linarith only [h, himdist, hheight]
  have himsmall : |w.im| < 1 / (4 * P.rate j w.re) := by
    apply (lt_div_iff₀ (show 0 < 4 * P.rate j w.re by positivity)).mpr
    have h := mul_le_mul hwheight (hrates w.re hwreal) hwRate.le (by positivity : 0 ≤ 2 * radius)
    nlinarith only [h, hpay]
  have hsides (sign : Bool) := side_height_gt_quarter_reciprocal_rate geometry sign j hwstart
    (herror w.re hwreal) (hepsilon w.re hwreal)
  apply outerSideStrip_subset_fullCoupledDomain geometry j
  refine ⟨hwstart, ?_, ?_⟩
  · linarith only [(abs_lt.mp himsmall).1, hsides false]
  · exact (abs_lt.mp himsmall).2.trans (hsides true)

/-- The original free exponential has its own reference norm bound on
the entire original coupled union through that free index. -/
theorem norm_free_exp_le_own_reference (geometry : AngularGeometry P) (t : Fin k)
    {z : ℂ} (hz : z ∈ fullCoupledDomain geometry (F.freeNode t)) :
    ‖Complex.exp (P.freeLog z t)‖ ≤
      Real.exp (P.referenceLog (F.freeNode t) z.re + geometry.error.value z.re) := by
  obtain ⟨sign, j, hj, hband, _⟩ := hz
  have hfree := (geometry.determination sign j).free_identity z
    (geometry.domain_inside sign j hband) t
  have hreal := geometry.angular_real sign j (F.freeNode t) z hj hband
  rw [hfree] at hreal
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr (by have h := (abs_le.mp hreal).2; linarith only [h])

/-- Original own-rate disks give all complex derivatives of the actual
free exponential at its OWN rate and its OWN reference scale. -/
theorem norm_iteratedDeriv_free_exp_le_of_local_bounds (geometry : AngularGeometry P)
    (t : Fin k) (s : ℕ) {z : ℂ} (hstart : geometry.commonStart < z.re)
    (hmargin : geometry.commonStart + 1 / (32 * P.rate (F.freeNode t) z.re) < z.re)
    (herror : ∀ v ∈ Icc (z.re - 1 / (32 * P.rate (F.freeNode t) z.re))
      (z.re + 1 / (32 * P.rate (F.freeNode t) z.re)), geometry.error.value v ≤ 1)
    (hepsilon : ∀ v ∈ Icc (z.re - 1 / (32 * P.rate (F.freeNode t) z.re))
      (z.re + 1 / (32 * P.rate (F.freeNode t) z.re)),
        2 * geometry.epsilon (F.freeNode t) ≤ P.rate (F.freeNode t) v)
    (hheight : |z.im| ≤ 1 / (32 * P.rate (F.freeNode t) z.re)) :
    ‖iteratedDeriv s (fun w => Complex.exp (P.freeLog w t)) z‖ ≤
      s.factorial * Real.exp (P.referenceLog (F.freeNode t) z.re + 2) *
        (32 * P.rate (F.freeNode t) z.re) ^ s := by
  let j := F.freeNode t
  let radius := 1 / (32 * P.rate j z.re)
  have hrate := geometry.rates_positive true j z.re (by rwa [geometry.common_start])
  have hradius : 0 < radius := by dsimp only [radius]; positivity
  have hdisc := closedBall_subset_original_coupled_of_local_bounds geometry j hstart
    hmargin herror hepsilon hheight
  have hpath : Metric.closedBall z radius ⊆ P.domain := by
    intro w hw
    obtain ⟨sign, a, _, hband, _⟩ := hdisc hw
    exact geometry.path_domain sign a hband
  have han : AnalyticOnNhd ℂ (fun w => Complex.exp (P.freeLog w t)) P.domain :=
    fun w hw => (analyticAt_pi_iff.mp (P.freeLog_analytic w hw) t).cexp
  have hleft : geometry.commonStart < z.re - radius := by
    change geometry.commonStart + radius < z.re at hmargin
    linarith
  have hsmall : radius ≤ 1 / (2 * P.rate j z.re) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hvariation := reference_log_and_gaps_local_variation geometry j hradius.le hleft herror hsmall
  have hpay : 2 * P.rate j z.re * radius = 1 / 16 := by
    dsimp only [radius]; field_simp; ring
  have hcircle (w : ℂ) (hw : w ∈ Metric.sphere z radius) :
      ‖Complex.exp (P.freeLog w t)‖ ≤ Real.exp (P.referenceLog j z.re + 2) := by
    have hd : ‖w - z‖ = radius := mem_sphere_iff_norm.mp hw
    have hre := Complex.abs_re_le_norm (w - z)
    rw [hd] at hre
    simp only [Complex.sub_re] at hre
    have hwreal : w.re ∈ Icc (z.re - radius) (z.re + radius) := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp hre
      exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
    have hbound := norm_free_exp_le_own_reference geometry t
      (hdisc (Metric.sphere_subset_closedBall hw))
    apply hbound.trans
    apply Real.exp_le_exp.mpr
    have h := (abs_le.mp (hvariation w.re hwreal).1).2
    linarith only [h, herror w.re hwreal, hpay]
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s hradius
    (han.differentiableOn.diffContOnCl_ball hpath) hcircle
  simpa only [radius, one_div, one_mul, inv_pow, div_eq_mul_inv, inv_inv] using h

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- One permitted threshold supplies all own-rate free-exponential Cauchy
bounds from center readiness alone, retaining only the original left margin. -/
theorem exists_free_exp_own_rate_derivative_threshold (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (t : Fin k) (s : ℕ) (z : ℂ), (A.test i).geometry.commonStart < z.re →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) →
        ‖iteratedDeriv s (fun w => Complex.exp ((A.test i).path.freeLog w t)) z‖ ≤
          s.factorial * Real.exp ((A.test i).path.referenceLog (F.freeNode t) z.re + 2) *
            (32 * (A.test i).path.rate (F.freeNode t) z.re) ^ s := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨clock, hclock, hfloor⟩ := exists_coupled_threshold_real_floor base (T + 1)
  let epsBound : ℝ := ∑ j, Q.epsilon j
  have heps (j : Fin m) : Q.epsilon j ≤ epsBound :=
    Finset.single_le_sum (fun l _ => (Q.epsilon_positive l).le) (Finset.mem_univ j)
  have hepsNonneg : 0 ≤ epsBound := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  let level := max 1 (2 * A.commonBound * epsBound + 2)
  let far := enlargeCoupledFarThreshold clock level
  refine ⟨far, fun i u h => hclock i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i t s z hstart hready hmargin hheight
  let j := F.freeNode t
  let radius := 1 / (32 * (A.test i).path.rate j z.re)
  have hrate : 1 ≤ (A.test i).path.rate j z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons j
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  have hratePos : 0 < (A.test i).path.rate j z.re := zero_lt_one.trans_le hrate
  have hradius : 0 < radius := by dsimp only [radius]; positivity
  have hradiusSmall : radius ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have htime := hfloor i z.re ((A.test i).geometry.path_start.trans_lt hstart).le
    (raiseComparisonThreshold_ready_base hready)
  have hleft : (A.test i).geometry.commonStart < z.re - radius := by
    change (A.test i).geometry.commonStart + radius < z.re at hmargin
    linarith
  have herror (v : ℝ) (hv : v ∈ Icc (z.re - radius) (z.re + radius)) :
      (A.test i).geometry.error.value v ≤ 1 :=
    (A.geometry_error_bound i v ((A.test i).cut_lt_of_commonStart_lt (hleft.trans_le hv.1)).le).trans
      (hT v (by linarith only [htime, hradiusSmall, hv.1])).le
  have hsmall : radius ≤ 1 / (2 * (A.test i).path.rate j z.re) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hvariation := reference_log_and_gaps_local_variation (A.test i).geometry j
    hradius.le hleft herror hsmall
  have hpay : 2 * (A.test i).path.rate j z.re * radius = 1 / 16 := by
    dsimp only [radius]; field_simp; ring
  have hlog : 2 * A.commonBound * epsBound + 2 ≤ (A.test i).path.referenceLog j z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact (le_max_right _ _).trans h
  apply norm_iteratedDeriv_free_exp_le_of_local_bounds (A.test i).geometry t s hstart hmargin herror
    (hheight := hheight)
  intro v hv
  have hvstart := hleft.trans_le hv.1
  have hvroom : ((A.test i).geometry.room true j).start < v := by
    rwa [(A.test i).geometry.common_start]
  have href : 2 * A.commonBound * epsBound ≤ (A.test i).path.referenceLog j v := by
    have h := (abs_le.mp (hvariation v hv).1).1
    linarith only [hlog, h, hpay]
  have hepsMember : (A.test i).geometry.epsilon j ≤ epsBound := by
    rw [Q.epsilon_fixed i j]
    exact heps j
  have hproduct := mul_le_mul hepsMember (A.geometry_bound i)
    (A.test i).geometry.constant_positive.le hepsNonneg
  have hdiv : 2 * (A.test i).geometry.epsilon j ≤
      (A.test i).path.referenceLog j v / (A.test i).geometry.constant :=
    (le_div_iff₀ (A.test i).geometry.constant_positive).mpr (by nlinarith only [hproduct, href])
  exact hdiv.trans ((A.test i).geometry.real_rate_bounds true j j v hvroom).1

/-- An arbitrary actual retained free-scale proxy differs from the SAME
original free exponential only by its supplied absolute correction error. -/
theorem norm_proxy_free_scale_sub_free_exp (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) {i : ι} (t : Fin k) (hindex : p ≤ F.freeNode t)
    {z : ℂ} (hz : z ∈ B.domain i) :
    ‖B.scale i (F.freeNode t) z - Complex.exp ((A.test i).path.freeLog z t)‖ ≤
      B.error.value z.re := by
  have hraw : B.rawRate i (F.freeNode t) z = Complex.exp ((A.test i).path.freeLog z t) := by
    obtain ⟨sign, hsign⟩ := hz
    have hold := (B.narrowing i).coupled_subset sign hsign
    rw [B.rate_on i sign (F.freeNode t) hindex hsign]
    exact (fullCoupledRate_eqOn Q i sign (F.freeNode t) hindex hold).symm.trans
      (fullCoupledRate_free_eqOn Q i t hindex ⟨sign, hold⟩)
  simpa only [hraw] using B.scale_approximation i (F.freeNode t) z hindex hz

end Hilbert16.Separation

#print axioms Hilbert16.Separation.good_height_ge_quarter_reciprocal_rate
#print axioms Hilbert16.Separation.side_height_gt_quarter_reciprocal_rate
#print axioms Hilbert16.Separation.closedBall_subset_original_coupled_of_local_bounds
#print axioms Hilbert16.Separation.norm_free_exp_le_own_reference
#print axioms Hilbert16.Separation.norm_iteratedDeriv_free_exp_le_of_local_bounds
#print axioms Hilbert16.Separation.exists_free_exp_own_rate_derivative_threshold
#print axioms Hilbert16.Separation.norm_proxy_free_scale_sub_free_exp
