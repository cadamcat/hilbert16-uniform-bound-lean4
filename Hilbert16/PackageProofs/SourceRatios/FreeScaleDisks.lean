import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.SourceRatios.ReciprocalVariation
import Hilbert16.PackageProofs.SourceRatios.SideStripCoverage
/-!
# Free exponential disks at their own rates

Source: 03-separation.tex:321–433,959–981.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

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
  have hz : z ∈ (geometry.room sign j).domain := Hilbert16.PackageProofs.HolomorphicProxies.good_height_mem_band _ hroom
  have habs : |z.im| = (geometry.room sign j).good u := by
    dsimp only [z]
    cases sign <;> simp [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_im, lateralSign, abs_of_pos hgood]
  have hangle := geometry.angular_imaginary sign j j z le_rfl hz
  rw [show z.re = u from Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re _ _ _, habs] at hangle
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

end Hilbert16.PackageProofs.SourceRatios
