import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.FreeScaleDisks
import Hilbert16.PackageProofs.SourceRatios.FreeTaylor
import Hilbert16.PackageProofs.SourceRatios.ReciprocalVariation
import Hilbert16.PackageProofs.SourceRatios.SideStripCoverage
/-!
# Pointwise quadratic free exponential estimate

Source: 03-separation.tex:640–655,959–1001.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Pointwise quadratic Taylor estimate for an original free exponential at
its own rate. -/
theorem free_exp_quadratic_taylor_point (Q : CoupledQuantitativeControl G) {i : ι} (t : Fin k)
    {z : ℂ} (hstart : (A.test i).geometry.commonStart < z.re)
    (hmargin : (A.test i).geometry.commonStart +
      1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) < z.re)
    (herrorNear : ∀ v ∈ Icc (z.re - 1) (z.re + 1), (A.test i).geometry.commonStart < v →
      (A.test i).geometry.error.value v ≤ 1)
    (hlog : 2 * A.commonBound * (∑ j, Q.epsilon j) + 2 ≤
      (A.test i).path.referenceLog (F.freeNode t) z.re)
    (hrate1 : 1 ≤ (A.test i).path.rate (F.freeNode t) z.re)
    (hheight : |z.im| ≤ 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re)) :
    ‖Complex.exp ((A.test i).path.freeLog z t) - ((A.test i).path.scale (F.freeNode t) z.re : ℂ) -
      Complex.I * (z.im : ℂ) *
        (((A.test i).path.scale (F.freeNode t) z.re *
          (A.test i).path.rate (F.freeNode t) z.re : ℝ) : ℂ)‖ ≤
      (2048 * Real.exp 2) * z.im ^ 2 * (A.test i).path.scale (F.freeNode t) z.re *
        (A.test i).path.rate (F.freeNode t) z.re ^ 2 := by
  let j := F.freeNode t
  let epsBound : ℝ := ∑ j, Q.epsilon j
  have heps (l : Fin m) : Q.epsilon l ≤ epsBound :=
    Finset.single_le_sum (fun l _ => (Q.epsilon_positive l).le) (Finset.mem_univ l)
  have hepsNonneg : 0 ≤ epsBound := Finset.sum_nonneg fun l _ => (Q.epsilon_positive l).le
  let radius := 1 / (32 * (A.test i).path.rate j z.re)
  have hratePos : 0 < (A.test i).path.rate j z.re := zero_lt_one.trans_le hrate1
  have hradius : 0 < radius := by dsimp only [radius]; positivity
  have hradiusSmall : radius ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have herror (v : ℝ) (hv : v ∈ Icc (z.re - radius) (z.re + radius)) :
      (A.test i).geometry.error.value v ≤ 1 :=
    herrorNear v ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by
      have hm : (A.test i).geometry.commonStart + radius < z.re := hmargin
      linarith [hv.1])
  have hleft : (A.test i).geometry.commonStart < z.re - radius := by
    change (A.test i).geometry.commonStart + radius < z.re at hmargin
    linarith
  have hsmall : radius ≤ 1 / (2 * (A.test i).path.rate j z.re) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hvariation := reference_log_and_gaps_local_variation (A.test i).geometry j
    hradius.le hleft herror hsmall
  have hpay : 2 * (A.test i).path.rate j z.re * radius = 1 / 16 := by
    dsimp only [radius]; field_simp; ring
  have hepsilonNear : ∀ v ∈ Icc (z.re - radius) (z.re + radius),
      2 * (A.test i).geometry.epsilon j ≤ (A.test i).path.rate j v := by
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
  have hderiv (s : ℕ) (w : ℂ) (hwre : w.re = z.re) (hwim : |w.im| ≤ radius) :
      ‖iteratedDeriv s (fun w => Complex.exp ((A.test i).path.freeLog w t)) w‖ ≤
        s.factorial * Real.exp ((A.test i).path.referenceLog j z.re + 2) *
          (32 * (A.test i).path.rate j z.re) ^ s := by
    have h := norm_iteratedDeriv_free_exp_le_of_local_bounds (A.test i).geometry t s
      (z := w) (by rwa [hwre]) (by rwa [hwre]) (by rw [hwre]; exact herror)
      (by rw [hwre]; exact hepsilonNear) (by rwa [hwre])
    rwa [hwre] at h
  have herror0 := herror z.re ⟨by linarith, by linarith⟩
  have hepsilon0 := hepsilonNear z.re ⟨by linarith, by linarith⟩
  have hpath := (A.test i).geometry.path_start.trans_lt hstart
  have hsides (sign : Bool) := side_height_gt_quarter_reciprocal_rate
    (A.test i).geometry sign j hstart herror0 hepsilon0
  have hsmall' : 1 / (32 * (A.test i).path.rate j z.re) < 1 / (4 * (A.test i).path.rate j z.re) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  let f : ℂ → ℂ := fun w => Complex.exp ((A.test i).path.freeLog w t)
  have hpoint (w : ℂ) (hw : w ∈ segment ℝ (z.re : ℂ) z) : w.re = z.re ∧
      w ∈ (A.test i).path.domain := by
    obtain ⟨hre, him⟩ := vertical_segment_bounds hw
    have hbound := him.trans_lt (hheight.trans_lt hsmall')
    have hcoupled : w ∈ fullCoupledDomain (A.test i).geometry j := by
      apply outerSideStrip_subset_fullCoupledDomain (A.test i).geometry j
      refine ⟨by rwa [hre], ?_, ?_⟩
      · rw [hre]
        linarith only [(abs_lt.mp hbound).1, hsides false]
      · rw [hre]
        exact (abs_lt.mp hbound).2.trans (hsides true)
    obtain ⟨sign, a, _, hband, _⟩ := hcoupled
    exact ⟨hre, (A.test i).geometry.path_domain sign a hband⟩
  have han (w : ℂ) (hw : w ∈ segment ℝ (z.re : ℂ) z) : AnalyticAt ℂ f w :=
    (analyticAt_pi_iff.mp ((A.test i).path.freeLog_analytic w (hpoint w hw).2) t).cexp
  have hsecond (w : ℂ) (hw : w ∈ segment ℝ (z.re : ℂ) z) :
      ‖iteratedDeriv 2 f w‖ ≤ (2048 * Real.exp 2) *
        (A.test i).path.scale j z.re * (A.test i).path.rate j z.re ^ 2 := by
    have hre := (hpoint w hw).1
    have him := (vertical_segment_bounds hw).2.trans hheight
    have h := hderiv 2 w hre him
    have heq : (2 : ℕ).factorial * Real.exp ((A.test i).path.referenceLog j z.re + 2) *
        (32 * (A.test i).path.rate j z.re) ^ 2 =
        (2048 * Real.exp 2) * (A.test i).path.scale j z.re * (A.test i).path.rate j z.re ^ 2 := by
      rw [Real.exp_add]
      norm_num [FreePath.scale]
      ring
    exact h.trans_eq heq
  have hM : 0 ≤ (2048 * Real.exp 2) *
      (A.test i).path.scale j z.re * (A.test i).path.rate j z.re ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (sq_nonneg _)
  have h := norm_complex_linear_remainder_le hM han hsecond
  dsimp only [f] at h
  rw [free_exp_eq_reference_on_real (A.test i).path t hpath,
    (hasDerivAt_free_exp_on_real (A.test i).path t hpath).deriv] at h
  have hdiff : z - (z.re : ℂ) = Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp
  rw [hdiff, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, sq_abs] at h
  exact h.trans_eq (by ring)

end Hilbert16.PackageProofs.SourceRatios
