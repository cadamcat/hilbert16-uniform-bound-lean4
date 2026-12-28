import Mathlib.Analysis.Complex.RealDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CoupledSlices
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.FreeScaleDisks
import Hilbert16.Separation.JoinEnvelope
/-!
Quadratic Taylor estimates for the original free exponentials retain each
free child's own rate. Exact real reference values identify the linear
term, and the actual retained proxy adds only its absolute correction.
Source: §3, lines 959–1001.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- Two mean-value estimates give a quadratic complex remainder on a
segment, without an integral formula or coordinate injectivity. -/
theorem norm_complex_linear_remainder_le {f : ℂ → ℂ} {a z : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ w ∈ segment ℝ a z, AnalyticAt ℂ f w)
    (hsecond : ∀ w ∈ segment ℝ a z, ‖iteratedDeriv 2 f w‖ ≤ M) :
    ‖f z - f a - (z - a) * deriv f a‖ ≤ M * ‖z - a‖ ^ 2 := by
  have hs : Convex ℝ (segment ℝ a z) := convex_segment a z
  have ha := left_mem_segment ℝ a z
  have hz := right_mem_segment ℝ a z
  have hball : segment ℝ a z ⊆ Metric.closedBall a ‖z - a‖ :=
    (convex_closedBall a ‖z - a‖).segment_subset
      (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall, dist_eq_norm])
  have hnear (w : ℂ) (hw : w ∈ segment ℝ a z) : ‖w - a‖ ≤ ‖z - a‖ :=
    mem_closedBall_iff_norm.mp (hball hw)
  have hdiff (w : ℂ) (hw : w ∈ segment ℝ a z) :
      ‖deriv f w - deriv f a‖ ≤ M * ‖z - a‖ := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun v hv => (hf v hv).deriv.differentiableAt)
      (fun v hv => by simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hsecond v hv)
      hs ha hw
    exact h.trans (mul_le_mul_of_nonneg_left (hnear w hw) hM)
  have hg (w : ℂ) (hw : w ∈ segment ℝ a z) :
      HasDerivAt (fun v => f v - (v - a) * deriv f a) (deriv f w - deriv f a) w := by
    simpa only [one_mul, Pi.sub_apply, id_eq] using! (hf w hw).differentiableAt.hasDerivAt.sub
      (((hasDerivAt_id w).sub_const a).mul_const (deriv f a))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hg w hw).hasDerivWithinAt) hdiff hs ha hz
  convert h using 1
  · congr 1
    ring
  · ring

/-- A point on a vertical segment has the same real coordinate and no
larger absolute imaginary coordinate than its outer endpoint. -/
theorem vertical_segment_bounds {z w : ℂ} (hw : w ∈ segment ℝ (z.re : ℂ) z) :
    w.re = z.re ∧ |w.im| ≤ |z.im| := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  have hre (q : ℝ) (w : ℂ) : (q • w).re = q * w.re := Complex.reCLM.map_smul q w
  have him (q : ℝ) (w : ℂ) : (q • w).im = q * w.im := Complex.imCLM.map_smul q w
  constructor
  · simp only [Complex.add_re, hre, Complex.ofReal_re]
    rw [← add_mul, hab, one_mul]
  · simp only [Complex.add_im, him, Complex.ofReal_im, mul_zero,
      zero_add, abs_mul, abs_of_nonneg hb]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [ha, hab])

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The original free exponential has exactly its specified real scale. -/
theorem free_exp_eq_reference_on_real (P : FreePath F) (t : Fin k) {u : ℝ}
    (hu : P.start < u) : Complex.exp (P.freeLog u t) = (P.scale (F.freeNode t) u : ℂ) := by
  have hlog : P.freeLog u t = (P.referenceLog (F.freeNode t) u : ℂ) := by
    apply Complex.ext
    · exact (P.free_agreement t u hu).symm
    · simpa only [Complex.ofReal_im] using P.freeLog_real u hu t
  rw [hlog, ← Complex.ofReal_exp]
  rfl

/-- Restriction to the real ray identifies the FULL complex derivative,
including its imaginary part, with the actual reference scale-rate term. -/
theorem hasDerivAt_free_exp_on_real (P : FreePath F) (t : Fin k) {u : ℝ}
    (hu : P.start < u) :
    HasDerivAt (fun z => Complex.exp (P.freeLog z t))
      ((P.scale (F.freeNode t) u * P.rate (F.freeNode t) u : ℝ) : ℂ) (u : ℂ) := by
  have han := (analyticAt_pi_iff.mp (P.freeLog_analytic u (P.ray u hu)) t).cexp
  have hc := han.differentiableAt.hasDerivAt
  have hs : HasDerivAt (fun v : ℝ => (P.scale (F.freeNode t) v : ℂ))
      ((P.scale (F.freeNode t) u * P.rate (F.freeNode t) u : ℝ) : ℂ) u :=
    (((P.referenceLog_smooth (F.freeNode t)).differentiable (by simp) u).hasDerivAt.exp).ofReal_comp
  have heq : (fun v : ℝ => Complex.exp (P.freeLog v t)) =ᶠ[𝓝 u]
      (fun v => (P.scale (F.freeNode t) v : ℂ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact free_exp_eq_reference_on_real P t hv
  have hd := hc.comp_ofReal.unique (hs.congr_of_eventuallyEq heq)
  rwa [hd] at hc

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- One common threshold gives the actual original free exponential's
quadratic Taylor bound with its OWN squared rate and one fixed constant. -/
theorem exists_free_exp_quadratic_taylor_threshold (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (t : Fin k) (z : ℂ), (A.test i).geometry.commonStart < z.re →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) →
        ‖Complex.exp ((A.test i).path.freeLog z t) - ((A.test i).path.scale (F.freeNode t) z.re : ℂ) -
          Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale (F.freeNode t) z.re * (A.test i).path.rate (F.freeNode t) z.re : ℝ) : ℂ)‖ ≤
          (2048 * Real.exp 2) * z.im ^ 2 * (A.test i).path.scale (F.freeNode t) z.re *
            (A.test i).path.rate (F.freeNode t) z.re ^ 2 := by
  obtain ⟨derivative, hbase, hderivative⟩ := exists_free_exp_own_rate_derivative_threshold Q base
  obtain ⟨geometry, hgeometryBase, hgeometry⟩ :=
    exists_coupled_threshold_error_and_height derivative zero_lt_one
  let epsBound : ℝ := ∑ j, Q.epsilon j
  let far := enlargeCoupledFarThreshold geometry (2 * epsBound)
  refine ⟨far, fun i u h => hbase i u (hgeometryBase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i t z hstart hready hmargin hheight
  let j := F.freeNode t
  let f : ℂ → ℂ := fun w => Complex.exp ((A.test i).path.freeLog w t)
  have hpath := (A.test i).geometry.path_start.trans_lt hstart
  have hreadyGeometry := raiseComparisonThreshold_ready_base hready
  have hreadyDerivative := hgeometryBase i z.re hreadyGeometry
  have herror := (hgeometry i z.re hreadyGeometry hstart).1
  have hrate := (A.test i).geometry.rates_positive true j z.re (by
    rwa [(A.test i).geometry.common_start])
  have hepsilon : 2 * (A.test i).geometry.epsilon j ≤ (A.test i).path.rate j z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons j
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    have heps : Q.epsilon j ≤ epsBound :=
      Finset.single_le_sum (fun l _ => (Q.epsilon_positive l).le) (Finset.mem_univ j)
    rw [Q.epsilon_fixed i j]
    linarith only [h, heps]
  have hsides (sign : Bool) := side_height_gt_quarter_reciprocal_rate
    (A.test i).geometry sign j hstart herror hepsilon
  have hsmall : 1 / (32 * (A.test i).path.rate j z.re) < 1 / (4 * (A.test i).path.rate j z.re) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hpoint (w : ℂ) (hw : w ∈ segment ℝ (z.re : ℂ) z) : w.re = z.re ∧
      w ∈ (A.test i).path.domain := by
    obtain ⟨hre, him⟩ := vertical_segment_bounds hw
    have hbound := him.trans_lt (hheight.trans_lt hsmall)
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
    have h := hderivative i t 2 w (by rwa [hre]) (by rwa [hre]) (by rwa [hre]) (by rwa [hre])
    rw [hre] at h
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

/-- The arbitrary actual retained free proxy has the same quadratic
Taylor bound, with only its absolute correction added at the endpoint. -/
theorem exists_proxy_free_scale_quadratic_taylor_threshold (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (t : Fin k) (z : ℂ), p ≤ F.freeNode t → z ∈ B.domain i →
        (A.test i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) →
        ‖B.scale i (F.freeNode t) z - ((A.test i).path.scale (F.freeNode t) z.re : ℂ) -
          Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale (F.freeNode t) z.re * (A.test i).path.rate (F.freeNode t) z.re : ℝ) : ℂ)‖ ≤
          (2048 * Real.exp 2) * z.im ^ 2 * (A.test i).path.scale (F.freeNode t) z.re *
            (A.test i).path.rate (F.freeNode t) z.re ^ 2 + B.error.value z.re := by
  obtain ⟨far, hbase, htaylor⟩ := exists_free_exp_quadratic_taylor_threshold Q base
  refine ⟨far, hbase, ?_⟩
  intro i t z hindex hz hstart hready hmargin hheight
  have hfree := htaylor i t z hstart hready hmargin hheight
  have hproxy := norm_proxy_free_scale_sub_free_exp B Q t hindex hz
  have heq : B.scale i (F.freeNode t) z - ((A.test i).path.scale (F.freeNode t) z.re : ℂ) -
      Complex.I * (z.im : ℂ) *
        (((A.test i).path.scale (F.freeNode t) z.re * (A.test i).path.rate (F.freeNode t) z.re : ℝ) : ℂ) =
      (B.scale i (F.freeNode t) z - Complex.exp ((A.test i).path.freeLog z t)) +
        (Complex.exp ((A.test i).path.freeLog z t) - ((A.test i).path.scale (F.freeNode t) z.re : ℂ) -
          Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale (F.freeNode t) z.re * (A.test i).path.rate (F.freeNode t) z.re : ℝ) : ℂ)) := by ring
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add hproxy hfree).trans_eq (add_comm _ _))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_complex_linear_remainder_le
#print axioms Hilbert16.Separation.vertical_segment_bounds
#print axioms Hilbert16.Separation.free_exp_eq_reference_on_real
#print axioms Hilbert16.Separation.hasDerivAt_free_exp_on_real
#print axioms Hilbert16.Separation.exists_free_exp_quadratic_taylor_threshold
#print axioms Hilbert16.Separation.exists_proxy_free_scale_quadratic_taylor_threshold
