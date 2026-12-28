import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.BarrierDerivative
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.FreeBias
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.OuterPhase
import Hilbert16.Separation.Pending.FirstBandDerivativeAlgebra
import Hilbert16.Separation.Pending.LaterScaleSpeeds
import Hilbert16.Separation.Pending.NonfinalProxyAssembly
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RootNarrowing
/-!
Signed vertical derivative of the biased barrier at a nonfinal retained index,
on a vertical slice at or above the good contour and below the side, given a
small disk around the slice point inside the pure outer piece of the clipped
domain on whose boundary the corrected scales are close to the actual rates.
Source: 03-separation.tex:321–433; 02-flags.tex:355–360, 389–406, 510–553.
-/

open Set Filter Metric Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

private theorem norm_deriv_bias_le_two_half {bias : ℂ → ℂ} {cutFloor : ℝ}
    (hfloor : 0 ≤ cutFloor) (hbias : AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re})
    (hbounded : ∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1)
    {z : ℂ} (hz : cutFloor + 1 / 2 ≤ z.re) : ‖deriv bias z‖ ≤ 2 := by
  have hdisc : closedBall z (1 / 2 : ℝ) ⊆ {w : ℂ | -1 < w.re} := by
    intro w hw
    have hd : ‖w - z‖ ≤ (1 / 2 : ℝ) := mem_closedBall_iff_norm.mp hw
    have hreal := (abs_le.mp ((Complex.abs_re_le_norm (w - z)).trans hd)).1
    simp only [Complex.sub_re] at hreal
    change -1 < w.re
    linarith
  have hcircle (w : ℂ) (hw : w ∈ sphere z (1 / 2 : ℝ)) : ‖bias w‖ ≤ 1 := by
    apply hbounded
    have hd : ‖w - z‖ = (1 / 2 : ℝ) := mem_sphere_iff_norm.mp hw
    have hreal := (abs_le.mp (by simpa only [hd] using Complex.abs_re_le_norm (w - z))).1
    simp only [Complex.sub_re] at hreal
    linarith
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 2)
    (hbias.differentiableOn.diffContOnCl_ball hdisc) hcircle
  norm_num at hd ⊢
  exact hd

private theorem norm_deriv_sub_wirtinger_le_aux {f g : ℂ → ℂ} {Dg : ℂ → ℂ →L[ℝ] ℂ}
    {z : ℂ} {ρ ε η : ℝ} (hρ : 0 < ρ) (hf : DiffContOnCl ℂ f (ball z ρ))
    (hg : ∀ w ∈ closedBall z ρ, HasFDerivWithinAt g (Dg w) (closedBall z ρ) w)
    (hosc : ∀ w ∈ closedBall z ρ, ‖Dg w - Dg z‖ ≤ η)
    (hclose : ∀ w ∈ sphere z ρ, ‖f w - g w‖ ≤ ε) :
    ‖deriv f z - (Dg z 1 - Complex.I * Dg z Complex.I) / 2‖ ≤
      ε / ρ + η + ‖(Dg z 1 + Complex.I * Dg z Complex.I) / 2‖ := by
  let H : ℂ := (Dg z 1 - Complex.I * Dg z Complex.I) / 2
  let A : ℂ := (Dg z 1 + Complex.I * Dg z Complex.I) / 2
  have hdecomp (v : ℂ) : Dg z v = H * v + A * starRingEnd ℂ v := by
    have hv : v = (v.re : ℂ) + Complex.I * (v.im : ℂ) := by
      apply Complex.ext <;> simp
    have hconj : starRingEnd ℂ v = (v.re : ℂ) - Complex.I * (v.im : ℂ) := by
      rw [starRingEnd_apply, RCLike.star_def]
      apply Complex.ext
      · rw [Complex.conj_re]
        simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
      · rw [Complex.conj_im]
        simp [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
    have hDg : Dg z v = (v.re : ℂ) * Dg z 1 + (v.im : ℂ) * Dg z Complex.I := by
      conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by apply Complex.ext <;> simp]
      rw [map_add, map_smul, map_smul]
      rfl
    calc Dg z v = (v.re : ℂ) * Dg z 1 + (v.im : ℂ) * Dg z Complex.I := hDg
      _ = H * ((v.re : ℂ) + Complex.I * (v.im : ℂ)) +
            A * ((v.re : ℂ) - Complex.I * (v.im : ℂ)) := by
          simp only [H, A]
          ring_nf
          simp only [Complex.I_sq]
          ring
      _ = H * v + A * starRingEnd ℂ v := by rw [← hv, ← hconj]
  let affine : ℂ → ℂ := fun w => g z + H * (w - z)
  have haffine : Differentiable ℂ affine := by
    intro w
    exact (((differentiableAt_id.sub_const z).const_mul H).const_add (g z))
  let φ : ℂ → ℂ := f - affine
  have hφ : DiffContOnCl ℂ φ (ball z ρ) :=
    hf.sub haffine.diffContOnCl
  have hsphere : ∀ w ∈ sphere z ρ, ‖φ w‖ ≤ ε + (η + ‖A‖) * ρ := by
    intro w hw
    have hwball : w ∈ closedBall z ρ := sphere_subset_closedBall hw
    have hdist : ‖w - z‖ = ρ := mem_sphere_iff_norm.mp hw
    have hmean := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' hg hosc
      (convex_closedBall z ρ) (mem_closedBall_self hρ.le) hwball
    have hanti : Dg z (w - z) - H * (w - z) = A * starRingEnd ℂ (w - z) := by
      have := hdecomp (w - z)
      linear_combination this
    have hsplit : φ w = (f w - g w) + (g w - g z - Dg z (w - z)) +
        (Dg z (w - z) - H * (w - z)) := by
      simp only [φ, Pi.sub_apply, affine]
      ring
    have hstar : ‖starRingEnd ℂ (w - z)‖ = ‖w - z‖ := by
      rw [starRingEnd_apply, RCLike.star_def, Complex.norm_conj]
    calc
      ‖φ w‖ = ‖(f w - g w) + (g w - g z - Dg z (w - z)) +
          (Dg z (w - z) - H * (w - z))‖ := by rw [hsplit]
      _ ≤ ‖f w - g w‖ + ‖g w - g z - Dg z (w - z)‖ +
          ‖Dg z (w - z) - H * (w - z)‖ := by
        refine (norm_add_le _ _).trans ?_
        exact add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ε + η * ‖w - z‖ + ‖A‖ * ‖w - z‖ := by
        refine add_le_add (add_le_add (hclose w hw) hmean) ?_
        rw [hanti, norm_mul, hstar]
      _ = ε + (η + ‖A‖) * ρ := by rw [hdist]; ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hφ hsphere
  have hderiv : deriv φ z = deriv f z - H := by
    have hf' := (hf.differentiableAt isOpen_ball (mem_ball_self hρ)).hasDerivAt
    have ha' : HasDerivAt affine H z := by
      have h1 : HasDerivAt (fun w => w - z) (1 : ℂ) z := (hasDerivAt_id z).sub_const z
      have h2 : HasDerivAt (fun w => H * (w - z)) H z := by simpa using h1.const_mul H
      simpa [affine] using h2.const_add (g z)
    exact (hf'.sub ha').deriv
  have hdiv : (ε + (η + ‖A‖) * ρ) / ρ = ε / ρ + η + ‖A‖ := by
    field_simp [hρ.ne']
    ring
  calc
    ‖deriv f z - H‖ = ‖deriv φ z‖ := by rw [hderiv]
    _ ≤ (ε + (η + ‖A‖) * ρ) / ρ := hcauchy
    _ = ε / ρ + η + ‖A‖ := hdiv

private theorem disk_rate_close {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {p r : Fin m} {z : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hball : closedBall z ρ ⊆ (geometry.room sign p).domain)
    (herror : ∀ w ∈ closedBall z ρ, geometry.error.value w.re ≤ 1 / 1024)
    (hradius : 1024 * ρ * P.rate r z.re ≤ 1) {s : ℝ} (hs : |s - z.re| ≤ ρ) :
    |P.rate r s - P.rate r z.re| ≤ P.rate r z.re / 1024 ∧
      P.rate r s ≤ P.rate r z.re * (1025 / 1024) := by
  have hpt (t : ℝ) (ht : |t - z.re| ≤ ρ) :
      (t : ℂ) + Complex.I * (z.im : ℂ) ∈ closedBall z ρ := by
    rw [mem_closedBall_iff_norm]
    have hsub : (t : ℂ) + Complex.I * (z.im : ℂ) - z = ((t - z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    exact ht
  have hstart (t : ℝ) (ht : |t - z.re| ≤ ρ) : (geometry.room sign p).start < t := by
    have hmem := (hball (hpt t ht)).1
    have hre : ((t : ℂ) + Complex.I * (z.im : ℂ)).re = t := by
      simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
    simpa [hre] using hmem
  have hratePos (t : ℝ) (ht : |t - z.re| ≤ ρ) : 0 < P.rate r t := by
    have hlog := geometry.reference_positive sign p r t (hstart t ht)
    have hlow := (geometry.real_rate_bounds sign p r t (hstart t ht)).1
    exact lt_of_lt_of_le (div_pos (by linarith) geometry.constant_positive) hlow
  have hΛ0 : 0 < P.rate r z.re := hratePos z.re (by simpa [sub_self, abs_zero] using hρ.le)
  have hC2 : ContDiff ℝ 2 (P.referenceLog r) := (P.referenceLog_smooth r).of_le (by simp)
  have hrateEq : deriv (P.referenceLog r) = P.rate r := by
    unfold FreePath.rate
    rfl
  have hrateDiff : Differentiable ℝ (deriv (P.referenceLog r)) := hC2.differentiable_deriv_two
  let ι : ℝ → ℝ := (deriv (P.referenceLog r))⁻¹
  have hιAt (t : ℝ) (ht : |t - z.re| ≤ ρ) :
      HasDerivAt ι (-deriv (deriv (P.referenceLog r)) t / (deriv (P.referenceLog r) t) ^ 2) t :=
    (hrateDiff t).hasDerivAt.inv (by
      have hne := (hratePos t ht).ne'
      rw [← hrateEq] at hne
      exact hne)
  have hιAbs (t : ℝ) (ht : |t - z.re| ≤ ρ) :
      |deriv (P.rate r) t| / (P.rate r t) ^ 2 ≤ 1 / 1024 := by
    have hsq : 0 < (P.rate r t) ^ 2 := sq_pos_of_pos (hratePos t ht)
    rw [div_le_iff₀ hsq]
    have herr : geometry.error.value t ≤ 1 / 1024 := by
      have h := herror _ (hpt t ht)
      simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] using h
    exact (geometry.second_rate_small sign p r t (hstart t ht)).trans
      (mul_le_mul_of_nonneg_right herr (sq_nonneg _))
  have hspan (t : ℝ) (ht : |t - z.re| ≤ ρ) : |ι t - ι z.re| ≤ (1 / 1024) * |t - z.re| := by
    let a := min z.re t
    let b := max z.re t
    have hbetween (x : ℝ) (hx : x ∈ Icc a b) : |x - z.re| ≤ |t - z.re| := by
      rcases le_total z.re t with hle | hle
      · have hx1 : z.re ≤ x := by simpa [a, b, min_eq_left hle, max_eq_right hle] using hx.1
        have hx2 : x ≤ t := by simpa [a, b, min_eq_left hle, max_eq_right hle] using hx.2
        rw [abs_of_nonneg (sub_nonneg.mpr hx1), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
      · have hx1 : t ≤ x := by simpa [a, b, min_eq_right hle, max_eq_left hle] using hx.1
        have hx2 : x ≤ z.re := by simpa [a, b, min_eq_right hle, max_eq_left hle] using hx.2
        rw [abs_of_nonpos (sub_nonpos.mpr hx2), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith
    have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ι)
      (f' := fun x => -deriv (deriv (P.referenceLog r)) x / (deriv (P.referenceLog r) x) ^ 2)
      (fun x hx => (hιAt x ((hbetween x hx).trans ht)).hasDerivWithinAt)
      (fun x hx => by
        have hxs : |x - z.re| ≤ ρ := (hbetween x hx).trans ht
        have hpos : 0 < deriv (P.referenceLog r) x := by
          rw [hrateEq]; exact hratePos x hxs
        have hsq : 0 < (deriv (P.referenceLog r) x) ^ 2 := sq_pos_of_pos hpos
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hsq]
        have hnum : deriv (deriv (P.referenceLog r)) x = deriv (P.rate r) x := by
          rw [← hrateEq]
        have hden : (deriv (P.referenceLog r) x) ^ 2 = (P.rate r x) ^ 2 := by
          rw [hrateEq]
        rw [hnum, hden]
        exact hιAbs x hxs)
      (convex_Icc a b) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    simpa [Real.norm_eq_abs, a, b] using hmean
  have hρΛ : ρ ≤ 1 / (1024 * P.rate r z.re) := by
    have hpos : 0 < 1024 * P.rate r z.re := by positivity
    rw [le_div_iff₀ hpos]
    linarith [hradius]
  have hΔι : |ι s - ι z.re| ≤ 1 / (P.rate r z.re * 1024 ^ 2) := by
    calc |ι s - ι z.re| ≤ (1 / 1024) * |s - z.re| := hspan s hs
      _ ≤ (1 / 1024) * ρ := by gcongr
      _ ≤ (1 / 1024) * (1 / (1024 * P.rate r z.re)) := by gcongr
      _ = 1 / (P.rate r z.re * 1024 ^ 2) := by ring
  have hι0 : ι z.re = (P.rate r z.re)⁻¹ := by simp [ι, hrateEq]
  have hιLow : (P.rate r z.re)⁻¹ * (1 - 1 / 1024 ^ 2) ≤ ι s := by
    have hsub := (abs_le.mp hΔι).1
    rw [hι0] at hsub
    have hfactor : (P.rate r z.re)⁻¹ * (1 / 1024 ^ 2) = 1 / (P.rate r z.re * 1024 ^ 2) := by
      field_simp [hΛ0.ne']
    linarith
  have hιPos : 0 < ι s := by
    have hone : 0 < (1 : ℝ) - 1 / 1024 ^ 2 := by norm_num
    exact lt_of_lt_of_le (mul_pos (inv_pos.mpr hΛ0) hone) hιLow
  have hΛUpper : P.rate r s ≤ P.rate r z.re * (1024 ^ 2 / (1024 ^ 2 - 1)) := by
    have hbase : 0 < (P.rate r z.re)⁻¹ * (1 - 1 / 1024 ^ 2) :=
      mul_pos (inv_pos.mpr hΛ0) (by norm_num)
    have hrec : (ι s)⁻¹ ≤ ((P.rate r z.re)⁻¹ * (1 - 1 / 1024 ^ 2))⁻¹ :=
      inv_anti₀ hbase hιLow
    rw [show (ι s)⁻¹ = P.rate r s by simp [ι, hrateEq, inv_inv]] at hrec
    have hrewrite : ((P.rate r z.re)⁻¹ * (1 - 1 / 1024 ^ 2))⁻¹ =
        P.rate r z.re * (1024 ^ 2 / (1024 ^ 2 - 1)) := by
      field_simp [hΛ0.ne']
    rwa [hrewrite] at hrec
  have hratio : (1024 : ℝ) ^ 2 / (1024 ^ 2 - 1) ≤ 1025 / 1024 := by norm_num
  refine ⟨?_, hΛUpper.trans (mul_le_mul_of_nonneg_left hratio hΛ0.le)⟩
  have hposS : 0 < P.rate r s := hratePos s hs
  have hΔ : |P.rate r s - P.rate r z.re| =
      P.rate r s * P.rate r z.re * |ι s - ι z.re| := by
    have hsub : (P.rate r s)⁻¹ - (P.rate r z.re)⁻¹ =
        (P.rate r z.re - P.rate r s) / (P.rate r s * P.rate r z.re) := by
      field_simp [hposS.ne', hΛ0.ne']
    have habs : |ι s - ι z.re| =
        |P.rate r s - P.rate r z.re| / (P.rate r s * P.rate r z.re) := by
      rw [show ι s = (P.rate r s)⁻¹ by rfl, hι0, hsub, abs_div,
        abs_of_pos (mul_pos hposS hΛ0), abs_sub_comm]
    rw [habs]
    field_simp [hposS.ne', hΛ0.ne']
  rw [hΔ]
  have hprod : P.rate r s * P.rate r z.re * |ι s - ι z.re| ≤
      P.rate r z.re / (1024 ^ 2 - 1) := by
    calc P.rate r s * P.rate r z.re * |ι s - ι z.re|
        ≤ (P.rate r z.re * (1024 ^ 2 / (1024 ^ 2 - 1))) * P.rate r z.re *
            (1 / (P.rate r z.re * 1024 ^ 2)) := by
          gcongr
        _ = P.rate r z.re / (1024 ^ 2 - 1) := by field_simp [hΛ0.ne']
  have hquot : P.rate r z.re / (1024 ^ 2 - 1) ≤ P.rate r z.re / 1024 :=
    div_le_div_of_nonneg_left hΛ0.le (by norm_num : (0 : ℝ) < 1024)
      (by norm_num : (1024 : ℝ) ≤ 1024 ^ 2 - 1)
  exact hprod.trans hquot

set_option maxHeartbeats 4000000 in
private theorem norm_deriv_sub_scale_mul_rate_le_aux {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) {sign : Bool} {p r : Fin m}
    (hpr : p ≤ r) {f : ℂ → ℂ} {z : ℂ} {ρ ε δ : ℝ} (hρ : 0 < ρ)
    (hball : closedBall z ρ ⊆ (geometry.room sign p).domain)
    (hf : DiffContOnCl ℂ f (ball z ρ))
    (hclose : ∀ w ∈ sphere z ρ, ‖f w - (geometry.determination sign p).scale r w‖ ≤ ε)
    (hdefect : ∀ w ∈ closedBall z ρ,
      ‖pathDefect ((geometry.determination sign p).scale r) w‖ ≤ δ)
    (herror : ∀ w ∈ closedBall z ρ, geometry.error.value w.re ≤ 1 / 1024)
    (hradius : 1024 * ρ * P.rate r z.re ≤ 1)
    (hdefectSmall : 1024 * δ ≤
      ‖(geometry.determination sign p).scale r z‖ * P.rate r z.re) :
    ‖deriv f z - (geometry.determination sign p).scale r z * (P.rate r z.re : ℂ)‖ ≤
      ε / ρ + 4 * δ + ‖(geometry.determination sign p).scale r z‖ * P.rate r z.re / 16 := by
  let L : ℂ → ℂ := (geometry.determination sign p).logarithm r
  let Z : ℂ → ℂ := (geometry.determination sign p).scale r
  let Λ0 : ℝ := P.rate r z.re
  have hzball : z ∈ closedBall z ρ := mem_closedBall_self hρ.le
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hdefect z hzball)
  have hΛ0 : 0 < Λ0 := by
    have hlog := geometry.reference_positive sign p r z.re (hball hzball).1
    have hlow := (geometry.real_rate_bounds sign p r z.re (hball hzball).1).1
    exact lt_of_lt_of_le (div_pos (by linarith) geometry.constant_positive) hlow
  have hZz_ne : Z z ≠ 0 := by
    simp [Z, L, BandDetermination.scale, Complex.exp_ne_zero]
  have hZz_pos : 0 < ‖Z z‖ := norm_pos_iff.mpr hZz_ne
  have hreAbs (w : ℂ) (hw : w ∈ closedBall z ρ) : |w.re - z.re| ≤ ρ := by
    have hd : ‖w - z‖ ≤ ρ := mem_closedBall_iff_norm.mp hw
    simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w - z)).trans hd
  have hrate (w : ℂ) (hw : w ∈ closedBall z ρ) :
      |P.rate r w.re - Λ0| ≤ Λ0 / 1024 ∧ P.rate r w.re ≤ Λ0 * (1025 / 1024) := by
    simpa [Λ0] using disk_rate_close geometry hρ hball herror hradius (hreAbs w hw)
  have hdiffL (w : ℂ) (hw : w ∈ closedBall z ρ) : DifferentiableAt ℝ L w := by
    simpa [L] using band_logarithm_differentiableAt geometry (hball hw) r
  have hZeq : Z = fun x => Complex.exp (L x) := by
    ext x
    simp [Z, L, BandDetermination.scale]
  have hdiffZ (w : ℂ) (hw : w ∈ closedBall z ρ) : DifferentiableAt ℝ Z w := by
    rw [hZeq]
    exact (hdiffL w hw).cexp
  have hmul (w : ℂ) (hw : w ∈ closedBall z ρ) (v : ℂ) :
      fderiv ℝ Z w v = Z w * fderiv ℝ L w v := by
    rw [hZeq]
    rw [(hdiffL w hw).hasFDerivAt.cexp.fderiv, smul_apply, smul_eq_mul]
  have hlin (w : ℂ) (hw : w ∈ closedBall z ρ) (v : ℂ) :
      fderiv ℝ L w v =
        (v.re : ℂ) * fderiv ℝ L w 1 + (v.im : ℂ) * fderiv ℝ L w Complex.I := by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
    rfl
  have hvertical (w : ℂ) (hw : w ∈ closedBall z ρ) :
      |(fderiv ℝ L w Complex.I).re| ≤ (1 / 1024) * P.rate r w.re ∧
        |(fderiv ℝ L w Complex.I).im - P.rate r w.re| ≤ (1 / 1024) * P.rate r w.re := by
    have hImFun : (fun x => (L x).im) = Complex.imCLM ∘ L := by
      funext x; exact (Complex.imCLM_apply (L x)).symm
    have hReFun : (fun x => (L x).re) = Complex.reCLM ∘ L := by
      funext x; exact (Complex.reCLM_apply (L x)).symm
    have hspeed := geometry.angular_speed sign p r w hpr (hball hw)
    have hvert := geometry.vertical_real_speed sign p r w hpr (hball hw)
    rw [hImFun, fderiv_comp (𝕜 := ℝ) w Complex.imCLM.differentiableAt (hdiffL w hw),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Complex.imCLM_apply] at hspeed
    rw [hReFun, fderiv_comp (𝕜 := ℝ) w Complex.reCLM.differentiableAt (hdiffL w hw),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply] at hvert
    have herr := herror w hw
    have hrateNN : 0 ≤ P.rate r w.re := by
      have hlog := geometry.reference_positive sign p r w.re (hball hw).1
      have hlow := (geometry.real_rate_bounds sign p r w.re (hball hw).1).1
      exact (lt_of_lt_of_le (div_pos (by linarith) geometry.constant_positive) hlow).le
    constructor
    · exact hvert.trans (mul_le_mul_of_nonneg_right herr hrateNN)
    · exact hspeed.trans (mul_le_mul_of_nonneg_right herr hrateNN)
  have hEnorm (w : ℂ) (hw : w ∈ closedBall z ρ) :
      ‖fderiv ℝ L w Complex.I - Complex.I * (P.rate r w.re : ℂ)‖ ≤ P.rate r w.re / 512 := by
    have hre := (hvertical w hw).1
    have him := (hvertical w hw).2
    have hsubRe : (fderiv ℝ L w Complex.I - Complex.I * (P.rate r w.re : ℂ)).re =
        (fderiv ℝ L w Complex.I).re := by
      simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
    have hsubIm : (fderiv ℝ L w Complex.I - Complex.I * (P.rate r w.re : ℂ)).im =
        (fderiv ℝ L w Complex.I).im - P.rate r w.re := by
      simp [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
    calc ‖fderiv ℝ L w Complex.I - Complex.I * (P.rate r w.re : ℂ)‖
        ≤ |(fderiv ℝ L w Complex.I - Complex.I * (P.rate r w.re : ℂ)).re| +
            |(fderiv ℝ L w Complex.I - Complex.I * (P.rate r w.re : ℂ)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |(fderiv ℝ L w Complex.I).re| + |(fderiv ℝ L w Complex.I).im - P.rate r w.re| := by
          rw [hsubRe, hsubIm]
      _ ≤ (1 / 1024) * P.rate r w.re + (1 / 1024) * P.rate r w.re := add_le_add hre him
      _ = P.rate r w.re / 512 := by ring
  have hpdMul (w : ℂ) (hw : w ∈ closedBall z ρ) :
      pathDefect Z w = Z w * pathDefect L w := by
    simpa [Z, L] using band_scale_defect geometry (hball hw) r
  have hpdNorm (w : ℂ) (hw : w ∈ closedBall z ρ) :
      ‖pathDefect L w‖ ≤ δ / ‖Z w‖ := by
    have hZne : Z w ≠ 0 := by simp [Z, L, BandDetermination.scale, Complex.exp_ne_zero]
    have hmulN : ‖Z w‖ * ‖pathDefect L w‖ ≤ δ := by
      rw [← norm_mul, ← hpdMul w hw]
      exact hdefect w hw
    rw [le_div_iff₀ (norm_pos_iff.mpr hZne), mul_comm]
    exact hmulN
  have hdev (w : ℂ) (hw : w ∈ closedBall z ρ) (v : ℂ) :
      ‖fderiv ℝ Z w v - Z w * (P.rate r w.re : ℂ) * v‖ ≤
        (δ + ‖Z w‖ * P.rate r w.re / 256) * ‖v‖ := by
    let Λw : ℝ := P.rate r w.re
    have hE : ‖fderiv ℝ L w Complex.I - Complex.I * (Λw : ℂ)‖ ≤ Λw / 512 := hEnorm w hw
    have hpd : ‖pathDefect L w‖ ≤ δ / ‖Z w‖ := hpdNorm w hw
    have hDL1 : fderiv ℝ L w 1 - (Λw : ℂ) =
        Complex.I * pathDefect L w -
          Complex.I * (fderiv ℝ L w Complex.I - Complex.I * (Λw : ℂ)) := by
      have hrewrite : fderiv ℝ L w 1 =
          Complex.I * pathDefect L w - Complex.I * fderiv ℝ L w Complex.I := by
        rw [show pathDefect L w = fderiv ℝ L w Complex.I - Complex.I * fderiv ℝ L w 1 by
          simp [pathDefect]]
        ring_nf
        simp only [Complex.I_sq]
        ring
      rw [hrewrite]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hDLnorm : ‖fderiv ℝ L w 1 - (Λw : ℂ)‖ ≤ δ / ‖Z w‖ + Λw / 512 := by
      rw [hDL1]
      exact (norm_sub_le _ _).trans (add_le_add
        (by rw [norm_mul, Complex.norm_I, one_mul]; exact hpd)
        (by rw [norm_mul, Complex.norm_I, one_mul]; exact hE))
    have hsplit : fderiv ℝ L w v - (Λw : ℂ) * v =
        (v.re : ℂ) * (fderiv ℝ L w 1 - (Λw : ℂ)) +
          (v.im : ℂ) * (fderiv ℝ L w Complex.I - Complex.I * (Λw : ℂ)) := by
      have hv : v = (v.re : ℂ) + Complex.I * (v.im : ℂ) := by
        apply Complex.ext <;> simp
      calc fderiv ℝ L w v - (Λw : ℂ) * v
          = (v.re : ℂ) * fderiv ℝ L w 1 + (v.im : ℂ) * fderiv ℝ L w Complex.I -
              (Λw : ℂ) * v := by
            conv_lhs => rw [hlin w hw v]
        _ = (v.re : ℂ) * fderiv ℝ L w 1 + (v.im : ℂ) * fderiv ℝ L w Complex.I -
              (Λw : ℂ) * ((v.re : ℂ) + Complex.I * (v.im : ℂ)) := by
            conv_lhs => arg 2; rw [hv]
        _ = (v.re : ℂ) * (fderiv ℝ L w 1 - (Λw : ℂ)) +
              (v.im : ℂ) * (fderiv ℝ L w Complex.I - Complex.I * (Λw : ℂ)) := by
            ring_nf
    have hLbound : ‖fderiv ℝ L w v - (Λw : ℂ) * v‖ ≤
        (δ / ‖Z w‖ + Λw / 256) * ‖v‖ := by
      rw [hsplit]
      have h1 : ‖(v.re : ℂ) * (fderiv ℝ L w 1 - (Λw : ℂ))‖ ≤
          ‖v‖ * (δ / ‖Z w‖ + Λw / 512) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (Complex.abs_re_le_norm v) hDLnorm (norm_nonneg _) (norm_nonneg _)
      have h2 : ‖(v.im : ℂ) * (fderiv ℝ L w Complex.I - Complex.I * (Λw : ℂ))‖ ≤
          ‖v‖ * (Λw / 512) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (Complex.abs_im_le_norm v) hE (norm_nonneg _) (norm_nonneg _)
      calc ‖(v.re : ℂ) * (fderiv ℝ L w 1 - (Λw : ℂ)) +
              (v.im : ℂ) * (fderiv ℝ L w Complex.I - Complex.I * (Λw : ℂ))‖
          ≤ ‖(v.re : ℂ) * (fderiv ℝ L w 1 - (Λw : ℂ))‖ +
              ‖(v.im : ℂ) * (fderiv ℝ L w Complex.I - Complex.I * (Λw : ℂ))‖ :=
            norm_add_le _ _
        _ ≤ ‖v‖ * (δ / ‖Z w‖ + Λw / 512) + ‖v‖ * (Λw / 512) := add_le_add h1 h2
        _ = (δ / ‖Z w‖ + Λw / 256) * ‖v‖ := by ring
    have hfactor : fderiv ℝ Z w v - Z w * (Λw : ℂ) * v =
        Z w * (fderiv ℝ L w v - (Λw : ℂ) * v) := by
      rw [hmul w hw v]
      ring
    rw [hfactor, norm_mul]
    have hZpos : 0 < ‖Z w‖ := norm_pos_iff.mpr
      (by simp [Z, L, BandDetermination.scale, Complex.exp_ne_zero])
    calc ‖Z w‖ * ‖fderiv ℝ L w v - (Λw : ℂ) * v‖
        ≤ ‖Z w‖ * ((δ / ‖Z w‖ + Λw / 256) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hLbound (norm_nonneg _)
      _ = (δ + ‖Z w‖ * Λw / 256) * ‖v‖ := by field_simp [hZpos.ne']
  have hcont : ContinuousOn (fun w => ‖Z w‖) (closedBall z ρ) := by
    refine continuous_norm.comp_continuousOn ?_
    intro w hw
    exact (hdiffZ w hw).continuousAt.continuousWithinAt
  obtain ⟨wM, hwM, hmax⟩ := (isCompact_closedBall z ρ).exists_isMaxOn
    ⟨z, hzball⟩ hcont
  let M : ℝ := ‖Z wM‖
  have hMge : ‖Z z‖ ≤ M := hmax hzball
  have hMpos : 0 < M := lt_of_lt_of_le hZz_pos hMge
  let Kcoef : ℝ := (1025 / 1024) * (257 / 256)
  have hKnonneg : 0 ≤ Kcoef := by norm_num [Kcoef]
  have hKsmall : Kcoef / 1024 ≤ 1 / 256 := by norm_num [Kcoef]
  have hmaxRatio : (256 : ℝ) / 255 * (1 + 1 / 1024 ^ 2) ≤ 65 / 64 := by norm_num
  have hΔratio : (65 : ℝ) / 64 / 256 + 1 / 1024 ^ 2 ≤ 1 / 128 := by norm_num
  have hoscRatio : (65 : ℝ) / 64 * (1025 / 1024) / 256 + (1 / 128) * (1025 / 1024) +
      1 / 1024 + 1 / 256 ≤ 1 / 32 := by norm_num
  have hsixteen : (1 : ℝ) / 32 + 1 / 512 ≤ 1 / 16 := by norm_num
  have hCnonneg : 0 ≤ δ + M * Λ0 * Kcoef :=
    add_nonneg hδ0 (mul_nonneg (mul_nonneg hMpos.le hΛ0.le) hKnonneg)
  have hρΛ : Λ0 * ρ ≤ 1 / 1024 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]
    have hmul : (Λ0 * ρ) * 1024 = 1024 * ρ * P.rate r z.re := by
      simp [Λ0]
      ring
    rw [hmul]
    exact hradius
  have hδρ : δ * ρ ≤ ‖Z z‖ / 1024 ^ 2 := by
    have hδle : δ ≤ ‖Z z‖ * Λ0 / 1024 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]
      have hmul : δ * 1024 = 1024 * δ := by ring
      rw [hmul]
      simpa [Λ0] using hdefectSmall
    calc δ * ρ ≤ (‖Z z‖ * Λ0 / 1024) * ρ := mul_le_mul_of_nonneg_right hδle hρ.le
      _ = ‖Z z‖ * (Λ0 * ρ) / 1024 := by ring
      _ ≤ ‖Z z‖ * (1 / 1024) / 1024 := by
          have hmulLe : ‖Z z‖ * (Λ0 * ρ) ≤ ‖Z z‖ * (1 / 1024) :=
            mul_le_mul_of_nonneg_left hρΛ (norm_nonneg _)
          exact div_le_div_of_nonneg_right hmulLe (by norm_num)
      _ = ‖Z z‖ / 1024 ^ 2 := by ring
  have hop (w : ℂ) (hw : w ∈ closedBall z ρ) :
      ‖fderiv ℝ Z w‖ ≤ δ + M * Λ0 * Kcoef := by
    apply ContinuousLinearMap.opNorm_le_bound _ hCnonneg
    intro v
    have htri : ‖fderiv ℝ Z w v‖ ≤
        ‖fderiv ℝ Z w v - Z w * (P.rate r w.re : ℂ) * v‖ +
          ‖Z w * (P.rate r w.re : ℂ) * v‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (fderiv ℝ Z w v - Z w * (P.rate r w.re : ℂ) * v)
        (Z w * (P.rate r w.re : ℂ) * v)
    have hΛw : 0 ≤ P.rate r w.re := by
      have hlog := geometry.reference_positive sign p r w.re (hball hw).1
      have hlow := (geometry.real_rate_bounds sign p r w.re (hball hw).1).1
      exact (lt_of_lt_of_le (div_pos (by linarith) geometry.constant_positive) hlow).le
    calc ‖fderiv ℝ Z w v‖
        ≤ (δ + ‖Z w‖ * P.rate r w.re / 256) * ‖v‖ +
            ‖Z w‖ * P.rate r w.re * ‖v‖ := by
          refine htri.trans (add_le_add (hdev w hw v) ?_)
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg hΛw]
      _ = (δ + ‖Z w‖ * P.rate r w.re * (257 / 256)) * ‖v‖ := by ring
      _ ≤ (δ + M * (Λ0 * (1025 / 1024)) * (257 / 256)) * ‖v‖ := by
          gcongr
          · exact hmax hw
          · exact (hrate w hw).2
      _ = (δ + M * Λ0 * Kcoef) * ‖v‖ := by ring
  have hlip (w : ℂ) (hw : w ∈ closedBall z ρ) :
      ‖Z w - Z z‖ ≤ (δ + M * Λ0 * Kcoef) * ‖w - z‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx => (hdiffZ x hx).hasFDerivAt.hasFDerivWithinAt) hop
      (convex_closedBall z ρ) hzball hw
  have hstep (w : ℂ) (hw : w ∈ closedBall z ρ) :
      ‖Z w - Z z‖ ≤ ‖Z z‖ / 1024 ^ 2 + M / 256 := by
    calc ‖Z w - Z z‖ ≤ (δ + M * Λ0 * Kcoef) * ρ := by
          exact (hlip w hw).trans (mul_le_mul_of_nonneg_left
            (mem_closedBall_iff_norm.mp hw) hCnonneg)
      _ = δ * ρ + M * (Λ0 * Kcoef * ρ) := by ring
      _ ≤ ‖Z z‖ / 1024 ^ 2 + M * (Kcoef / 1024) := by
          have hsecond : Λ0 * Kcoef * ρ ≤ Kcoef / 1024 := by
            calc Λ0 * Kcoef * ρ = Kcoef * (Λ0 * ρ) := by ring
              _ ≤ Kcoef * (1 / 1024) := mul_le_mul_of_nonneg_left hρΛ hKnonneg
              _ = Kcoef / 1024 := by ring
          exact add_le_add hδρ (mul_le_mul_of_nonneg_left hsecond hMpos.le)
      _ ≤ ‖Z z‖ / 1024 ^ 2 + M * (1 / 256) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hKsmall hMpos.le)
      _ = ‖Z z‖ / 1024 ^ 2 + M / 256 := by ring
  have hMbound : M ≤ ‖Z z‖ * ((256 / 255) * (1 + 1 / 1024 ^ 2)) := by
    have hstepM := hstep wM hwM
    have hMle : M ≤ ‖Z z‖ + ‖Z z‖ / 1024 ^ 2 + M / 256 := by
      have hnormM : ‖Z wM‖ ≤ ‖Z z‖ + ‖Z wM - Z z‖ := by
        simpa [add_sub_cancel] using norm_add_le (Z z) (Z wM - Z z)
      calc M = ‖Z wM‖ := rfl
        _ ≤ ‖Z z‖ + ‖Z wM - Z z‖ := hnormM
        _ ≤ ‖Z z‖ + (‖Z z‖ / 1024 ^ 2 + M / 256) := by gcongr
        _ = ‖Z z‖ + ‖Z z‖ / 1024 ^ 2 + M / 256 := by ring
    have hmove : M * (255 / 256) ≤ ‖Z z‖ * (1 + 1 / 1024 ^ 2) := by
      have hA : ‖Z z‖ + ‖Z z‖ / 1024 ^ 2 = ‖Z z‖ * (1 + 1 / 1024 ^ 2) := by ring
      have hfactor : M - M / 256 = M * (255 / 256) := by ring
      linarith [hMle, hA, hfactor]
    have hdiv : 0 < (255 : ℝ) / 256 := by norm_num
    have : M ≤ (‖Z z‖ * (1 + 1 / 1024 ^ 2)) / (255 / 256) :=
      (le_div_iff₀ hdiv).mpr hmove
    have hrewrite : (‖Z z‖ * (1 + 1 / 1024 ^ 2)) / (255 / 256) =
        ‖Z z‖ * ((256 / 255) * (1 + 1 / 1024 ^ 2)) := by field_simp
    rw [hrewrite] at this
    exact this
  have hM65 : M ≤ (65 / 64) * ‖Z z‖ := by
    calc M ≤ ‖Z z‖ * ((256 / 255) * (1 + 1 / 1024 ^ 2)) := hMbound
      _ ≤ ‖Z z‖ * (65 / 64) := mul_le_mul_of_nonneg_left hmaxRatio (norm_nonneg _)
      _ = (65 / 64) * ‖Z z‖ := by ring
  have hΔZ (w : ℂ) (hw : w ∈ closedBall z ρ) : ‖Z w - Z z‖ ≤ ‖Z z‖ / 128 := by
    calc ‖Z w - Z z‖ ≤ ‖Z z‖ / 1024 ^ 2 + M / 256 := hstep w hw
      _ ≤ ‖Z z‖ / 1024 ^ 2 + ((65 / 64) * ‖Z z‖) / 256 := by gcongr
      _ = ‖Z z‖ * ((65 / 64) / 256 + 1 / 1024 ^ 2) := by ring
      _ ≤ ‖Z z‖ * (1 / 128) := mul_le_mul_of_nonneg_left hΔratio (norm_nonneg _)
      _ = ‖Z z‖ / 128 := by ring
  have hosc (w : ℂ) (hw : w ∈ closedBall z ρ) :
      ‖fderiv ℝ Z w - fderiv ℝ Z z‖ ≤ 2 * δ + ‖Z z‖ * Λ0 / 32 := by
    apply ContinuousLinearMap.opNorm_le_bound _
      (by nlinarith [hδ0, norm_nonneg (Z z), hΛ0.le])
    intro v
    let Λw : ℝ := P.rate r w.re
    have hthree : ‖(fderiv ℝ Z w - fderiv ℝ Z z) v‖ ≤
        ‖fderiv ℝ Z w v - Z w * (Λw : ℂ) * v‖ +
          ‖Z w * (Λw : ℂ) * v - Z z * (Λ0 : ℂ) * v‖ +
          ‖fderiv ℝ Z z v - Z z * (Λ0 : ℂ) * v‖ := by
      have hsum : (fderiv ℝ Z w - fderiv ℝ Z z) v =
          (fderiv ℝ Z w v - Z w * (Λw : ℂ) * v) +
            (Z w * (Λw : ℂ) * v - Z z * (Λ0 : ℂ) * v) +
            (Z z * (Λ0 : ℂ) * v - fderiv ℝ Z z v) := by
        simp
      have hlast : ‖Z z * (Λ0 : ℂ) * v - fderiv ℝ Z z v‖ =
          ‖fderiv ℝ Z z v - Z z * (Λ0 : ℂ) * v‖ := by rw [norm_sub_rev]
      calc ‖(fderiv ℝ Z w - fderiv ℝ Z z) v‖
          = ‖(fderiv ℝ Z w v - Z w * (Λw : ℂ) * v) +
              (Z w * (Λw : ℂ) * v - Z z * (Λ0 : ℂ) * v) +
              (Z z * (Λ0 : ℂ) * v - fderiv ℝ Z z v)‖ := by rw [hsum]
        _ ≤ ‖fderiv ℝ Z w v - Z w * (Λw : ℂ) * v‖ +
              ‖Z w * (Λw : ℂ) * v - Z z * (Λ0 : ℂ) * v‖ +
              ‖Z z * (Λ0 : ℂ) * v - fderiv ℝ Z z v‖ := by
            refine (norm_add_le _ _).trans ?_
            exact add_le_add (norm_add_le _ _) le_rfl
        _ = ‖fderiv ℝ Z w v - Z w * (Λw : ℂ) * v‖ +
              ‖Z w * (Λw : ℂ) * v - Z z * (Λ0 : ℂ) * v‖ +
              ‖fderiv ℝ Z z v - Z z * (Λ0 : ℂ) * v‖ := by rw [hlast]
    have hmid : ‖Z w * (Λw : ℂ) - Z z * (Λ0 : ℂ)‖ ≤
        ‖Z w - Z z‖ * Λw + ‖Z z‖ * |Λw - Λ0| := by
      have hdiff : Z w * (Λw : ℂ) - Z z * (Λ0 : ℂ) =
          (Z w - Z z) * (Λw : ℂ) + Z z * ((Λw - Λ0 : ℝ) : ℂ) := by
        have hc : ((Λw - Λ0 : ℝ) : ℂ) = (Λw : ℂ) - (Λ0 : ℂ) := by simp
        rw [hc]
        ring
      have hΛwnn : 0 ≤ Λw := by
        have hlog := geometry.reference_positive sign p r w.re (hball hw).1
        have hlow := (geometry.real_rate_bounds sign p r w.re (hball hw).1).1
        exact (lt_of_lt_of_le (div_pos (by linarith) geometry.constant_positive) hlow).le
      rw [hdiff]
      calc ‖(Z w - Z z) * (Λw : ℂ) + Z z * ((Λw - Λ0 : ℝ) : ℂ)‖
          ≤ ‖(Z w - Z z) * (Λw : ℂ)‖ + ‖Z z * ((Λw - Λ0 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = ‖Z w - Z z‖ * Λw + ‖Z z‖ * |Λw - Λ0| := by
            rw [norm_mul, norm_mul, Complex.norm_of_nonneg hΛwnn, Complex.norm_real,
              Real.norm_eq_abs]
    have hrel : ‖fderiv ℝ Z w v - Z w * (Λw : ℂ) * v‖ +
        ‖Z w * (Λw : ℂ) * v - Z z * (Λ0 : ℂ) * v‖ +
        ‖fderiv ℝ Z z v - Z z * (Λ0 : ℂ) * v‖ ≤
        (2 * δ + ‖Z z‖ * Λ0 / 32) * ‖v‖ := by
      have hΛwle := (hrate w hw).2
      have hΔΛ := (hrate w hw).1
      calc ‖fderiv ℝ Z w v - Z w * (Λw : ℂ) * v‖ +
            ‖Z w * (Λw : ℂ) * v - Z z * (Λ0 : ℂ) * v‖ +
            ‖fderiv ℝ Z z v - Z z * (Λ0 : ℂ) * v‖
          ≤ (δ + ‖Z w‖ * Λw / 256) * ‖v‖ +
              (‖Z w - Z z‖ * Λw + ‖Z z‖ * |Λw - Λ0|) * ‖v‖ +
              (δ + ‖Z z‖ * Λ0 / 256) * ‖v‖ := by
            refine add_le_add (add_le_add (hdev w hw v) ?_) (hdev z hzball v)
            have hfac : Z w * (Λw : ℂ) * v - Z z * (Λ0 : ℂ) * v =
                (Z w * (Λw : ℂ) - Z z * (Λ0 : ℂ)) * v := by ring
            rw [hfac, norm_mul]
            exact mul_le_mul_of_nonneg_right hmid (norm_nonneg v)
        _ ≤ (δ + ((65 / 64) * ‖Z z‖) * (Λ0 * (1025 / 1024)) / 256) * ‖v‖ +
              ((‖Z z‖ / 128) * (Λ0 * (1025 / 1024)) + ‖Z z‖ * (Λ0 / 1024)) * ‖v‖ +
              (δ + ‖Z z‖ * Λ0 / 256) * ‖v‖ := by
            have hZw : ‖Z w‖ ≤ (65 / 64) * ‖Z z‖ := (hmax hw).trans hM65
            have hΛnn : 0 ≤ Λw := by
              have hlog := geometry.reference_positive sign p r w.re (hball hw).1
              have hlow := (geometry.real_rate_bounds sign p r w.re (hball hw).1).1
              exact (lt_of_lt_of_le (div_pos (by linarith) geometry.constant_positive) hlow).le
            have hZwΛ : ‖Z w‖ * Λw / 256 ≤
                ((65 / 64) * ‖Z z‖) * (Λ0 * (1025 / 1024)) / 256 := by
              apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 256)
              exact mul_le_mul hZw hΛwle hΛnn (mul_nonneg (by norm_num) (norm_nonneg _))
            have hΔterm : ‖Z w - Z z‖ * Λw + ‖Z z‖ * |Λw - Λ0| ≤
                (‖Z z‖ / 128) * (Λ0 * (1025 / 1024)) + ‖Z z‖ * (Λ0 / 1024) := by
              exact add_le_add
                (mul_le_mul (hΔZ w hw) hΛwle hΛnn (div_nonneg (norm_nonneg _) (by norm_num)))
                (mul_le_mul_of_nonneg_left hΔΛ (norm_nonneg _))
            exact add_le_add (add_le_add
              (mul_le_mul_of_nonneg_right (add_le_add le_rfl hZwΛ) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hΔterm (norm_nonneg _))) le_rfl
        _ = (2 * δ + ‖Z z‖ * Λ0 *
              ((65 / 64) * (1025 / 1024) / 256 + (1 / 128) * (1025 / 1024) +
                1 / 1024 + 1 / 256)) * ‖v‖ := by ring
        _ ≤ (2 * δ + ‖Z z‖ * Λ0 / 32) * ‖v‖ := by
            have hnonneg : 0 ≤ ‖Z z‖ * Λ0 := mul_nonneg (norm_nonneg _) hΛ0.le
            have hcoef := mul_le_mul_of_nonneg_left hoscRatio hnonneg
            have hdiv : ‖Z z‖ * Λ0 / 32 = ‖Z z‖ * Λ0 * (1 / 32) := by ring
            rw [hdiv]
            exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hcoef) (norm_nonneg _)
    exact hthree.trans hrel
  have hA : ‖(fderiv ℝ Z z 1 + Complex.I * fderiv ℝ Z z Complex.I) / 2‖ ≤ δ / 2 := by
    have hDZ1 := hmul z hzball 1
    have hDZI := hmul z hzball Complex.I
    have hpdEq : pathDefect L z =
        fderiv ℝ L z Complex.I - Complex.I * fderiv ℝ L z 1 := by
      simp [pathDefect, L]
    have hform : (fderiv ℝ Z z 1 + Complex.I * fderiv ℝ Z z Complex.I) / 2 =
        Z z * (Complex.I * pathDefect L z / 2) := by
      rw [hDZ1, hDZI, hpdEq]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hform, norm_mul]
    have hI : ‖Complex.I * pathDefect L z / 2‖ = ‖pathDefect L z‖ / 2 := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul]
      norm_num
    rw [hI]
    have hZpos := hZz_pos
    calc ‖Z z‖ * (‖pathDefect L z‖ / 2) ≤ ‖Z z‖ * ((δ / ‖Z z‖) / 2) := by
          gcongr
          exact hpdNorm z hzball
      _ = δ / 2 := by field_simp [hZpos.ne']
  have hH : ‖(fderiv ℝ Z z 1 - Complex.I * fderiv ℝ Z z Complex.I) / 2 - Z z * (Λ0 : ℂ)‖ ≤
      δ / 2 + ‖Z z‖ * Λ0 / 512 := by
    set DL1 : ℂ := fderiv ℝ L z 1
    set DLI : ℂ := fderiv ℝ L z Complex.I
    set pd : ℂ := pathDefect L z
    set E : ℂ := DLI - Complex.I * (Λ0 : ℂ)
    have hDZ1 : fderiv ℝ Z z 1 = Z z * DL1 := hmul z hzball 1
    have hDZI : fderiv ℝ Z z Complex.I = Z z * DLI := hmul z hzball Complex.I
    have hpdEq : pd = DLI - Complex.I * DL1 := rfl
    have hEn : ‖E‖ ≤ Λ0 / 512 := by simpa [E, DLI, Λ0] using hEnorm z hzball
    have hpdn : ‖pd‖ ≤ δ / ‖Z z‖ := by simpa [pd, L] using hpdNorm z hzball
    have hident : (DL1 - Complex.I * DLI) / 2 - (Λ0 : ℂ) =
        Complex.I * pd / 2 - Complex.I * E := by
      have hE : E = DLI - Complex.I * (Λ0 : ℂ) := rfl
      rw [hpdEq, hE]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hfactor : (fderiv ℝ Z z 1 - Complex.I * fderiv ℝ Z z Complex.I) / 2 -
        Z z * (Λ0 : ℂ) = Z z * ((DL1 - Complex.I * DLI) / 2 - (Λ0 : ℂ)) := by
      rw [hDZ1, hDZI]
      ring
    rw [hfactor, hident, norm_mul]
    calc ‖Z z‖ * ‖Complex.I * pd / 2 - Complex.I * E‖
        ≤ ‖Z z‖ * (‖Complex.I * pd / 2‖ + ‖Complex.I * E‖) := by
          gcongr
          exact norm_sub_le _ _
      _ = ‖Z z‖ * (‖pd‖ / 2 + ‖E‖) := by
          rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
          norm_num
      _ ≤ ‖Z z‖ * ((δ / ‖Z z‖) / 2 + Λ0 / 512) := by
          gcongr
      _ = δ / 2 + ‖Z z‖ * Λ0 / 512 := by field_simp [hZz_pos.ne']
  have hW := norm_deriv_sub_wirtinger_le_aux hρ hf
    (fun w hw => (hdiffZ w hw).hasFDerivAt.hasFDerivWithinAt) hosc
    (fun w hw => by simpa [Z] using hclose w hw)
  let Hexpr : ℂ := (fderiv ℝ Z z 1 - Complex.I * fderiv ℝ Z z Complex.I) / 2
  have htri : ‖deriv f z - Z z * (Λ0 : ℂ)‖ ≤
      ‖deriv f z - Hexpr‖ + ‖Hexpr - Z z * (Λ0 : ℂ)‖ := by
    simpa [Hexpr, sub_add_cancel] using norm_add_le
      (deriv f z - Hexpr) (Hexpr - Z z * (Λ0 : ℂ))
  have hcloseW : ‖deriv f z - Hexpr‖ ≤
      ε / ρ + (2 * δ + ‖Z z‖ * Λ0 / 32) +
        ‖(fderiv ℝ Z z 1 + Complex.I * fderiv ℝ Z z Complex.I) / 2‖ := by
    simpa [Hexpr] using hW
  calc ‖deriv f z - Z z * (Λ0 : ℂ)‖
      ≤ ‖deriv f z - Hexpr‖ + ‖Hexpr - Z z * (Λ0 : ℂ)‖ := htri
    _ ≤ ε / ρ + (2 * δ + ‖Z z‖ * Λ0 / 32) + δ / 2 + (δ / 2 + ‖Z z‖ * Λ0 / 512) := by
        exact add_le_add (hcloseW.trans (by linarith [hA])) hH
    _ = ε / ρ + 3 * δ + ‖Z z‖ * Λ0 * (1 / 32 + 1 / 512) := by ring
    _ ≤ ε / ρ + 4 * δ + ‖Z z‖ * Λ0 / 16 := by
        have hprod : 0 ≤ ‖Z z‖ * Λ0 := mul_nonneg (norm_nonneg _) hΛ0.le
        nlinarith [hsixteen, hδ0, hprod]
    _ = ε / ρ + 4 * δ + ‖Z z‖ * P.rate r z.re / 16 := by simp [Λ0, Z]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

set_option maxHeartbeats 8000000 in
/-- The signed slice derivative of the biased barrier at a nonfinal index. -/
theorem nonfinal_inwardBarrier_slice_derivative {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) {i : ι} {sign : Bool}
    {ub u t cutFloor ρ ε δ : ℝ} {bias : ℂ → ℂ} (hfloor : 0 ≤ cutFloor)
    (hbiasAnalytic : AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re})
    (hbiasSmall : ∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1)
    (hlate : cutFloor + 1 / 2 ≤ u)
    (herror : (A.test i).geometry.error.value u ≤ 1 / 16)
    (hrate : 2 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u)
    (hspeed : 64 ≤ (A.test i).path.rate p u)
    (hlog : 18 ≤ (A.test i).path.referenceLog p u)
    (hgap : ∀ r, p < r → 2 ^ 9 * (|Q.sideWeight| + 1) * (m + 1) ≤
      (A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u)
    (ht : ((A.test i).geometry.room sign p).good u ≤ t)
    (hts : t < ((A.test i).geometry.room sign p).side u)
    (hscale : ∀ r : Fin m, p ≤ r → AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i ub bias r)
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩ {z : ℂ | ub < z.re}))
    (hlogAnalytic : AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i ub bias p)
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩ {z : ℂ | ub < z.re}))
    (hidentity : ∀ z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
        {z : ℂ | ub < z.re},
      Complex.exp (inwardBiasedCoupledLogarithm G i ub bias p z) =
        inwardBiasedCoupledRate G i ub bias p z)
    (hlogLower : ∀ z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
        {z : ℂ | ub < z.re},
      16 ≤ (inwardBiasedCoupledLogarithm G i ub bias p z).re)
    (hρ : 0 < ρ)
    (hball : closedBall (atHeight sign u t) ρ ⊆
      coupledDomain (rootClippedGeometry (A.test i).geometry) sign p ∩
        coupledInterior (A.test i).geometry sign p p ∩ {z : ℂ | ub < z.re})
    (hclose : ∀ r : Fin m, p ≤ r → ∀ w ∈ sphere (atHeight sign u t) ρ,
      ‖correctedFullCoupledRate G i ub r w - fullCoupledRate G i r w‖ ≤ ε)
    (hdefect : ∀ r : Fin m, p ≤ r → ∀ w ∈ closedBall (atHeight sign u t) ρ,
      ‖pathDefect (fullCoupledRate G i r) w‖ ≤ δ)
    (hballError : ∀ w ∈ closedBall (atHeight sign u t) ρ,
      (A.test i).geometry.error.value w.re ≤ 1 / 1024)
    (hradius : ∀ r : Fin m, p ≤ r → 1024 * ρ * (A.test i).path.rate r u ≤ 1)
    (hdefectSmall : ∀ r : Fin m, p ≤ r → 1024 * δ ≤
      ‖((A.test i).geometry.determination sign p).scale r (atHeight sign u t)‖ *
        (A.test i).path.rate r u)
    (hratio : 2 ^ 6 * (|Q.sideWeight| + 1) * (m + 1) * (ε / ρ + 4 * δ) ≤
      Real.exp ((A.test i).path.referenceLog p u - 1) * (A.test i).path.rate p u) :
    ∃ X : ℂ, HasDerivAt
        (fun s : ℝ => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower (atHeight sign u s)).re)
        (-lateralSign sign * X.im) t ∧
      0 < lateralSign sign * X.im ∧
      ‖X‖ ≤ 2 * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u := by
  classical
  let geometry := (A.test i).geometry
  let path := (A.test i).path
  let z : ℂ := atHeight sign u t
  let K : ℝ := geometry.sidePower
  let W : ℝ := geometry.sideWeight
  let Rb : Fin m → ℂ → ℂ := inwardBiasedCoupledRate G i ub bias
  let Lb : ℂ → ℂ := inwardBiasedCoupledLogarithm G i ub bias p
  let corr : Fin m → ℂ → ℂ := correctedFullCoupledRate G i ub
  let U : Set ℂ :=
    fullCoupledDomain (rootClippedGeometry geometry) p ∩ {w : ℂ | ub < w.re}
  let later : Finset (Fin m) := Finset.univ.filter (fun r : Fin m => p < r)
  let B : ℝ := ε / ρ + 4 * δ
  have hzre : z.re = u := atHeight_re sign u t
  have hroom : closedBall z ρ ⊆ (geometry.room sign p).domain := by
    intro w hw
    exact ((hball hw).1.2).1
  have hballU : closedBall z ρ ⊆ U := by
    intro w hw
    exact ⟨⟨sign, (hball hw).1.1⟩, (hball hw).2⟩
  have hρhalf : ρ ≤ (1 : ℝ) / 2 := by
    have h64 : (64 : ℝ) ≤ path.rate p u := hspeed
    have hleft : (1024 : ℝ) * ρ * 64 ≤ 1024 * ρ * path.rate p u := by
      have hcoef : 0 ≤ (1024 : ℝ) * ρ := mul_nonneg (by norm_num) hρ.le
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left h64 hcoef
    have h1 : (1024 : ℝ) * ρ * 64 ≤ 1 := hleft.trans (hradius p le_rfl)
    have hassoc : (1024 : ℝ) * 64 * ρ = 1024 * ρ * 64 := by ring
    have : (1024 : ℝ) * 64 * ρ ≤ 1 := by rwa [hassoc]
    nlinarith
  have hballHalf : closedBall z ρ ⊆ {w : ℂ | -1 < w.re} := by
    intro w hw
    have hd : ‖w - z‖ ≤ ρ := mem_closedBall_iff_norm.mp hw
    have hlow := (abs_le.mp ((Complex.abs_re_le_norm (w - z)).trans hd)).1
    simp only [Complex.sub_re] at hlow
    rw [hzre] at hlow
    change -1 < w.re
    linarith [hlate, hfloor, hρhalf]
  have hclosedSub : closedBall z ρ ⊆ U ∩ {w : ℂ | -1 < w.re} :=
    subset_inter hballU hballHalf
  have hzU : z ∈ U := hballU (mem_closedBall_self hρ.le)
  have hzHalf : z ∈ {w : ℂ | -1 < w.re} := hballHalf (mem_closedBall_self hρ.le)
  have hzRoom : z ∈ (geometry.room sign p).domain := hroom (mem_closedBall_self hρ.le)
  have hu : (geometry.room sign p).start < u := by
    simpa [hzre] using hzRoom.1
  have hfullScale (r : Fin m) (hr : p ≤ r) (w : ℂ) (hw : w ∈ closedBall z ρ) :
      fullCoupledRate G i r w = (geometry.determination sign p).scale r w := by
    have hclip := (hball hw).1.1
    have hinter := (hball hw).1.2
    have horig := (rootClippedNarrowing geometry p).coupled_subset sign hclip
    rw [fullCoupledRate_eqOn Q i sign r hr horig]
    exact (G.packet i sign).rate_piece p le_rfl r w hr hinter horig
  have hdefScale (r : Fin m) (hr : p ≤ r) (w : ℂ) (hw : w ∈ closedBall z ρ) :
      ‖pathDefect ((geometry.determination sign p).scale r) w‖ ≤ δ := by
    have hclip := (hball hw).1.1
    have hinter := (hball hw).1.2
    have horig := (rootClippedNarrowing geometry p).coupled_subset sign hclip
    have hclosed : w ∈ coupledClosedInterior geometry sign p p := by
      obtain ⟨hband, hrest⟩ := hinter
      exact ⟨hband, fun h => (hrest.1 h).le, fun h => (hrest.2 h).le⟩
    have hloc := (G.packet i sign).closed_rate_local p le_rfl r w hr hclosed horig
    have hevent : fullCoupledRate G i r =ᶠ[𝓝 w] (G.packet i sign).rate r := by
      filter_upwards [(Q.domains_open i sign).mem_nhds horig] with x hx
      exact fullCoupledRate_eqOn Q i sign r hr hx
    have hpd : pathDefect (fullCoupledRate G i r) w =
        pathDefect ((geometry.determination sign p).scale r) w :=
      (pathDefect_congr hevent).trans (pathDefect_congr hloc)
    rw [← hpd]
    exact hdefect r hr w hw
  have hdiffOn (r : Fin m) (hr : p ≤ r) :
      DifferentiableOn ℂ (corr r) (U ∩ {w : ℂ | -1 < w.re}) := by
    by_cases hrp : r = p
    · rw [hrp]
      have hEq : corr p = Rb p + bias := by
        funext w
        simp only [corr, Rb, inwardBiasedCoupledRate, Pi.add_apply, ite_true]
        ring
      rw [hEq]
      exact ((hscale p le_rfl).differentiableOn.mono Set.inter_subset_left).add
        (hbiasAnalytic.differentiableOn.mono Set.inter_subset_right)
    · have hEq : corr r = Rb r := by
        funext w
        simp only [corr, Rb, inwardBiasedCoupledRate]
        rw [ite_eq_right hrp]
      rw [hEq]
      exact (hscale r hr).differentiableOn.mono Set.inter_subset_left
  have hf (r : Fin m) (hr : p ≤ r) : DiffContOnCl ℂ (corr r) (ball z ρ) :=
    (hdiffOn r hr).diffContOnCl_ball hclosedSub
  have hnhdsBall : closedBall z ρ ∈ 𝓝 z :=
    mem_of_superset (ball_mem_nhds z hρ) ball_subset_closedBall
  have hcorrAt (r : Fin m) (hr : p ≤ r) :
      HasDerivAt (corr r) (deriv (corr r) z) z :=
    ((hdiffOn r hr).mono hclosedSub).differentiableAt hnhdsBall |>.hasDerivAt
  have hspeedBound (r : Fin m) (hr : p ≤ r) :
      ‖deriv (corr r) z - (geometry.determination sign p).scale r z *
          (path.rate r u : ℂ)‖ ≤
        B + ‖(geometry.determination sign p).scale r z‖ * path.rate r u / 16 := by
    have haux := norm_deriv_sub_scale_mul_rate_le_aux geometry hr hρ hroom (hf r hr)
      (fun w hw => by
        have h := hclose r hr w hw
        rwa [hfullScale r hr w (sphere_subset_closedBall hw)] at h)
      (fun w hw => hdefScale r hr w hw)
      (fun w hw => by simpa [geometry] using hballError w hw)
      (by simpa [hzre, path] using hradius r hr)
      (by simpa [hzre, path] using hdefectSmall r hr)
    simpa [B, hzre, path, add_comm, add_left_comm, add_assoc] using haux
  have hratePos (r : Fin m) : 0 < path.rate r u := by
    have hlog := geometry.reference_positive sign p r u hu
    have hlow := (geometry.real_rate_bounds sign p r u hu).1
    exact lt_of_lt_of_le (div_pos (by linarith) geometry.constant_positive) hlow
  let Z : ℂ := (geometry.determination sign p).scale p z
  let Λ : ℝ := path.rate p u
  let D : ℂ := deriv (corr p) z / Z
  let Φ : ℂ := powerBarrierDerivativeFactor K (Lb z)
  let S : ℂ := ∑ r ∈ later, deriv (corr r) z
  let X : ℂ := (Z * D - deriv bias z) * Φ - (W : ℂ) * S
  have hZne : Z ≠ 0 := by
    simp [Z, BandDetermination.scale, Complex.exp_ne_zero]
  have hZpos : 0 < ‖Z‖ := norm_pos_iff.mpr hZne
  have hΛpos : 0 < Λ := by simpa [Λ] using hratePos p
  have hΛnn : 0 ≤ Λ := hΛpos.le
  have hWnn : 0 ≤ W := geometry.sideWeight_positive.le
  have hδnn : 0 ≤ δ :=
    (norm_nonneg _).trans (hdefect p le_rfl z (mem_closedBall_self hρ.le))
  have hεnn : 0 ≤ ε := by
    have hw : z + (ρ : ℂ) ∈ sphere z ρ := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact (norm_nonneg _).trans (hclose p le_rfl _ hw)
  have hBnn : 0 ≤ B := by
    dsimp [B]
    positivity
  have hangular := geometry.angular_real sign p p z le_rfl hzRoom
  have hReLow : path.referenceLog p u - (1 : ℝ) / 16 ≤
      ((geometry.determination sign p).logarithm p z).re := by
    have hlow := (abs_le.mp hangular).1
    rw [hzre] at hlow
    linarith [herror]
  have hReHigh : ((geometry.determination sign p).logarithm p z).re ≤
      path.referenceLog p u + 1 := by
    have hhigh := (abs_le.mp hangular).2
    rw [hzre] at hhigh
    linarith [herror]
  have hZnorm : ‖Z‖ = Real.exp (((geometry.determination sign p).logarithm p z).re) := by
    simp [Z, BandDetermination.scale, Complex.norm_exp]
  have hZexp : Real.exp (path.referenceLog p u - 1) ≤ ‖Z‖ := by
    rw [hZnorm]
    exact Real.exp_le_exp.mpr (by linarith [hReLow])
  have hZone : (1 : ℝ) ≤ ‖Z‖ := by
    rw [hZnorm]
    exact Real.one_le_exp (by linarith [hlog, hReLow])
  have hZup : ‖Z‖ ≤ Real.exp (path.referenceLog p u + 1) := by
    rw [hZnorm]
    exact Real.exp_le_exp.mpr hReHigh
  have hBover : B / ‖Z‖ ≤ Λ / 64 := by
    have hden : (1 : ℝ) ≤ (|Q.sideWeight| + 1) * ((m : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ |Q.sideWeight| + 1 := le_add_of_nonneg_left (abs_nonneg _)
      have h2 : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
      have hmul : (1 : ℝ) * 1 ≤ (|Q.sideWeight| + 1) * ((m : ℝ) + 1) :=
        mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (|Q.sideWeight| + 1) * ((m : ℝ) + 1) := hmul
    have hpow : (2 : ℝ) ^ 6 = 64 := by norm_num
    have hcoef : (64 : ℝ) * (|Q.sideWeight| + 1) * ((m : ℝ) + 1) * B ≤
        Real.exp (path.referenceLog p u - 1) * Λ := by
      dsimp only [B, Λ, path]
      simpa [hpow, mul_assoc, mul_left_comm, mul_comm] using hratio
    have h64B : (64 : ℝ) * B ≤ Real.exp (path.referenceLog p u - 1) * Λ := by
      have h64 : (0 : ℝ) ≤ 64 := by norm_num
      have hmul : B * 1 ≤ B * ((|Q.sideWeight| + 1) * ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hden hBnn
      calc (64 : ℝ) * B
          = 64 * (B * 1) := by ring
        _ ≤ 64 * (B * ((|Q.sideWeight| + 1) * ((m : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hmul h64
        _ = 64 * (|Q.sideWeight| + 1) * ((m : ℝ) + 1) * B := by ring
        _ ≤ Real.exp (path.referenceLog p u - 1) * Λ := hcoef
    have hcomp : (64 : ℝ) * B ≤ ‖Z‖ * Λ :=
      h64B.trans (mul_le_mul_of_nonneg_right hZexp hΛnn)
    rw [div_le_iff₀ hZpos]
    rw [← mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 64)]
    have hrhs : (64 : ℝ) * (Λ / 64 * ‖Z‖) = ‖Z‖ * Λ := by ring
    rw [hrhs]
    exact hcomp
  have hDclose : ‖D - (Λ : ℂ)‖ ≤ Λ / 8 := by
    have herr := hspeedBound p le_rfl
    have hquot : D - (Λ : ℂ) = (deriv (corr p) z - Z * (Λ : ℂ)) / Z := by
      simp only [D]
      field_simp [hZne]
    rw [hquot, norm_div]
    rw [div_le_iff₀ hZpos]
    have hBle : B ≤ ‖Z‖ * (Λ / 64) := by
      have := (div_le_iff₀ hZpos).mp hBover
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    calc ‖deriv (corr p) z - Z * (Λ : ℂ)‖
        ≤ B + ‖Z‖ * Λ / 16 := by simpa [Z, Λ] using herr
      _ ≤ ‖Z‖ * (Λ / 64) + ‖Z‖ * Λ / 16 := add_le_add_left hBle _
      _ = ‖Z‖ * (Λ / 64 + Λ / 16) := by ring
      _ ≤ ‖Z‖ * (Λ / 8) := by
          have hfrac : (1 : ℝ) / 64 + 1 / 16 ≤ 1 / 8 := by norm_num
          have hsum : Λ / 64 + Λ / 16 ≤ Λ / 8 := by
            calc Λ / 64 + Λ / 16 = ((1 : ℝ) / 64 + 1 / 16) * Λ := by ring
              _ ≤ (1 / 8) * Λ := mul_le_mul_of_nonneg_right hfrac hΛnn
              _ = Λ / 8 := by ring
          exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = (Λ / 8) * ‖Z‖ := by ring
  have hΦ : ‖Φ - 1‖ ≤ 1 / 8 :=
    norm_powerBarrierDerivativeFactor_sub_one_le
      (by linarith [geometry.sidePower_lower] : (1 : ℝ) ≤ K)
      geometry.sidePower_upper (hlogLower z hzU)
  have hbiasDeriv : ‖deriv bias z‖ ≤ 2 :=
    norm_deriv_bias_le_two_half hfloor hbiasAnalytic hbiasSmall (by rw [hzre]; exact hlate)
  have hpiece (r : Fin m) (hr : p < r) : ∃ c v : ℂ,
      deriv (corr r) z = (geometry.determination sign p).scale r z * c + v ∧
        ‖c‖ ≤ 2 * path.rate r u ∧ ‖v‖ ≤ B := by
    let Zr : ℂ := (geometry.determination sign p).scale r z
    let Λr : ℝ := path.rate r u
    let err : ℂ := deriv (corr r) z - Zr * (Λr : ℂ)
    let bud : ℝ := ‖Zr‖ * Λr / 16
    have hΛr : 0 < Λr := by simpa [Λr] using hratePos r
    have hZrne : Zr ≠ 0 := by
      simp [Zr, BandDetermination.scale, Complex.exp_ne_zero]
    have hZrpos : 0 < ‖Zr‖ := norm_pos_iff.mpr hZrne
    have herr : ‖err‖ ≤ bud + B := by
      have h0 := hspeedBound r hr.le
      have : ‖err‖ ≤ B + ‖Zr‖ * Λr / 16 := by simpa [err, Zr, Λr] using h0
      simpa [bud, add_comm] using this
    have hbudnn : 0 ≤ bud := div_nonneg (mul_nonneg (norm_nonneg _) hΛr.le) (by norm_num)
    have htwo : Λr + Λr / 16 ≤ 2 * Λr := by
      have hfrac : (1 : ℝ) + 1 / 16 ≤ 2 := by norm_num
      calc Λr + Λr / 16 = ((1 : ℝ) + 1 / 16) * Λr := by ring
        _ ≤ 2 * Λr := mul_le_mul_of_nonneg_right hfrac hΛr.le
    by_cases hle : ‖err‖ ≤ bud
    · refine ⟨(Λr : ℂ) + err / Zr, 0, ?_, ?_, ?_⟩
      · have hcancel : Zr * (err / Zr) = err := mul_div_cancel₀ err hZrne
        calc deriv (corr r) z
            = Zr * (Λr : ℂ) + err := by
              dsimp only [err]
              ring
          _ = Zr * (Λr : ℂ) + Zr * (err / Zr) := by
              conv_lhs => rw [← hcancel]
          _ = Zr * ((Λr : ℂ) + err / Zr) + 0 := by
              rw [← mul_add, add_zero]
      · calc ‖(Λr : ℂ) + err / Zr‖ ≤ ‖(Λr : ℂ)‖ + ‖err / Zr‖ := norm_add_le _ _
          _ ≤ Λr + bud / ‖Zr‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg hΛr.le, norm_div]
              exact add_le_add le_rfl (div_le_div_of_nonneg_right hle (norm_nonneg _))
          _ = Λr + Λr / 16 := by
              field_simp [bud, hZrpos.ne']
              ring
          _ ≤ 2 * Λr := htwo
      · simpa using hBnn
    · have hgt : bud < ‖err‖ := lt_of_not_ge hle
      let uvec : ℂ := (bud / ‖err‖) * err
      let v : ℂ := err - uvec
      have hposerr : 0 < ‖err‖ := lt_of_le_of_lt hbudnn hgt
      have huv : ‖uvec‖ = bud := by
        rw [show uvec = ((bud : ℂ) / ‖err‖) * err by rfl, norm_mul]
        have hdiv : ‖(bud : ℂ) / ‖err‖‖ = bud / ‖err‖ := by
          rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hbudnn,
            Real.norm_of_nonneg hposerr.le]
        rw [hdiv]
        field_simp [hposerr.ne']
      have hvnorm : ‖v‖ = ‖err‖ - bud := by
        have hfac : v = ((1 : ℂ) - (bud : ℂ) / ‖err‖) * err := by
          simp only [v, uvec]
          ring
        have hnonneg : 0 ≤ (1 : ℝ) - bud / ‖err‖ := by
          have hlt : bud / ‖err‖ < 1 := (div_lt_one hposerr).mpr hgt
          linarith
        have hcast : ‖(1 : ℂ) - (bud : ℂ) / ‖err‖‖ = 1 - bud / ‖err‖ := by
          have hsub : (1 : ℂ) - (bud : ℂ) / ‖err‖ = ((1 - bud / ‖err‖ : ℝ) : ℂ) := by
            simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
          rw [hsub, Complex.norm_real, Real.norm_of_nonneg hnonneg]
        rw [hfac, norm_mul, hcast]
        field_simp [hposerr.ne']
      refine ⟨(Λr : ℂ) + uvec / Zr, v, ?_, ?_, ?_⟩
      · have hcancel : Zr * (uvec / Zr) = uvec := mul_div_cancel₀ uvec hZrne
        have herruv : err = uvec + v := by
          dsimp only [v]
          abel
        calc deriv (corr r) z
            = Zr * (Λr : ℂ) + err := by
              dsimp only [err]
              ring
          _ = Zr * (Λr : ℂ) + (uvec + v) := by rw [herruv]
          _ = Zr * (Λr : ℂ) + (Zr * (uvec / Zr) + v) := by
              conv_lhs => rw [← hcancel]
          _ = Zr * ((Λr : ℂ) + uvec / Zr) + v := by
              rw [← add_assoc, ← mul_add]
      · calc ‖(Λr : ℂ) + uvec / Zr‖ ≤ ‖(Λr : ℂ)‖ + ‖uvec / Zr‖ := norm_add_le _ _
          _ = Λr + ‖uvec‖ / ‖Zr‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg hΛr.le, norm_div]
          _ = Λr + bud / ‖Zr‖ := by rw [huv]
          _ = Λr + Λr / 16 := by
              field_simp [bud, hZrpos.ne']
              ring
          _ ≤ 2 * Λr := htwo
      · rw [hvnorm]
        linarith only [herr]
  choose c v hcv using hpiece
  let cfun : Fin m → ℂ := fun r => if h : p < r then c r h else 0
  let vfun : Fin m → ℂ := fun r => if h : p < r then v r h else 0
  have hSsplit : S = ∑ r ∈ later, (geometry.determination sign p).scale r z * cfun r +
      ∑ r ∈ later, vfun r := by
    have hpoint : ∀ r ∈ later, deriv (corr r) z =
        (geometry.determination sign p).scale r z * cfun r + vfun r := by
      intro r hr
      have hpr : p < r := (Finset.mem_filter.mp hr).2
      simpa [cfun, vfun, hpr] using (hcv r hpr).1
    rw [show S = ∑ r ∈ later, deriv (corr r) z by rfl, Finset.sum_congr rfl hpoint,
      Finset.sum_add_distrib]
  have horder := (geometry.room sign p).ordered u hu
  have hsidePos := (geometry.room sign p).side_positive u hu
  have hupper : t < (geometry.room sign p).upper u := by
    linarith only [hts, horder.2.2, hsidePos]
  have hphase := signed_scale_im_ge_half_norm_of_ge_good geometry hu
    (⟨ht, hupper⟩ : t ∈ Ico ((geometry.room sign p).good u)
      ((geometry.room sign p).upper u))
    (lt_of_le_of_lt herror (by norm_num)) hrate
  have hZim : ‖Z‖ / 2 ≤ lateralSign sign * Z.im := by
    simpa [Z, z] using hphase
  have hcoeff : (64 : ℝ) * (8 * W + 1) ≤ 2 ^ 9 * (|Q.sideWeight| + 1) := by
    have hWle : W ≤ |Q.sideWeight| := (Q.side_weight_bound i).trans (le_abs_self _)
    have h512 : (2 : ℝ) ^ 9 = 512 := by norm_num
    rw [h512]
    linarith only [hWle]
  have hG0 : (64 : ℝ) * (8 * W + 1) * (m + 1) ≤
      2 ^ 9 * (|Q.sideWeight| + 1) * (m + 1) :=
    mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hlater := later_scale_speed_sum_le geometry hzRoom
    (by simpa [hzre, geometry] using herror)
    (W := 8 * W) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hWnn)
    (G0 := 2 ^ 9 * (|Q.sideWeight| + 1) * (m + 1)) hG0
    (fun r hr => by simpa [hzre, path] using hgap r hr) cfun
    (fun r hr => by
      rw [hzre]
      simpa [cfun, hr, path] using (hcv r hr).2.1)
  have hWc : W * ‖∑ r ∈ later, (geometry.determination sign p).scale r z * cfun r‖ ≤
      Λ * ‖Z‖ / 192 := by
    have h8 : 8 * W *
        ‖∑ r ∈ later, (geometry.determination sign p).scale r z * cfun r‖ ≤
        Λ * ‖Z‖ / 24 := by
      simpa [Λ, Z, path, later, hzre] using hlater
    have h8mul : 8 * (W *
        ‖∑ r ∈ later, (geometry.determination sign p).scale r z * cfun r‖) ≤
        8 * (Λ * ‖Z‖ / 192) := by
      calc 8 * (W *
            ‖∑ r ∈ later, (geometry.determination sign p).scale r z * cfun r‖)
          = 8 * W *
              ‖∑ r ∈ later, (geometry.determination sign p).scale r z * cfun r‖ := by ring
        _ ≤ Λ * ‖Z‖ / 24 := h8
        _ = 8 * (Λ * ‖Z‖ / 192) := by ring
    exact le_of_mul_le_mul_left h8mul (by norm_num : (0 : ℝ) < 8)
  have hvSum : ‖∑ r ∈ later, vfun r‖ ≤ (m : ℝ) * B := by
    calc ‖∑ r ∈ later, vfun r‖ ≤ ∑ r ∈ later, ‖vfun r‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ later, B := by
          refine Finset.sum_le_sum ?_
          intro r hr
          have hpr : p < r := (Finset.mem_filter.mp hr).2
          simpa [vfun, hpr] using (hcv r hpr).2.2
      _ = (later.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * B := by
          have hcard : later.card ≤ m := by
            simpa [Fintype.card_fin] using later.card_le_univ
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hBnn
  have hWmB : W * (m : ℝ) * B ≤ Λ * ‖Z‖ / 64 := by
    have hWm : W * (m : ℝ) ≤ (|Q.sideWeight| + 1) * ((m : ℝ) + 1) := by
      have hWle : W ≤ |Q.sideWeight| := (Q.side_weight_bound i).trans (le_abs_self _)
      have hmnn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hside : (0 : ℝ) ≤ |Q.sideWeight| + 1 := add_nonneg (abs_nonneg _) zero_le_one
      have h1 : W * (m : ℝ) ≤ |Q.sideWeight| * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hWle hmnn
      have h2 : |Q.sideWeight| * (m : ℝ) ≤ (|Q.sideWeight| + 1) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)) hmnn
      have h3 : (|Q.sideWeight| + 1) * (m : ℝ) ≤
          (|Q.sideWeight| + 1) * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)) hside
      exact h1.trans (h2.trans h3)
    have hpow : (2 : ℝ) ^ 6 = 64 := by norm_num
    have hcoef : (64 : ℝ) * (|Q.sideWeight| + 1) * ((m : ℝ) + 1) * B ≤
        Real.exp (path.referenceLog p u - 1) * Λ := by
      dsimp only [B, Λ, path]
      simpa [hpow, mul_assoc, mul_left_comm, mul_comm] using hratio
    have h64 : (64 : ℝ) * W * (m : ℝ) * B ≤
        Real.exp (path.referenceLog p u - 1) * Λ := by
      have hmul := mul_le_mul_of_nonneg_right hWm hBnn
      calc (64 : ℝ) * W * (m : ℝ) * B
          = 64 * (W * (m : ℝ) * B) := by ring
        _ ≤ 64 * ((|Q.sideWeight| + 1) * ((m : ℝ) + 1) * B) :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = 64 * (|Q.sideWeight| + 1) * ((m : ℝ) + 1) * B := by ring
        _ ≤ Real.exp (path.referenceLog p u - 1) * Λ := hcoef
    have hcomp : (64 : ℝ) * W * (m : ℝ) * B ≤ ‖Z‖ * Λ :=
      h64.trans (mul_le_mul_of_nonneg_right hZexp hΛnn)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hcomp
  have hSbound : W * ‖S‖ ≤ Λ * ‖Z‖ / 24 := by
    have htri : ‖S‖ ≤
        ‖∑ r ∈ later, (geometry.determination sign p).scale r z * cfun r‖ +
          ‖∑ r ∈ later, vfun r‖ := by
      rw [hSsplit]
      exact norm_add_le _ _
    have hvW : W * ‖∑ r ∈ later, vfun r‖ ≤ W * (m : ℝ) * B := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hvSum hWnn
    calc W * ‖S‖ ≤ W *
          (‖∑ r ∈ later, (geometry.determination sign p).scale r z * cfun r‖ +
            ‖∑ r ∈ later, vfun r‖) := mul_le_mul_of_nonneg_left htri hWnn
      _ = W * ‖∑ r ∈ later, (geometry.determination sign p).scale r z * cfun r‖ +
            W * ‖∑ r ∈ later, vfun r‖ := by ring
      _ ≤ Λ * ‖Z‖ / 192 + W * (m : ℝ) * B := add_le_add hWc hvW
      _ ≤ Λ * ‖Z‖ / 192 + Λ * ‖Z‖ / 64 := add_le_add_right hWmB _
      _ ≤ Λ * ‖Z‖ / 24 := by
          have hfrac : (1 : ℝ) / 192 + 1 / 64 ≤ 1 / 24 := by norm_num
          have hnn : 0 ≤ Λ * ‖Z‖ := mul_nonneg hΛnn (norm_nonneg _)
          have hleft : Λ * ‖Z‖ / 192 + Λ * ‖Z‖ / 64 =
              Λ * ‖Z‖ * (1 / 192 + 1 / 64) := by ring
          have hright : Λ * ‖Z‖ / 24 = Λ * ‖Z‖ * (1 / 24) := by ring
          rw [hleft, hright]
          exact mul_le_mul_of_nonneg_left hfrac hnn
  have hlarge : 64 ≤ Λ * ‖Z‖ := by
    calc (64 : ℝ) = 64 * 1 := by ring
      _ ≤ Λ * ‖Z‖ := mul_le_mul hspeed hZone zero_le_one hΛnn
  have halg := signed_im_dominated_barrier_derivative sign hΛnn hZim hDclose hΦ
    hbiasDeriv hWnn hSbound hlarge
  have hLbAt : HasDerivAt Lb (deriv Lb z) z :=
    (hlogAnalytic z hzU).differentiableAt.hasDerivAt
  have hzeroAt : HasDerivAt (fun _ : ℂ => (0 : ℂ)) 0 z := hasDerivAt_const z 0
  have hlift0 (w : ℂ) : subtractiveLogLift (Lb w) 0 = Lb w := by
    unfold subtractiveLogLift
    rw [show (0 : ℂ) / Complex.exp (Lb w) = 0 by simp, sub_zero, Complex.log_one, add_zero]
  have hmodel := hasDerivAt_scalePowerBarrier_subtractive K hLbAt hzeroAt
    (by linarith [hlogLower z hzU] : (3 : ℝ) ≤ (Lb z).re) (by simp : ‖(0 : ℂ)‖ ≤ 1)
  have hagree : (fun w => scalePowerBarrier (Complex.exp (Lb w) - 0)
        (subtractiveLogLift (Lb w) 0) K) =ᶠ[𝓝 z]
      (fun w => scalePowerBarrier (Rb p w) (Lb w) K) := by
    filter_upwards [ball_mem_nhds z hρ] with w hw
    have hwU : w ∈ U := (ball_subset_closedBall.trans hballU) hw
    rw [hlift0 w, sub_zero, hidentity w hwU]
  have hpower := hmodel.congr_of_eventuallyEq hagree.symm
  have hRb' : deriv (Rb p) z = Complex.exp (Lb z) * deriv Lb z := by
    have hexp : HasDerivAt (fun w => Complex.exp (Lb w))
        (Complex.exp (Lb z) * deriv Lb z) z := hLbAt.cexp
    have hsame : (fun w => Complex.exp (Lb w)) =ᶠ[𝓝 z] Rb p := by
      filter_upwards [ball_mem_nhds z hρ] with w hw
      exact hidentity w ((ball_subset_closedBall.trans hballU) hw)
    exact (hexp.congr_of_eventuallyEq hsame.symm).deriv
  have hΦdef : Φ = 1 - inverseLogPower K (Lb z) +
      (K : ℂ) * inverseLogPower K (Lb z) / Lb z := by
    simp [Φ, powerBarrierDerivativeFactor]
  have hpowEq : (Complex.exp (Lb z) * deriv Lb z - 0) *
        (1 - inverseLogPower K (subtractiveLogLift (Lb z) 0) +
          (K : ℂ) * inverseLogPower K (subtractiveLogLift (Lb z) 0) /
            subtractiveLogLift (Lb z) 0) =
      deriv (Rb p) z * Φ := by
    rw [hlift0 z, sub_zero, ← hRb', ← hΦdef]
  have hbiasAt : HasDerivAt bias (deriv bias z) z :=
    (hbiasAnalytic z hzHalf).differentiableAt.hasDerivAt
  have hRbSplit : deriv (Rb p) z = deriv (corr p) z - deriv bias z := by
    have hfun : Rb p = fun w => corr p w - bias w := by
      funext w
      simp only [Rb, corr, inwardBiasedCoupledRate, ite_true]
    rw [hfun]
    exact ((hcorrAt p le_rfl).sub hbiasAt).deriv
  have hXeq : deriv (Rb p) z * Φ - (W : ℂ) * S = X := by
    have hZD : Z * D = deriv (corr p) z := by
      simp only [D]
      exact mul_div_cancel₀ _ hZne
    have hsub : deriv (Rb p) z = Z * D - deriv bias z := by
      rw [hRbSplit, hZD]
    simp only [X]
    rw [hsub]
  have hRbLater (r : Fin m) (hr : p < r) :
      HasDerivAt (Rb r) (deriv (corr r) z) z := by
    have hEq : Rb r = corr r := by
      ext w
      simp only [Rb, corr, inwardBiasedCoupledRate]
      rw [ite_eq_right (ne_of_gt hr)]
    rw [hEq]
    exact hcorrAt r hr.le
  have hsumAt : HasDerivAt (fun w => ∑ r ∈ later, Rb r w) S z := by
    have hsum := HasDerivAt.fun_sum (u := later)
      (fun r hr => hRbLater r (Finset.mem_filter.mp hr).2)
    simpa [S] using hsum
  have hform (w : ℂ) :
      scalePowerBarrier (Rb p w) (Lb w) K - (W : ℂ) * ∑ r ∈ later, Rb r w =
        inwardBiasedCoupledBarrier G i ub bias W K w := by
    unfold inwardBiasedCoupledBarrier scalePowerBarrier
    simp only [Rb, Lb, later, K, W]
    ring
  have hdiffBarrier : HasDerivAt (inwardBiasedCoupledBarrier G i ub bias W K) X z := by
    have hd := (hpower.sub (hsumAt.const_mul (W : ℂ))).congr_deriv (by rw [hpowEq])
    exact (hd.congr_of_eventuallyEq
      (Eventually.of_forall (fun w => (hform w).symm))).congr_deriv hXeq
  refine ⟨X, ?_, halg.1, ?_⟩
  · simpa [z, W, K, geometry] using hasDerivAt_re_atHeight sign u t hdiffBarrier
  · have hsize : ‖X‖ ≤ 2 * Λ * ‖Z‖ := by simpa [X] using halg.2
    calc ‖X‖ ≤ 2 * Λ * ‖Z‖ := hsize
      _ ≤ 2 * Λ * Real.exp (path.referenceLog p u + 1) :=
          mul_le_mul_of_nonneg_left hZup (mul_nonneg (by norm_num) hΛnn)
      _ = 2 * Real.exp (path.referenceLog p u + 1) * path.rate p u := by
          simp [Λ, path]
          ring


end Hilbert16.Separation
