import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Separation.SideWidth
import Hilbert16.Separation.ProxyRemainder
import Hilbert16.Separation.RateTransport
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

end Hilbert16.Separation
