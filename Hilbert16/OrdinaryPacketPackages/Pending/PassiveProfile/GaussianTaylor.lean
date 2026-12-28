import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
/-! # Gaussian Taylor bounds at scaled imaginary heights -/

noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open Set Filter Metric
open scoped Topology

/-- Real part of the negated square in the centred Gaussian. -/
private lemma re_neg_sq_gauss_scaled (z : ℂ) (a δ : ℝ) :
    (-((δ : ℂ) * (z - (a : ℂ))) ^ 2).re =
      δ ^ 2 * z.im ^ 2 - δ ^ 2 * (z.re - a) ^ 2 := by
  have hsub_re : (z - (a : ℂ)).re = z.re - a := by simp
  have hsub_im : (z - (a : ℂ)).im = z.im := by simp
  have h1 : ((δ : ℂ) * (z - (a : ℂ))).re = δ * (z.re - a) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hsub_re, hsub_im]
    ring
  have h2 : ((δ : ℂ) * (z - (a : ℂ))).im = δ * z.im := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hsub_re, hsub_im]
    ring
  rw [pow_two, Complex.neg_re, Complex.mul_re, h1, h2]
  ring

/-- The centred Gaussian has norm at most `3` when `|δ * Im z| ≤ 1`. -/
private lemma norm_gauss_le_three_of_scaled_im {δ : ℝ} {z : ℂ} {a : ℝ}
    (him : |δ * z.im| ≤ 1) :
    ‖Complex.exp (-((δ : ℂ) * (z - (a : ℂ))) ^ 2)‖ ≤ 3 := by
  rw [Complex.norm_exp, re_neg_sq_gauss_scaled]
  have hsq : δ ^ 2 * z.im ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg (δ * z.im)) him 2
    have h' : (δ * z.im) ^ 2 ≤ 1 := by simpa [sq_abs] using h
    calc δ ^ 2 * z.im ^ 2 = (δ * z.im) ^ 2 := by ring
      _ ≤ 1 := h'
  have hre : δ ^ 2 * z.im ^ 2 - δ ^ 2 * (z.re - a) ^ 2 ≤ 1 := by
    have hnn : 0 ≤ δ ^ 2 * (z.re - a) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hexp : Real.exp 1 ≤ 3 := by
    have h := Real.exp_one_lt_d9
    norm_num at h
    linarith
  calc Real.exp (δ ^ 2 * z.im ^ 2 - δ ^ 2 * (z.re - a) ^ 2)
      ≤ Real.exp 1 := Real.exp_le_exp.2 hre
    _ ≤ 3 := hexp

/-- Cauchy bound `n ! * 3` for the centred Gaussian at a point whose unit circle
stays inside the scaled strip `|δ * Im| ≤ 1`. -/
private lemma norm_iteratedDeriv_scaled_gauss_le {δ : ℝ} (hδ0 : 0 ≤ δ) {a : ℝ} {z : ℂ}
    (hz : δ * |z.im| + δ ≤ 1) (n : ℕ) :
    ‖iteratedDeriv n (fun w : ℂ => Complex.exp (-((δ : ℂ) * (w - (a : ℂ))) ^ 2)) z‖ ≤
      (n.factorial : ℝ) * 3 := by
  have hdiff : Differentiable ℂ (fun w : ℂ => Complex.exp (-((δ : ℂ) * (w - (a : ℂ))) ^ 2)) := by
    fun_prop
  have hC : ∀ w ∈ sphere z 1, ‖Complex.exp (-((δ : ℂ) * (w - (a : ℂ))) ^ 2)‖ ≤ 3 := by
    intro w hw
    have hwz : ‖w - z‖ = 1 := by
      rw [← dist_eq_norm]
      exact mem_sphere.1 hw
    have hdist : |w.im - z.im| ≤ 1 := by
      have h := Complex.abs_im_le_norm (w - z)
      rw [hwz, Complex.sub_im] at h
      exact h
    have him : |w.im| ≤ |z.im| + 1 := by
      have hsum : z.im + (w.im - z.im) = w.im := by ring
      calc |w.im| = |z.im + (w.im - z.im)| := by rw [hsum]
        _ ≤ |z.im| + |w.im - z.im| := abs_add_le _ _
        _ ≤ |z.im| + 1 := by linarith
    have hdim : |δ * w.im| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hδ0]
      calc δ * |w.im| ≤ δ * (|z.im| + 1) := mul_le_mul_of_nonneg_left him hδ0
        _ = δ * |z.im| + δ := by ring
        _ ≤ 1 := hz
    exact norm_gauss_le_three_of_scaled_im (a := a) hdim
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1)
    (C := 3) n one_pos hdiff.diffContOnCl hC
  simpa using h

/- Follow gauss_taylor_comparison and norm_iteratedDeriv_gauss_le, replacing
absolute height at most one by delta * abs(v) at most one half. On a unit
Cauchy circle over the vertical segment, delta * abs(im) is at most one
because delta is at most one half, hence the Gaussian norm is at most 3.
Cauchy gives n! * 3; apply the existing holomorphic Taylor comparison. -/
/-- A small scaled vertical segment has a Taylor-error constant independent
of its center, its height and the positive scale.
Source: 04-calculus.tex:745–754,780–784. -/
theorem gaussian_taylor_of_scaled_height (delta center : ℝ)
    (hdelta : 0 < delta) (hsmall : delta ≤ 1 / 2) (M : ℕ) (u v : ℝ)
    (hheight : delta * |v| ≤ 1 / 2) :
    ‖Complex.exp (-((delta : ℂ) *
        (((u : ℂ) + Complex.I * (v : ℂ)) - (center : ℂ))) ^ 2) -
      realTaylor M (fun w : ℝ =>
        ((Real.exp (-(delta * (w - center)) ^ 2) : ℝ) : ℂ)) u v‖ ≤
      ((M + 1).factorial : ℝ) * 3 * |v| ^ (M + 1) := by
  have hdiff : Differentiable ℂ
      (fun z : ℂ => Complex.exp (-((delta : ℂ) * (z - (center : ℂ))) ^ 2)) := by
    fun_prop
  have href : (fun w : ℝ => ((Real.exp (-(delta * (w - center)) ^ 2) : ℝ) : ℂ)) =ᶠ[𝓝 u]
      fun w : ℝ => Complex.exp (-((delta : ℂ) * ((w : ℂ) - (center : ℂ))) ^ 2) := by
    refine Filter.Eventually.of_forall (fun w => ?_)
    show ((Real.exp (-(delta * (w - center)) ^ 2) : ℝ) : ℂ) =
      Complex.exp (-((delta : ℂ) * ((w : ℂ) - (center : ℂ))) ^ 2)
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hseg : ∀ t ∈ uIcc 0 v, (u : ℂ) + Complex.I * (t : ℂ) ∈ (univ : Set ℂ) :=
    fun _ _ => mem_univ _
  have hM : ∀ t ∈ uIcc 0 v,
      ‖iteratedDeriv (M + 1)
        (fun z : ℂ => Complex.exp (-((delta : ℂ) * (z - (center : ℂ))) ^ 2))
        ((u : ℂ) + Complex.I * (t : ℂ))‖ ≤ ((M + 1).factorial : ℝ) * 3 := by
    intro t ht
    have ht1 : |t| ≤ |v| := by
      rcases le_total 0 v with hv | hv
      · rw [uIcc_of_le hv] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hv]
        exact ht.2
      · rw [uIcc_of_ge hv] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hv]
        linarith [ht.1]
    have him : |((u : ℂ) + Complex.I * (t : ℂ)).im| = |t| := by simp
    have hz : delta * |((u : ℂ) + Complex.I * (t : ℂ)).im| + delta ≤ 1 := by
      rw [him]
      have h1 : delta * |t| ≤ delta * |v| := mul_le_mul_of_nonneg_left ht1 hdelta.le
      linarith [h1, hheight, hsmall]
    exact norm_iteratedDeriv_scaled_gauss_le (a := center) hdelta.le hz (M + 1)
  have hcomp := holomorphic_taylor_comparison
    (g := fun z : ℂ => Complex.exp (-((delta : ℂ) * (z - (center : ℂ))) ^ 2))
    isOpen_univ hdiff.differentiableOn href M hseg hM 0 (Nat.zero_le _)
  have e1 : ∀ (f : ℝ → ℂ) (x : ℝ), realJet 0 f x = f x := fun _ _ => rfl
  rw [e1, e1, Nat.sub_zero] at hcomp
  exact hcomp

end Hilbert16.OrdinaryPacketPackages
