import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.GaussianTaylor
/-! # Common scalar controls for narrow Gaussian domains -/

noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open Set Filter Metric
open scoped Topology

open private seedJet_bounds_aimed
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests

private theorem re_neg_sq_scaled (z : ℂ) (a δ : ℝ) :
    (-((δ : ℂ) * (z - a)) ^ 2).re =
      δ ^ 2 * z.im ^ 2 - δ ^ 2 * (z.re - a) ^ 2 := by
  have h1 : ((δ : ℂ) * (z - a)).re = δ * (z.re - a) := by
    rw [Complex.mul_re]; simp
  have h2 : ((δ : ℂ) * (z - a)).im = δ * z.im := by
    rw [Complex.mul_im]; simp
  rw [sq, Complex.neg_re, Complex.mul_re, h1, h2]
  ring

/-- A unit circle about a point of scaled imaginary part at most one half stays
where a Gaussian of rate at most one half has norm at most three, so Cauchy's
estimate bounds every derivative by `n ! * 3`. -/
private theorem norm_iteratedDeriv_scaledGauss_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    {a : ℝ} {z : ℂ} (hz : |δ * z.im| ≤ 1 / 2) (n : ℕ) :
    ‖iteratedDeriv n (fun w : ℂ => Complex.exp (-((δ : ℂ) * (w - a)) ^ 2)) z‖ ≤
      (n.factorial : ℝ) * 3 := by
  have hdiff : Differentiable ℂ (fun w : ℂ => Complex.exp (-((δ : ℂ) * (w - a)) ^ 2)) := by
    fun_prop
  have hC : ∀ w ∈ sphere z 1, ‖Complex.exp (-((δ : ℂ) * (w - a)) ^ 2)‖ ≤ 3 := by
    intro w hw
    have hwz : ‖w - z‖ = 1 := by
      rw [← dist_eq_norm]
      exact mem_sphere.1 hw
    have hdist : |w.im - z.im| ≤ 1 := by
      have h := Complex.abs_im_le_norm (w - z)
      rw [hwz, Complex.sub_im] at h
      exact h
    have hscale : |δ * w.im| ≤ 1 := by
      have htri : |δ * w.im| ≤ |δ * z.im| + |δ| * |w.im - z.im| := by
        calc
          |δ * w.im| = |δ * z.im + δ * (w.im - z.im)| := by
            congr 1
            ring
          _ ≤ |δ * z.im| + |δ * (w.im - z.im)| := abs_add_le _ _
          _ = |δ * z.im| + |δ| * |w.im - z.im| := by simp only [abs_mul]
      rw [abs_of_pos hδ0] at htri
      nlinarith [hz, hdist, hδ]
    rw [Complex.norm_exp, re_neg_sq_scaled w a δ]
    have hsq : (δ * w.im) ^ 2 ≤ 1 := by
      obtain ⟨hx1, hx2⟩ := abs_le.mp hscale
      nlinarith
    have hre : δ ^ 2 * w.im ^ 2 - δ ^ 2 * (w.re - a) ^ 2 ≤ 1 := by
      calc
        δ ^ 2 * w.im ^ 2 - δ ^ 2 * (w.re - a) ^ 2 ≤ δ ^ 2 * w.im ^ 2 := by
          nlinarith [sq_nonneg (δ * (w.re - a))]
        _ = (δ * w.im) ^ 2 := by ring
        _ ≤ 1 := hsq
    calc
      Real.exp (δ ^ 2 * w.im ^ 2 - δ ^ 2 * (w.re - a) ^ 2) ≤ Real.exp 1 :=
        Real.exp_le_exp.2 hre
      _ ≤ 3 := by
        have hexp1 := Real.exp_one_lt_d9
        norm_num at hexp1
        linarith
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1)
    (C := 3) n one_pos hdiff.diffContOnCl hC
  simpa using h

/-- Taylor comparison of a centred Gaussian along a vertical segment whose scaled
height is at most one half. The constant depends only on the order. -/
private theorem gaussian_taylor_scaled_height (delta center : ℝ)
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
  have hseg : ∀ t ∈ Set.uIcc 0 v,
      (u : ℂ) + Complex.I * (t : ℂ) ∈ (Set.univ : Set ℂ) :=
    fun _ _ => Set.mem_univ _
  have hM : ∀ t ∈ Set.uIcc 0 v,
      ‖iteratedDeriv (M + 1)
          (fun z : ℂ => Complex.exp (-((delta : ℂ) * (z - (center : ℂ))) ^ 2))
          ((u : ℂ) + Complex.I * (t : ℂ))‖ ≤
        ((M + 1).factorial : ℝ) * 3 := by
    intro t ht
    have ht_abs : |t| ≤ |v| := by
      rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv0 : 0 ≤ v := h1.trans h2
        rw [abs_of_nonneg h1, abs_of_nonneg hv0]
        exact h2
      · have hv0 : v ≤ 0 := h1.trans h2
        rw [abs_of_nonpos h2, abs_of_nonpos hv0]
        linarith
    have him : |delta * ((u : ℂ) + Complex.I * (t : ℂ)).im| ≤ 1 / 2 := by
      have himt : ((u : ℂ) + Complex.I * (t : ℂ)).im = t := by simp
      rw [himt]
      calc
        |delta * t| = delta * |t| := by rw [abs_mul, abs_of_nonneg hdelta.le]
        _ ≤ delta * |v| := mul_le_mul_of_nonneg_left ht_abs hdelta.le
        _ ≤ 1 / 2 := hheight
    exact norm_iteratedDeriv_scaledGauss_le hdelta hsmall him (M + 1)
  have hcomp := Hilbert16.OneRateLayers.PathSupply.holomorphic_taylor_comparison
    (g := fun z : ℂ => Complex.exp (-((delta : ℂ) * (z - (center : ℂ))) ^ 2))
    isOpen_univ hdiff.differentiableOn href M hseg hM 0 (Nat.zero_le _)
  have e1 : ∀ (f : ℝ → ℂ) (x : ℝ), realJet 0 f x = f x := fun _ _ => rfl
  rw [e1, e1, Nat.sub_zero] at hcomp
  exact hcomp

/- For each M, use seedJet_bounds_aimed with rho=1/4, K=1, y0=0,
y=1; its constants and modulus precede the member and the real point.
Combine its real controls with gaussian_taylor_of_scaled_height using
max of the two positive bounds. Rewrite the exact value and reference;
domain membership gives the scaled height, with no real forward guard. -/
/-- A Gaussian family has all finite controls on its actual scaled domains.
Source: 04-calculus.tex:46–82,745–784. -/
theorem gaussian_fullRealControls_of_scaled_domain {ι : Type} {N : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N) (delta center : ι → ℝ)
    (hpositive : ∀ i, 0 < delta i)
    (hcenter : ∀ i, delta i ≤ (1 / 4) / (1 + |center i|))
    (hsmall : ∀ i, delta i ≤ 1 / 2)
    (hheight : ∀ i (z : ℂ), z ∈ (scalar i).domain → delta i * |z.im| ≤ 1 / 2)
    (hvalue : ∀ i (z : ℂ), (scalar i).value z 0 =
      Complex.exp (-((delta i : ℂ) * (z - (center i : ℂ))) ^ 2))
    (hreference : ∀ i (u : ℝ), (scalar i).real_reference u 0 =
      Real.exp (-(delta i * (u - center i)) ^ 2)) :
    ScalarFullRealControls scalar := by
  intro M
  have hρ : (0 : ℝ) < (1 : ℝ) / 4 := by norm_num
  obtain ⟨μ, jetBound, hjetBound, hjets⟩ :=
    seedJet_bounds_aimed ((1 : ℝ) / 4) (1 : ℝ) hρ M
  have hseedFun : ∀ i,
      (fun v : ℝ => ((scalar i).real_reference v 0 : ℂ)) =
        fun v : ℝ =>
          ((0 + 1 * Real.exp (-(delta i * (v - center i)) ^ 2) : ℝ) : ℂ) := by
    intro i
    funext v
    have hexp : Real.exp (-(delta i * (v - center i)) ^ 2) =
        0 + 1 * Real.exp (-(delta i * (v - center i)) ^ 2) := by ring
    rw [hreference i v]
    exact congrArg Complex.ofReal hexp
  have hrealFun : ∀ i,
      (fun v : ℝ => ((scalar i).real_reference v 0 : ℂ)) =
        fun v : ℝ =>
          ((Real.exp (-(delta i * (v - center i)) ^ 2) : ℝ) : ℂ) := by
    intro i
    funext v
    exact congrArg Complex.ofReal (hreference i v)
  exact ⟨{
    constant := max jetBound (((M + 1).factorial : ℝ) * 3)
    constant_positive := lt_max_of_lt_left hjetBound
    smallJets := μ
    real_jet_bound := by
      intro i a ha u _hu
      have hbound := hjets (0 : ℝ) (1 : ℝ) (center i) (delta i) (hpositive i) (hcenter i)
        (by norm_num) (by norm_num) a u ha
      rw [hseedFun i]
      exact hbound.1.trans (le_max_left _ _)
    positive_jet_small := by
      intro i a ha0 ha u _hu
      have hbound := hjets (0 : ℝ) (1 : ℝ) (center i) (delta i) (hpositive i) (hcenter i)
        (by norm_num) (by norm_num) a u ha
      rw [hseedFun i]
      exact hbound.2 ha0
    comparison := by
      intro i u v hz
      have hheight' : delta i * |v| ≤ 1 / 2 := by
        have him : ((u : ℂ) + Complex.I * v).im = v := by simp
        rw [← him]
        exact hheight i ((u : ℂ) + Complex.I * v) hz
      have hcmp := gaussian_taylor_scaled_height (delta i) (center i) (hpositive i)
        (hsmall i) M u v hheight'
      rw [hvalue i ((u : ℂ) + Complex.I * v), hrealFun i]
      exact hcmp.trans (mul_le_mul_of_nonneg_right
        (le_max_right jetBound (((M + 1).factorial : ℝ) * 3))
        (pow_nonneg (abs_nonneg v) (M + 1)))
  }⟩

end Hilbert16.OrdinaryPacketPackages
