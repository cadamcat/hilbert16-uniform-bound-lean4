import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.TowerCompare
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CapJets
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxInduction
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Tail
/-!
# Uniform constants and elementary error bounds

Finitely many monotone tail bounds have common constants; polylogarithmic
factors are absorbed into `e^(-u/2)` once the logarithms exceed `e^u`.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

theorem bound_mono {K K' f : ℝ} {P P' : ℕ} (hf : 1 ≤ f) (hK : K ≤ K') (hK' : 0 ≤ K')
    (hP : P ≤ P') : K * f * plog P f ≤ K' * f * plog P' f := by
  have h1 := plog_nonneg hf P
  have h2 := plog_mono_pow hf hP
  calc K * f * plog P f ≤ K' * f * plog P f :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by linarith)) h1
    _ ≤ K' * f * plog P' f := mul_le_mul_of_nonneg_left h2 (by nlinarith)

theorem Tail.uniform {ι : Type*} [Fintype ι] {s : ℕ → ℝ} {p : ι → ℝ → ℕ → ℕ → ℝ → Prop}
    (hmono : ∀ i K K' P P' q u, K ≤ K' → 0 ≤ K' → P ≤ P' → p i K P q u → p i K' P' q u)
    (h : ∀ i, ∃ K : ℝ, ∃ P : ℕ, Tail s (p i K P)) :
    ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ Tail s (fun q u => ∀ i, p i K P q u) := by
  classical
  choose K P hK using h
  have hK0 : 0 ≤ ∑ i, |K i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ i, |K i|, ∑ i, P i, hK0, (Tail.all hK).mono fun q u _ hq i =>
    hmono i _ _ _ _ q u ?_ hK0 ?_ (hq i)⟩
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · exact Finset.single_le_sum (f := P) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem exists_poly_exp_half (P : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ y, 0 ≤ y → (1 + y) ^ P ≤ D * Real.exp (y / 2) := by
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (eventually_poly_le_exp 1 P)
  refine ⟨2 ^ P + (1 + 2 * |y₀|) ^ P, ?_, fun y hy => ?_⟩
  · have : 1 ≤ (2 : ℝ) ^ P := one_le_pow₀ (by norm_num)
    have : 0 ≤ (1 + 2 * |y₀|) ^ P := by positivity
    linarith
  · have he := Real.one_le_exp (show 0 ≤ y / 2 by linarith)
    rcases le_total y₀ (y / 2) with h | h
    · have h1 := hy₀ (y / 2) h
      rw [one_mul] at h1
      have h2 : (1 + y) ^ P ≤ 2 ^ P * (1 + y / 2) ^ P := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) P
      have h3 : 2 ^ P * (1 + y / 2) ^ P ≤ 2 ^ P * Real.exp (y / 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have : 0 ≤ (1 + 2 * |y₀|) ^ P * Real.exp (y / 2) := by positivity
      nlinarith
    · have h1 : (1 + y) ^ P ≤ (1 + 2 * |y₀|) ^ P :=
        pow_le_pow_left₀ (by linarith) (by linarith [le_abs_self y₀]) P
      have h2 : (1 + 2 * |y₀|) ^ P ≤ (1 + 2 * |y₀|) ^ P * Real.exp (y / 2) :=
        le_mul_of_one_le_right (by positivity) he
      have : 0 ≤ (2 : ℝ) ^ P * Real.exp (y / 2) := by positivity
      nlinarith

theorem plog_le_mul_exp {P : ℕ} {D f u : ℝ}
    (hD : ∀ y, 0 ≤ y → (1 + y) ^ P ≤ D * Real.exp (y / 2)) (hf : 1 ≤ f) (hu : Real.exp u ≤ f) :
    plog P f ≤ D * Real.exp (-(u / 2)) * f := by
  have hf0 : 0 < f := by linarith
  have hl := Real.log_nonneg hf
  have h1 := hD (Real.log f) hl
  have hD0 : 0 ≤ D := by
    have := hD 0 le_rfl
    simp at this
    linarith
  have hlu : u ≤ Real.log f := by
    rw [← Real.log_exp u]; exact Real.log_le_log (Real.exp_pos _) hu
  have h2 : Real.exp (Real.log f / 2) ≤ Real.exp (-(u / 2)) * f := by
    rw [show Real.exp (Real.log f / 2) = Real.exp (-(Real.log f / 2)) * Real.exp (Real.log f) by
      rw [← Real.exp_add]; ring_nf, Real.exp_log hf0]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hf0.le
  calc plog P f = (1 + Real.log f) ^ P := rfl
    _ ≤ D * Real.exp (Real.log f / 2) := h1
    _ ≤ D * (Real.exp (-(u / 2)) * f) := mul_le_mul_of_nonneg_left h2 hD0
    _ = D * Real.exp (-(u / 2)) * f := by ring

/-- A modulus `E e^(-g(u)/2)` for `g → ∞`. -/
def expModulus (E : ℝ) (hE : 0 ≤ E) (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    VanishingModulus where
  value u := E * Real.exp (-(g u / 2))
  nonnegative u := mul_nonneg hE (Real.exp_pos _).le
  tends_zero := by
    have h1 : Tendsto (fun u => Real.exp (-(g u / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hg.atTop_div_const two_pos))
    simpa using h1.const_mul E

theorem tendsto_of_deriv_ge {g : ℝ → ℝ} (hg : Differentiable ℝ g) {s c : ℝ} (hc : 0 < c)
    (h : ∀ u, s < u → c ≤ deriv g u) : Tendsto g atTop atTop := by
  have hmono := (convex_Ioi s).mul_sub_le_image_sub_of_le_deriv hg.continuous.continuousOn
    hg.differentiableOn (fun x hx => h x (by rwa [interior_Ioi] at hx))
  have hlin : Tendsto (fun u => g (s + 1) + c * (u + -(s + 1))) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop hc)
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop (s + 1)).mono fun u hu => ?_) hlin
  have := hmono (s + 1) (show s < s + 1 by linarith) u (show s < u by linarith) hu
  linarith

/-- The pointwise error arithmetic at a node. -/
theorem arith_node {K D W f Λ w e p : ℝ} (hK : 0 ≤ K) (hf : 1 ≤ f) (hΛ : f / 2 ≤ Λ)
    (hW : 0 ≤ W) (hwΛ : |w| * Λ ≤ W) (hp0 : 0 ≤ p) (hp : p ≤ D * e * f) :
    K * f * p * w ^ 2 ≤ 4 * K * D * e * W ^ 2 ∧ K * f * p * |w| ≤ 4 * K * D * e * W * Λ ∧
      K * f * p ≤ 4 * K * D * e * Λ ^ 2 := by
  have hf0 : 0 < f := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hDe : 0 ≤ D * e := by
    by_contra hc
    push Not at hc
    have : D * e * f < 0 := mul_neg_of_neg_of_pos hc hf0
    linarith
  set A := K * (D * e) with hA
  have hA0 : 0 ≤ A := mul_nonneg hK hDe
  have hM : K * f * p ≤ A * f ^ 2 := by
    calc K * f * p ≤ K * f * (D * e * f) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = A * f ^ 2 := by rw [hA]; ring
  have hf2 : f ^ 2 ≤ 4 * Λ ^ 2 := by nlinarith
  have hfw : f * |w| ≤ 2 * W := by nlinarith [abs_nonneg w]
  have hfw2 : f ^ 2 * w ^ 2 ≤ 4 * W ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hfw 2
    rw [mul_pow, sq_abs] at this; nlinarith
  have hw0 := abs_nonneg w
  refine ⟨?_, ?_, ?_⟩
  · calc K * f * p * w ^ 2 ≤ A * f ^ 2 * w ^ 2 := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = A * (f ^ 2 * w ^ 2) := by ring
      _ ≤ A * (4 * W ^ 2) := mul_le_mul_of_nonneg_left hfw2 hA0
      _ = 4 * K * D * e * W ^ 2 := by rw [hA]; ring
  · have h1 : f ^ 2 * |w| ≤ 4 * Λ * W := by
      have : f ^ 2 * |w| ≤ 4 * Λ ^ 2 * |w| := mul_le_mul_of_nonneg_right hf2 hw0
      nlinarith
    calc K * f * p * |w| ≤ A * f ^ 2 * |w| := mul_le_mul_of_nonneg_right hM hw0
      _ = A * (f ^ 2 * |w|) := by ring
      _ ≤ A * (4 * Λ * W) := mul_le_mul_of_nonneg_left h1 hA0
      _ = 4 * K * D * e * W * Λ := by rw [hA]; ring
  · calc K * f * p ≤ A * f ^ 2 := hM
      _ ≤ A * (4 * Λ ^ 2) := mul_le_mul_of_nonneg_left hf2 hA0
      _ = 4 * K * D * e * Λ ^ 2 := by rw [hA]; ring

/-- The pointwise error arithmetic for a gap. -/
theorem arith_gap {K D W fi Λ g dg w e p : ℝ} (hK : 0 ≤ K) (hg : 1 ≤ g) (hΛ : fi / 2 ≤ Λ)
    (hfi : 0 ≤ fi) (hwΛ : |w| * Λ ≤ W) (hdg : g / 2 ≤ dg) (hp0 : 0 ≤ p) (hp : p ≤ D * e * fi)
    (hDe : 0 ≤ D * e) :
    K * g * p * w ^ 2 ≤ 4 * K * W * D * e * |w| * dg := by
  have hw0 := abs_nonneg w
  have hfw : fi * |w| ≤ 2 * W := by nlinarith
  have hKg : 0 ≤ K * g := mul_nonneg hK (by linarith)
  have hKgD : 0 ≤ K * g * (D * e) := mul_nonneg hKg hDe
  have h1 : K * g * p * |w| ≤ K * g * (D * e) * (2 * W) := by
    calc K * g * p * |w| ≤ K * g * (D * e * fi) * |w| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hKg) hw0
      _ = K * g * (D * e) * (fi * |w|) := by ring
      _ ≤ K * g * (D * e) * (2 * W) := mul_le_mul_of_nonneg_left hfw hKgD
  have h2 : K * g * (D * e) * (2 * W) ≤ 4 * K * W * D * e * dg := by
    have hW : 0 ≤ W := le_trans (mul_nonneg hw0 (by linarith)) hwΛ
    have : K * (D * e) * (2 * W) * g ≤ K * (D * e) * (2 * W) * (2 * dg) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg hK hDe) (by linarith))
    nlinarith
  calc K * g * p * w ^ 2 = K * g * p * |w| * |w| := by rw [← sq_abs]; ring
    _ ≤ 4 * K * W * D * e * dg * |w| := mul_le_mul_of_nonneg_right (h1.trans h2) hw0
    _ = 4 * K * W * D * e * |w| * dg := by ring

/-- Real directional derivatives of the imaginary part along `I`. -/
theorem fderiv_im_I {L : ℂ → ℂ} {z : ℂ} (hL : DifferentiableAt ℝ L z) :
    fderiv ℝ (fun w => (L w).im) z Complex.I =
      (deriv (fun t : ℝ => L ((z.re : ℂ) + Complex.I * t)) z.im).im := by
  have h1 : HasFDerivAt (fun w => (L w).im) (Complex.imCLM.comp (fderiv ℝ L z)) z :=
    Complex.imCLM.hasFDerivAt.comp z hL.hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ => (z.re : ℂ) + Complex.I * t) Complex.I z.im := by
    have := ((hasDerivAt_id z.im).ofReal_comp).const_mul Complex.I
    simpa using this.const_add (z.re : ℂ)
  have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm]; exact Complex.re_add_im z
  have h2 : HasDerivAt (fun t : ℝ => L ((z.re : ℂ) + Complex.I * t)) (fderiv ℝ L z Complex.I)
      z.im := by
    have hL' : HasFDerivAt L (fderiv ℝ L z) ((z.re : ℂ) + Complex.I * (z.im : ℂ)) := by
      rw [hz]; exact hL.hasFDerivAt
    exact hL'.comp_hasDerivAt z.im hγ
  rw [h1.fderiv, h2.deriv]
  rfl

/-- Real directional derivatives of the real part along `I`. -/
theorem fderiv_re_I {L : ℂ → ℂ} {z : ℂ} (hL : DifferentiableAt ℝ L z) :
    fderiv ℝ (fun w => (L w).re) z Complex.I =
      (deriv (fun t : ℝ => L ((z.re : ℂ) + Complex.I * t)) z.im).re := by
  have h1 : HasFDerivAt (fun w => (L w).re) (Complex.reCLM.comp (fderiv ℝ L z)) z :=
    Complex.reCLM.hasFDerivAt.comp z hL.hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ => (z.re : ℂ) + Complex.I * t) Complex.I z.im := by
    have := ((hasDerivAt_id z.im).ofReal_comp).const_mul Complex.I
    simpa using this.const_add (z.re : ℂ)
  have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm]; exact Complex.re_add_im z
  have h2 : HasDerivAt (fun t : ℝ => L ((z.re : ℂ) + Complex.I * t)) (fderiv ℝ L z Complex.I)
      z.im := by
    have hL' : HasFDerivAt L (fderiv ℝ L z) ((z.re : ℂ) + Complex.I * (z.im : ℂ)) := by
      rw [hz]; exact hL.hasFDerivAt
    exact hL'.comp_hasDerivAt z.im hγ
  rw [h1.fderiv, h2.deriv]
  rfl

theorem log_two_ge_half : 1 / 2 ≤ Real.log 2 := by
  have := exp_half_le_two
  rw [← Real.log_exp (1 / 2)]
  exact Real.log_le_log (Real.exp_pos _) this


end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
