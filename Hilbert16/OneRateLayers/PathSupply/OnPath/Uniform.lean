import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.TowerCompare
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxCapped
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxInduction
import Hilbert16.OneRateLayers.PathSupply.OnPath.Tail
/-!
# Uniform constants and elementary error bounds

Finitely many monotone tail bounds have common constants; polylogarithmic
factors are absorbed into `e^(-u/2)` once the logarithms exceed `e^u`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply.OnPath

open Hilbert16.FlagPaths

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

/-- The bound behind the free-input jets. -/
theorem free_arith {K D f : ℝ} {P S : ℕ} (hK : 0 ≤ K) (hD1 : 1 ≤ D)
    (hD : ∀ y, 0 ≤ y → (1 + y) ^ (P + 1) ≤ D * Real.exp (y / 2)) (hf : 1 ≤ f) :
    Real.exp (f + 1) * ((S.factorial : ℝ) * 4 ^ S * (1 + K * f * plog P f) ^ S) ≤
      Real.exp ((Real.log (Real.exp 1 * ((S.factorial : ℝ) * 4 ^ S * ((1 + K) ^ S * D ^ S))) +
        1 + S / 2) * f) := by
  set Q := Real.exp 1 * ((S.factorial : ℝ) * 4 ^ S * ((1 + K) ^ S * D ^ S)) with hQ
  have a1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have a2 : (1 : ℝ) ≤ S.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero S)
  have a3 : (1 : ℝ) ≤ 4 ^ S := one_le_pow₀ (by norm_num)
  have a4 : (1 : ℝ) ≤ (1 + K) ^ S := one_le_pow₀ (by linarith)
  have a5 : 1 ≤ D ^ S := one_le_pow₀ hD1
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le a1
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a2 a3)
      (one_le_mul_of_one_le_of_one_le a4 a5))
  have hQ0 : 0 < Q := by linarith
  have hlQ := Real.log_nonneg hQ1
  have he := Real.exp_pos (f / 2)
  have he1 : 1 ≤ Real.exp (f / 2) := Real.one_le_exp (by linarith)
  have hM : 1 + K * f * plog P f ≤ (1 + K) * D * Real.exp (f / 2) := by
    have h1 := mul_plog_le hf P
    have h2 := hD f (by linarith)
    have h3 : K * f * plog P f ≤ K * (D * Real.exp (f / 2)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h1.trans h2) hK
    have h4 : 1 ≤ D * Real.exp (f / 2) := by nlinarith
    nlinarith
  have hM0 : 0 ≤ 1 + K * f * plog P f := by
    have := plog_nonneg hf P; have : 0 ≤ K * f := by nlinarith
    nlinarith
  have hpow : (1 + K * f * plog P f) ^ S ≤ (1 + K) ^ S * D ^ S * Real.exp (S * (f / 2)) := by
    calc (1 + K * f * plog P f) ^ S ≤ ((1 + K) * D * Real.exp (f / 2)) ^ S :=
          pow_le_pow_left₀ hM0 hM S
      _ = (1 + K) ^ S * D ^ S * Real.exp (S * (f / 2)) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
  have hQf : Q ≤ Real.exp (Real.log Q * f) := by
    calc Q = Real.exp (Real.log Q) := (Real.exp_log hQ0).symm
      _ ≤ Real.exp (Real.log Q * f) := Real.exp_le_exp.2 (by nlinarith)
  have hS0 : 0 ≤ (S.factorial : ℝ) * 4 ^ S := by positivity
  calc Real.exp (f + 1) * ((S.factorial : ℝ) * 4 ^ S * (1 + K * f * plog P f) ^ S)
      ≤ Real.exp (f + 1) * ((S.factorial : ℝ) * 4 ^ S *
          ((1 + K) ^ S * D ^ S * Real.exp (S * (f / 2)))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hpow hS0
    _ = Q * (Real.exp f * Real.exp (S * (f / 2))) := by
        rw [hQ, Real.exp_add]; ring
    _ ≤ Real.exp (Real.log Q * f) * (Real.exp f * Real.exp (S * (f / 2))) :=
        mul_le_mul_of_nonneg_right hQf (by positivity)
    _ = Real.exp ((Real.log Q + 1 + S / 2) * f) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-- The logarithmic bound behind the exceptional estimate. -/
theorem exc_arith {Λ K fi fj ent C : ℝ} {P : ℕ} (hK : 0 ≤ K) (hfi : 1 ≤ fi) (hfj : 0 ≤ fj)
    (hΛ : Λ ≤ K * fi * plog P fi) (hΛ0 : 0 ≤ Λ)
    (hlog : Real.log (1 + (fi - fj)) ≤ C * ent + C * fj) (hent : 1 / 2 ≤ ent) (hC : 0 ≤ C)
    (hg : 0 ≤ fi - fj) :
    Real.log (2 + Λ) ≤ (2 * Real.log (2 + K) + (P + 1) * C) * ent + (P + 1) * (C + 1) * fj := by
  set X := (1 + fi) ^ (P + 1) with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by linarith)
  have hΛX : Λ ≤ K * X := by
    have := mul_plog_le hfi P
    calc Λ ≤ K * fi * plog P fi := hΛ
      _ = K * (fi * plog P fi) := by ring
      _ ≤ K * X := mul_le_mul_of_nonneg_left this hK
  have h2 : 2 + Λ ≤ (2 + K) * X := by nlinarith
  have hl1 : Real.log (2 + Λ) ≤ Real.log (2 + K) + (P + 1) * Real.log (1 + fi) := by
    have := Real.log_le_log (by linarith) h2
    rw [Real.log_mul (by linarith) (by linarith), hX, Real.log_pow] at this
    push_cast at this
    linarith
  have hl2 : Real.log (1 + fi) ≤ Real.log (1 + fj) + Real.log (1 + (fi - fj)) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hl3 : Real.log (1 + fj) ≤ fj := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + fj by linarith); linarith
  have hlK : 0 ≤ Real.log (2 + K) := Real.log_nonneg (by linarith)
  have hl4 : Real.log (2 + K) ≤ 2 * Real.log (2 + K) * ent := by nlinarith
  have hP : (0 : ℝ) ≤ P + 1 := by positivity
  have h5 : (P + 1) * Real.log (1 + fi) ≤ (P + 1) * (fj + (C * ent + C * fj)) :=
    mul_le_mul_of_nonneg_left (by linarith) hP
  nlinarith

/-- The polynomial loss behind the exceptional modulus. -/
theorem exc_err {Ce D f u : ℝ} {p : ℕ} (hCe : 0 ≤ Ce)
    (hD : ∀ y, 0 ≤ y → (1 + y) ^ (p + 1) ≤ D * Real.exp (y / 2)) (hf : 0 ≤ f)
    (hu : Real.exp u ≤ f) :
    Ce * f ≤ Ce * D * Real.exp (-(Real.exp u / 2)) * Real.exp f / (1 + f) ^ p := by
  have hpos : 0 < (1 + f) ^ p := by positivity
  have h1 : f * (1 + f) ^ p ≤ (1 + f) ^ (p + 1) := by
    rw [pow_succ]; nlinarith
  have h2 := hD f hf
  have h3 : Real.exp (f / 2) ≤ Real.exp (-(Real.exp u / 2)) * Real.exp f := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hD0 : 0 ≤ D := by
    have := hD 0 le_rfl
    simp at this
    linarith
  have h4 : f * (1 + f) ^ p ≤ D * Real.exp (-(Real.exp u / 2)) * Real.exp f := by
    calc f * (1 + f) ^ p ≤ D * Real.exp (f / 2) := h1.trans h2
      _ ≤ D * (Real.exp (-(Real.exp u / 2)) * Real.exp f) := mul_le_mul_of_nonneg_left h3 hD0
      _ = _ := by ring
  have h5 : f ≤ D * Real.exp (-(Real.exp u / 2)) * Real.exp f / (1 + f) ^ p := by
    rw [le_div_iff₀ hpos]; exact h4
  calc Ce * f ≤ Ce * (D * Real.exp (-(Real.exp u / 2)) * Real.exp f / (1 + f) ^ p) :=
        mul_le_mul_of_nonneg_left h5 hCe
    _ = _ := by ring

end Hilbert16.OneRateLayers.PathSupply.OnPath
