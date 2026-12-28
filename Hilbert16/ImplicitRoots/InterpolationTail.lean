import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationDecay
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.ImplicitRoots.StripTanh
/-!
# Uniform decay of interpolant derivatives far from the anchor

At real points far to the right of the anchor, every positive derivative of
the value bump is at most a constant over the distance, uniformly in the bump
scale `0 < c₀ ≤ c`: Cauchy's estimate on discs of radius
`min (s/2) (π/(8c₀))` balances the slow decay of a broad bump against its
small derivatives. The factors `tanh (c ·)^a` tend to one quadratically, so
the basis functions differ from the bump by a quadratically decaying term.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Complex Set Filter Metric
open scoped Topology Real Nat

theorem norm_cosh_ge_sinh (ξ : ℂ) : Real.sinh ξ.re ^ 2 ≤ ‖cosh ξ‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, normSq_cosh]
  nlinarith [sq_nonneg (Real.cos ξ.im)]

theorem norm_tanh_sub_one_le {ξ : ℂ} (hre : 0 < ξ.re) : ‖tanh ξ - 1‖ ≤ 1 / ξ.re ^ 2 := by
  set x := ξ.re
  have hsx : x ≤ Real.sinh x := Real.self_le_sinh_iff.mpr hre.le
  have hcosh : x ≤ ‖cosh ξ‖ := by
    have h1 := norm_cosh_ge_sinh ξ
    have h2 : x ^ 2 ≤ ‖cosh ξ‖ ^ 2 := le_trans (pow_le_pow_left₀ hre.le hsx 2) h1
    exact (pow_le_pow_iff_left₀ hre.le (norm_nonneg _) (by norm_num)).mp h2
  have hne : cosh ξ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hcosh; linarith
  have hid : tanh ξ - 1 = -exp (-ξ) / cosh ξ := by
    rw [tanh_eq_sinh_div_cosh, ← sinh_sub_cosh]
    field_simp
  rw [hid, norm_div, norm_neg, Complex.norm_exp, neg_re]
  have hexp : Real.exp (-x) ≤ 1 / x := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le hre
    linarith [Real.add_one_le_exp x]
  calc Real.exp (-x) / ‖cosh ξ‖ ≤ (1 / x) / x :=
        div_le_div₀ (by positivity) hexp hre hcosh
    _ = 1 / x ^ 2 := by field_simp

theorem norm_pow_sub_one_le {T : ℂ} (hT : ‖T‖ ≤ 1) : ∀ a : ℕ, ‖T ^ a - 1‖ ≤ a * ‖T - 1‖
  | 0 => by simp
  | a + 1 => by
    have ih := norm_pow_sub_one_le hT a
    have : T ^ (a + 1) - 1 = T * (T ^ a - 1) + (T - 1) := by ring
    rw [this]
    calc ‖T * (T ^ a - 1) + (T - 1)‖ ≤ ‖T‖ * ‖T ^ a - 1‖ + ‖T - 1‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ 1 * (a * ‖T - 1‖) + ‖T - 1‖ := by gcongr
      _ = (a + 1 : ℕ) * ‖T - 1‖ := by push_cast; ring

/-- Tail constant for the value bump. -/
def bumpTail (a : ℕ) (c : ℝ) : ℝ := a ! * 2 ^ (a + 1) + 128 / π ^ 2 + a ! * 4 * (8 / π) ^ a * (1 + c) ^ a

theorem bumpTail_nonneg (a : ℕ) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ bumpTail a c := by
  unfold bumpTail; positivity

theorem re_ge_of_mem_closedBall {s : ℝ} {ρ : ℝ} {ζ : ℂ} (hζ : ζ ∈ closedBall (s : ℂ) ρ) :
    s - ρ ≤ ζ.re := by
  have := Complex.abs_re_le_norm (ζ - s)
  rw [mem_closedBall, dist_eq_norm] at hζ
  have h2 : |ζ.re - s| ≤ ρ := by simpa using this.trans hζ
  linarith [neg_abs_le (ζ.re - s)]

/-- Positive derivatives of the value bump decay like the inverse distance, uniformly in the
bump scale. -/
theorem norm_iteratedDeriv_bumpC_tail {c₀ c : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c) {a : ℕ}
    (ha : a ≠ 0) {s : ℝ} (hs : 1 ≤ s) :
    ‖iteratedDeriv a (bumpC c₀) (s : ℂ)‖ ≤ bumpTail a c / s := by
  have hs0 : 0 < s := by linarith
  set ρ := min (s / 2) (π / (8 * c₀))
  have hρ : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρs : ρ ≤ s / 2 := min_le_left _ _
  have hρc : c₀ * ρ ≤ π / 8 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (s / 2) (π / (8 * c₀))) hc₀.le
    have h8 : c₀ * (π / (8 * c₀)) = π / 8 := by field_simp
    linarith
  set M := min 2 (4 / (c₀ * s) ^ 2)
  have hball : ∀ ζ ∈ closedBall (s : ℂ) ρ, c₀ * |ζ.im| ≤ π / 8 := by
    intro ζ hζ
    have := abs_im_le_of_mem_closedBall hζ
    simp only [ofReal_im, abs_zero, zero_add] at this
    exact le_trans (mul_le_mul_of_nonneg_left this hc₀.le) hρc
  have hC := norm_iteratedDeriv_le_of_closedBall (poleFree_open c₀) (bumpC_analyticOnNhd hc₀.le)
    hρ (M := M) (fun ζ hζ => by
      show c₀ * |ζ.im| < π / 2; linarith [hball ζ hζ, Real.pi_pos]) (fun ζ hζ => by
      apply le_min (norm_bumpC_le hc₀.le (by linarith [hball ζ hζ, Real.pi_pos]))
      have hre : s / 2 ≤ ζ.re := by linarith [re_ge_of_mem_closedBall hζ]
      refine (norm_bumpC_decay hc₀ (by linarith [hball ζ hζ, Real.pi_pos]) (by linarith)).trans ?_
      have h1 : c₀ * s / 2 ≤ c₀ * ζ.re := by nlinarith
      have h2 : 0 < c₀ * s / 2 := by positivity
      calc 1 / (c₀ * ζ.re) ^ 2 ≤ 1 / (c₀ * s / 2) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h2.le h1 2)
        _ = 4 / (c₀ * s) ^ 2 := by field_simp; ring) a
  refine hC.trans ?_
  have hfac : (0 : ℝ) < a ! := by exact_mod_cast Nat.factorial_pos a
  have hc0 : 0 ≤ c := hc₀.le.trans hc
  have hbt := bumpTail_nonneg a hc0
  unfold bumpTail
  by_cases hA : c₀ * s ≤ π / 4
  · have hρeq : ρ = s / 2 := min_eq_left (by
      rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
    rw [hρeq]
    have hM : M ≤ 2 := min_le_left _ _
    have hspow : s ≤ s ^ a := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ a := pow_le_pow_right₀ hs (Nat.one_le_iff_ne_zero.mpr ha)
    calc a ! * M / (s / 2) ^ a ≤ a ! * 2 / (s / 2) ^ a := by gcongr
      _ = a ! * 2 ^ (a + 1) / s ^ a := by rw [div_pow]; field_simp; ring
      _ ≤ a ! * 2 ^ (a + 1) / s := by gcongr
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hs0.le
          have : 0 ≤ (128 : ℝ) / π ^ 2 := by positivity
          have : 0 ≤ (a ! : ℝ) * 4 * (8 / π) ^ a * (1 + c) ^ a := by positivity
          linarith
  · push_neg at hA
    have hρeq : ρ = π / (8 * c₀) := min_eq_right (by
      rw [div_le_iff₀ (by positivity)]
      have := mul_lt_mul_of_pos_left hA (show (0 : ℝ) < 4 by norm_num)
      nlinarith [Real.pi_pos])
    rw [hρeq]
    have hM : M ≤ 4 / (c₀ * s) ^ 2 := min_le_right _ _
    have hkey : a ! * M / (π / (8 * c₀)) ^ a ≤ a ! * 4 * (8 / π) ^ a * (c₀ ^ a / (c₀ * s) ^ 2) := by
      calc a ! * M / (π / (8 * c₀)) ^ a ≤ a ! * (4 / (c₀ * s) ^ 2) / (π / (8 * c₀)) ^ a := by
            gcongr
        _ = _ := by rw [div_pow, div_pow]; field_simp; rw [mul_pow]; ring
    refine hkey.trans ?_
    rcases Nat.lt_or_ge a 2 with ha2 | ha2
    · have ha1 : a = 1 := by omega
      subst ha1
      have h1 : c₀ ^ 1 / (c₀ * s) ^ 2 = (1 / (c₀ * s)) * (1 / s) := by field_simp
      rw [h1]
      have hinv : 1 / (c₀ * s) ≤ 4 / π := by
        rw [div_le_div_iff₀ (by positivity) Real.pi_pos]; linarith
      have : (1 : ℕ) ! * 4 * (8 / π) ^ 1 * ((1 / (c₀ * s)) * (1 / s)) ≤ (128 / π ^ 2) / s := by
        simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_mul]
        calc 4 * (8 / π) * (1 / (c₀ * s) * (1 / s)) ≤ 4 * (8 / π) * (4 / π * (1 / s)) := by
              gcongr
          _ = 128 / π ^ 2 / s := by field_simp; ring
      refine this.trans ?_
      apply div_le_div_of_nonneg_right _ hs0.le
      have : 0 ≤ ((1 : ℕ) ! : ℝ) * 2 ^ (1 + 1) := by positivity
      have : 0 ≤ ((1 : ℕ) ! : ℝ) * 4 * (8 / π) ^ 1 * (1 + c) ^ 1 := by positivity
      linarith
    · have h1 : c₀ ^ a / (c₀ * s) ^ 2 = c₀ ^ (a - 2) / s ^ 2 := by
        rw [mul_pow, ← div_div, show c₀ ^ a = c₀ ^ (a - 2) * c₀ ^ 2 by
          rw [← pow_add, Nat.sub_add_cancel ha2]]
        field_simp
      rw [h1]
      have h2 : c₀ ^ (a - 2) ≤ (1 + c) ^ a := by
        calc c₀ ^ (a - 2) ≤ (1 + c) ^ (a - 2) := pow_le_pow_left₀ hc₀.le (by linarith) _
          _ ≤ (1 + c) ^ a := pow_le_pow_right₀ (by linarith) (Nat.sub_le a 2)
      have h3 : c₀ ^ (a - 2) / s ^ 2 ≤ (1 + c) ^ a / s := by
        rw [div_le_div_iff₀ (by positivity) hs0]
        calc c₀ ^ (a - 2) * s ≤ (1 + c) ^ a * s := by gcongr
          _ ≤ (1 + c) ^ a * s ^ 2 := by
              gcongr
              nlinarith
      calc (a ! : ℝ) * 4 * (8 / π) ^ a * (c₀ ^ (a - 2) / s ^ 2)
          ≤ a ! * 4 * (8 / π) ^ a * ((1 + c) ^ a / s) := by gcongr
        _ = (a ! * 4 * (8 / π) ^ a * (1 + c) ^ a) / s := by ring
        _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ hs0.le
            have : 0 ≤ (a ! : ℝ) * 2 ^ (a + 1) := by positivity
            have : 0 ≤ (128 : ℝ) / π ^ 2 := by positivity
            linarith

/-- Tail constant for the difference between a basis function and the bump. -/
def basisTail (a d : ℕ) (c W : ℝ) : ℝ := a ! * 8 * d / (c ^ 2 * W ^ a)

theorem basisTail_nonneg (a d : ℕ) {c W : ℝ} (hW : 0 < W) : 0 ≤ basisTail a d c W := by
  unfold basisTail; positivity

/-- Positive derivatives of the basis functions decay like the inverse distance. -/
theorem norm_iteratedDeriv_basisC_far {c c₀ W : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hW : 0 < W)
    (hcW : c * W ≤ π / 8) (d : ℕ) {a : ℕ} (ha : a ≠ 0) {s : ℝ} (hsW : 2 * W ≤ s)
    (hs1 : 1 ≤ s) :
    ‖iteratedDeriv a (basisC c c₀ d) (s : ℂ)‖ ≤ (bumpTail a c + basisTail a d c W) / s := by
  have hc0 : 0 < c := hc₀.trans_le hc
  have hs0 : 0 < s := by linarith
  set g : ℂ → ℂ := fun w => bumpC c₀ w * (tanh ((c : ℂ) * w) ^ d - 1)
  have hsplit : basisC c c₀ d = g + bumpC c₀ := by
    funext w; simp only [basisC, g, Pi.add_apply]; ring
  have hs_mem : (s : ℂ) ∈ poleFree c := by
    show c * |(s : ℂ).im| < π / 2; simp [Real.pi_pos]
  have hgan : AnalyticOnNhd ℂ g (poleFree c) := fun w hw =>
    (bumpC_analyticOnNhd hc₀.le w (poleFree_anti hc₀.le hc hw)).mul
      (((analyticAt_tanh_mul hc0.le hw).pow d).sub analyticAt_const)
  have hban : AnalyticAt ℂ (bumpC c₀) (s : ℂ) :=
    bumpC_analyticOnNhd hc₀.le _ (poleFree_anti hc₀.le hc hs_mem)
  rw [hsplit, iteratedDeriv_add (hgan _ hs_mem).contDiffAt hban.contDiffAt]
  have hg : ‖iteratedDeriv a g (s : ℂ)‖ ≤ basisTail a d c W / s := by
    have hC := norm_iteratedDeriv_le_of_closedBall (poleFree_open c) hgan hW
      (M := 2 * (d * (4 / (c * s) ^ 2))) (z := (s : ℂ)) (fun ζ hζ => by
        have := abs_im_le_of_mem_closedBall hζ
        simp only [ofReal_im, abs_zero, zero_add] at this
        show c * |ζ.im| < π / 2
        nlinarith [mul_le_mul_of_nonneg_left this hc0.le, Real.pi_pos]) (fun ζ hζ => by
        have him := abs_im_le_of_mem_closedBall hζ
        simp only [ofReal_im, abs_zero, zero_add] at him
        have hcim : c * |ζ.im| ≤ π / 8 := le_trans (mul_le_mul_of_nonneg_left him hc0.le) hcW
        have hre : s / 2 ≤ ζ.re := by linarith [re_ge_of_mem_closedBall hζ]
        have hb : ‖bumpC c₀ ζ‖ ≤ 2 := norm_bumpC_le hc₀.le (le_trans
          (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) (by linarith [Real.pi_pos]))
        have hT : ‖tanh ((c : ℂ) * ζ)‖ ≤ 1 := norm_tanh_mul_le hc0.le (by linarith [Real.pi_pos])
        have hT1 : ‖tanh ((c : ℂ) * ζ) - 1‖ ≤ 4 / (c * s) ^ 2 := by
          have hre' : ((c : ℂ) * ζ).re = c * ζ.re := by simp
          have hpos : 0 < c * ζ.re := mul_pos hc0 (by linarith)
          refine (norm_tanh_sub_one_le (by rw [hre']; exact hpos)).trans ?_
          rw [hre']
          have h1 : c * s / 2 ≤ c * ζ.re := by nlinarith
          have h2 : 0 < c * s / 2 := by positivity
          calc 1 / (c * ζ.re) ^ 2 ≤ 1 / (c * s / 2) ^ 2 :=
                one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h2.le h1 2)
            _ = 4 / (c * s) ^ 2 := by field_simp; ring
        simp only [g, norm_mul]
        exact mul_le_mul hb ((norm_pow_sub_one_le hT d).trans
          (mul_le_mul_of_nonneg_left hT1 (by positivity))) (norm_nonneg _) (by norm_num)) a
    refine hC.trans ?_
    unfold basisTail
    have e1 : (a ! : ℝ) * (2 * (d * (4 / (c * s) ^ 2))) / W ^ a =
        a ! * 8 * d / (c ^ 2 * W ^ a) * (1 / s ^ 2) := by field_simp; ring
    rw [e1, div_eq_mul_one_div (a ! * 8 * d / (c ^ 2 * W ^ a) : ℝ) s]
    have hnn : 0 ≤ (a ! : ℝ) * 8 * d / (c ^ 2 * W ^ a) := by positivity
    apply mul_le_mul_of_nonneg_left _ hnn
    apply one_div_le_one_div_of_le hs0
    nlinarith
  have hb := norm_iteratedDeriv_bumpC_tail hc₀ hc ha hs1
  calc _ ≤ ‖iteratedDeriv a g (s : ℂ)‖ + ‖iteratedDeriv a (bumpC c₀) (s : ℂ)‖ := norm_add_le _ _
    _ ≤ basisTail a d c W / s + bumpTail a c / s := add_le_add hg hb
    _ = _ := by ring

end Hilbert16.ImplicitRoots
