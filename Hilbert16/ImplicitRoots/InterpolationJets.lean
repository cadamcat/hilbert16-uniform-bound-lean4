import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.RealJetBridge
/-!
# Jets of the interpolation basis at its center

`tanh (c t)^a` vanishes to order `a` at `0` with leading derivative `a! c^a`;
the value bump equals one there. Hence the jet matrix of the basis is lower
triangular with diagonal `a! c^a`. Its entries and the bump jets are bounded
through the complex Cauchy estimates.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set Filter Metric
open scoped Topology Real Nat

theorem real_tanh_contDiff : ContDiff ℝ ⊤ Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
    funext fun x => Real.tanh_eq_sinh_div_cosh x
  rw [this]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

theorem tanh_mul_contDiff (c : ℝ) : ContDiff ℝ ⊤ (fun t => Real.tanh (c * t)) :=
  real_tanh_contDiff.comp (contDiff_const.mul contDiff_id)

theorem hasDerivAt_tanh_mul_zero (c : ℝ) : HasDerivAt (fun t => Real.tanh (c * t)) c 0 := by
  have h1 : HasDerivAt (fun x => Real.sinh x / Real.cosh x)
      ((Real.cosh 0 * Real.cosh 0 - Real.sinh 0 * Real.sinh 0) / Real.cosh 0 ^ 2) 0 :=
    (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (Real.cosh_pos 0).ne'
  simp only [Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, sub_zero, one_pow,
    div_one] at h1
  have h2 : HasDerivAt (fun t : ℝ => c * t) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have h1' : HasDerivAt (fun x => Real.sinh x / Real.cosh x) 1 (c * 0) := by simpa using h1
  have h3 := h1'.comp (0 : ℝ) h2
  have hfun : (fun t => Real.tanh (c * t)) = (fun x => Real.sinh x / Real.cosh x) ∘ fun t => c * t :=
    funext fun t => by simp [Real.tanh_eq_sinh_div_cosh]
  rw [hfun]
  simpa using h3

/-- `tanh (c t)^a` vanishes to order `a` at zero with leading derivative `a! c^a`. -/
theorem iteratedDeriv_tanh_pow_zero (c : ℝ) :
    ∀ a : ℕ, (∀ k < a, iteratedDeriv k (fun t => Real.tanh (c * t) ^ a) 0 = 0) ∧
      iteratedDeriv a (fun t => Real.tanh (c * t) ^ a) 0 = a ! * c ^ a
  | 0 => ⟨fun k hk => absurd hk (Nat.not_lt_zero _), by simp⟩
  | a + 1 => by
    obtain ⟨ih0, iha⟩ := iteratedDeriv_tanh_pow_zero c a
    set t : ℝ → ℝ := fun s => Real.tanh (c * s)
    have ht : ContDiff ℝ ⊤ t := tanh_mul_contDiff c
    have htp : ∀ b : ℕ, ContDiff ℝ ⊤ (fun s => t s ^ b) := fun b => ht.pow b
    have hsplit : (fun s => Real.tanh (c * s) ^ (a + 1)) = t * fun s => t s ^ a := by
      funext s; simp [t, pow_succ']
    have hleib : ∀ k, iteratedDeriv k (fun s => Real.tanh (c * s) ^ (a + 1)) 0 =
        ∑ i ∈ Finset.range (k + 1), k.choose i * iteratedDeriv i t 0 *
          iteratedDeriv (k - i) (fun s => t s ^ a) 0 := by
      intro k
      rw [hsplit]
      exact iteratedDeriv_mul (ht.contDiffAt.of_le le_top) ((htp a).contDiffAt.of_le le_top)
    have ht0 : iteratedDeriv 0 t 0 = 0 := by simp [t]
    have ht1 : iteratedDeriv 1 t 0 = c := by
      rw [iteratedDeriv_one]; exact (hasDerivAt_tanh_mul_zero c).deriv
    constructor
    · intro k hk
      rw [hleib]
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · rw [h0, ht0]; ring
      · rw [ih0 (k - i) (by simp at hi; omega)]; ring
    · rw [hleib, Finset.sum_eq_single 1]
      · rw [ht1, show a + 1 - 1 = a by omega, iha, Nat.choose_one_right, Nat.factorial_succ]
        push_cast; ring
      · intro i hi hi1
        rcases Nat.eq_zero_or_pos i with h0 | hpos
        · rw [h0, ht0]; ring
        · rw [ih0 (a + 1 - i) (by simp at hi; omega)]; ring
      · intro h; simp at h

theorem bumpR_contDiff (c₀ : ℝ) : ContDiff ℝ ⊤ (bumpR c₀) :=
  contDiff_const.sub ((tanh_mul_contDiff c₀).pow 2)

theorem basisR_contDiff (c c₀ : ℝ) (a : ℕ) : ContDiff ℝ ⊤ (basisR c c₀ a) :=
  (bumpR_contDiff c₀).mul ((tanh_mul_contDiff c).pow a)

@[simp] theorem bumpR_zero (c₀ : ℝ) : bumpR c₀ 0 = 1 := by simp [bumpR]

theorem basisR_zero (c c₀ : ℝ) {a : ℕ} (ha : a ≠ 0) : basisR c c₀ a 0 = 0 := by
  simp [basisR, ha]

/-- The jet matrix of the basis is lower triangular with diagonal `a! c^a`. -/
theorem iteratedDeriv_basisR_zero (c c₀ : ℝ) (a : ℕ) :
    (∀ k < a, iteratedDeriv k (basisR c c₀ a) 0 = 0) ∧
      iteratedDeriv a (basisR c c₀ a) 0 = a ! * c ^ a := by
  obtain ⟨h0, ha⟩ := iteratedDeriv_tanh_pow_zero c a
  have hleib : ∀ k, iteratedDeriv k (basisR c c₀ a) 0 =
      ∑ i ∈ Finset.range (k + 1), k.choose i * iteratedDeriv i (bumpR c₀) 0 *
        iteratedDeriv (k - i) (fun s => Real.tanh (c * s) ^ a) 0 := by
    intro k
    have : basisR c c₀ a = bumpR c₀ * fun s => Real.tanh (c * s) ^ a := rfl
    rw [this]
    exact iteratedDeriv_mul ((bumpR_contDiff c₀).contDiffAt.of_le le_top)
      (((tanh_mul_contDiff c).pow a).contDiffAt.of_le le_top)
  constructor
  · intro k hk
    rw [hleib]
    exact Finset.sum_eq_zero fun i hi => by rw [h0 (k - i) (by omega)]; ring
  · rw [hleib, Finset.sum_eq_single 0]
    · simp [ha]
    · intro i hi hi0
      rw [h0 (a - i) (by simp at hi; omega)]; ring
    · intro h; simp at h

theorem iteratedDeriv_basisR_eq (c c₀ : ℝ) {hc₀ : 0 ≤ c₀} (hc : c₀ ≤ c) (a k : ℕ) (t : ℝ) :
    ((iteratedDeriv k (basisR c c₀ a) t : ℝ) : ℂ) = iteratedDeriv k (basisC c c₀ a) t := by
  have h1 := realJet_restrict (poleFree_open c) (basisC_analyticOnNhd hc₀ hc a) k
    (x := t) (by show c * |(t : ℂ).im| < π / 2; simp [Real.pi_pos])
  have h2 := congrFun (realJet_ofReal k (basisR c c₀ a)) t
  rw [← h1, ← h2]
  congr 1
  funext s
  exact (basisC_ofReal c c₀ a s).symm

theorem iteratedDeriv_bumpR_eq {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (k : ℕ) (t : ℝ) :
    ((iteratedDeriv k (bumpR c₀) t : ℝ) : ℂ) = iteratedDeriv k (bumpC c₀) t := by
  have h1 := realJet_restrict (poleFree_open c₀) (bumpC_analyticOnNhd hc₀) k
    (x := t) (by show c₀ * |(t : ℂ).im| < π / 2; simp [Real.pi_pos])
  have h2 := congrFun (realJet_ofReal k (bumpR c₀)) t
  rw [← h1, ← h2]
  congr 1
  funext s
  exact (bumpC_ofReal c₀ s).symm

theorem abs_iteratedDeriv_basisR_le {c c₀ W : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c) (hW : 0 < W)
    (hcW : c * W ≤ π / 8) (a k : ℕ) (t : ℝ) :
    |iteratedDeriv k (basisR c c₀ a) t| ≤ k ! * 2 / W ^ k := by
  have := norm_iteratedDeriv_basisC_le hc₀ hc hW hcW a k (w := (t : ℂ)) (by simpa using hW)
  rw [← iteratedDeriv_basisR_eq c c₀ (hc₀ := hc₀) hc, Complex.norm_real, Real.norm_eq_abs] at this
  exact this

theorem abs_iteratedDeriv_bumpR_le {c₀ W : ℝ} (hc₀ : 0 < c₀) (hW : 0 < W) (hcW : c₀ * W ≤ π / 8)
    (k : ℕ) (t : ℝ) :
    |iteratedDeriv k (bumpR c₀) t| ≤ k ! * 2 * (8 * c₀ / π) ^ k := by
  have := norm_iteratedDeriv_bumpC_le hc₀ hcW k (w := (t : ℂ)) (by simpa using hW)
  rw [← iteratedDeriv_bumpR_eq hc₀.le, Complex.norm_real, Real.norm_eq_abs] at this
  exact this

end Hilbert16.ImplicitRoots
