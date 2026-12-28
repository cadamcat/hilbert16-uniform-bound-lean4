import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.Blueprint.Controls
/-! # Inverses of the truncations of a Gevrey perturbation of the identity -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint
open scoped BigOperators

/-- Factorials are bounded by powers of the index bound: `j ! ≤ N ^ j` for `j ≤ N`. -/
private theorem trunc_factorial_le {i N : ℕ} (h : i ≤ N) :
    (i.factorial : ℝ) ≤ (N : ℝ) ^ i := by
  have h1 : i.factorial ≤ N ^ i := (Nat.factorial_le_pow i).trans (Nat.pow_le_pow_left h i)
  exact_mod_cast h1

/-- Geometric control of the truncated tail: with `x = C·(M+1)·r ≤ 1/2`, the tail sum is at most `2C x`. -/
private theorem trunc_sum_bound (M : ℕ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (ha : C * (((M + 1 : ℕ) : ℝ) * r) ≤ 1 / 2) :
    ∑ i ∈ Finset.range M, r ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ)) ≤
      2 * C * (C * (((M + 1 : ℕ) : ℝ) * r)) := by
  have hx0 : 0 ≤ C * (((M + 1 : ℕ) : ℝ) * r) := mul_nonneg hC (mul_nonneg (Nat.cast_nonneg _) hr)
  have hterm : ∀ i ∈ Finset.range M,
      r ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ)) ≤
        C * ((1 / 2 : ℝ) ^ i * (C * (((M + 1 : ℕ) : ℝ) * r))) := by
    intro i hi
    have hi' : i + 1 ≤ M + 1 := by
      have := Finset.mem_range.mp hi
      omega
    have hfac : ((i + 1).factorial : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ (i + 1) := trunc_factorial_le hi'
    have h1 : C ^ (i + 1) * r ^ (i + 1) * ((i + 1).factorial : ℝ) ≤
        (C * (((M + 1 : ℕ) : ℝ) * r)) ^ (i + 1) := by
      have e : (C * (((M + 1 : ℕ) : ℝ) * r)) ^ (i + 1) =
          C ^ (i + 1) * r ^ (i + 1) * ((M + 1 : ℕ) : ℝ) ^ (i + 1) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hfac (by positivity)
    have h2 : (C * (((M + 1 : ℕ) : ℝ) * r)) ^ (i + 1) ≤
        (1 / 2 : ℝ) ^ i * (C * (((M + 1 : ℕ) : ℝ) * r)) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 ha i) hx0
    calc r ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ))
        = C * (C ^ (i + 1) * r ^ (i + 1) * ((i + 1).factorial : ℝ)) := by ring
      _ ≤ C * (C * (((M + 1 : ℕ) : ℝ) * r)) ^ (i + 1) := mul_le_mul_of_nonneg_left h1 hC
      _ ≤ C * ((1 / 2 : ℝ) ^ i * (C * (((M + 1 : ℕ) : ℝ) * r))) :=
        mul_le_mul_of_nonneg_left h2 hC
  calc ∑ i ∈ Finset.range M, r ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ))
      ≤ ∑ i ∈ Finset.range M, C * ((1 / 2 : ℝ) ^ i * (C * (((M + 1 : ℕ) : ℝ) * r))) :=
        Finset.sum_le_sum hterm
    _ = C * (C * (((M + 1 : ℕ) : ℝ) * r)) * ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ C * (C * (((M + 1 : ℕ) : ℝ) * r)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le M) (mul_nonneg hC hx0)
    _ = 2 * C * (C * (((M + 1 : ℕ) : ℝ) * r)) := by ring

/-- The numerical constants: below `c₁ ≤ min (ρ/(64C²)) (1/(2C))`, the tail sum is at most `ρ/32`, and its
Cauchy-weighted version (with the derivative bound on the disc of radius `ρ/2`) is at most `1/16`. -/
private theorem trunc_numeric (M : ℕ) {ρ C c₁ r : ℝ} (hρ : 0 < ρ) (hC : 1 ≤ C)
    (hc₁a : c₁ ≤ ρ / (64 * C ^ 2)) (hc₁b : c₁ ≤ 1 / (2 * C))
    (hr : 0 ≤ r) (hs : ((M + 1 : ℕ) : ℝ) * r < c₁) :
    ∑ i ∈ Finset.range M, r ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ)) ≤ ρ / 32 ∧
    ∑ i ∈ Finset.range M,
      r ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ) / (ρ / 2)) ≤ 1 / 16 := by
  have hC0 : 0 < C := by linarith
  have hCne : C ≠ 0 := hC0.ne'
  have hρne : ρ ≠ 0 := hρ.ne'
  have ha1 : C * (((M + 1 : ℕ) : ℝ) * r) ≤ 1 / 2 := by
    have h : ((M + 1 : ℕ) : ℝ) * r ≤ 1 / (2 * C) := le_trans hs.le hc₁b
    calc C * (((M + 1 : ℕ) : ℝ) * r) ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left h hC0.le
      _ = 1 / 2 := by field_simp
  have ha2 : 2 * C * (C * (((M + 1 : ℕ) : ℝ) * r)) ≤ ρ / 32 := by
    have h : ((M + 1 : ℕ) : ℝ) * r ≤ ρ / (64 * C ^ 2) := le_trans hs.le hc₁a
    calc 2 * C * (C * (((M + 1 : ℕ) : ℝ) * r)) = 2 * C ^ 2 * (((M + 1 : ℕ) : ℝ) * r) := by ring
      _ ≤ 2 * C ^ 2 * (ρ / (64 * C ^ 2)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = ρ / 32 := by field_simp; ring
  have hS := (trunc_sum_bound M hr hC0.le ha1).trans ha2
  refine ⟨hS, ?_⟩
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  calc ∑ i ∈ Finset.range M,
        r ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ) / (ρ / 2))
      = (∑ i ∈ Finset.range M, r ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ))) / (ρ / 2) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (ρ / 32) / (ρ / 2) := div_le_div_of_nonneg_right hS hρ2.le
    _ = 1 / 16 := by field_simp; ring

/-- Differentiability of `u ↦ T i X u` on the disc `‖u‖ < ρ`, for `X ∈ U`. -/
private theorem trunc_differentiableAt {n : ℕ} {U : Set (ComplexSpace n)} {ρ : ℝ}
    (T : ℕ → ComplexSpace n → ℂ → ℂ)
    (han : ∀ i, AnalyticOnNhd ℂ (fun p : ComplexSpace n × ℂ => T i p.1 p.2) (U ×ˢ Metric.ball 0 ρ))
    (i : ℕ) {X : ComplexSpace n} (hX : X ∈ U) {u : ℂ} (hu : ‖u‖ < ρ) :
    DifferentiableAt ℂ (T i X) u := by
  have hmem : (X, u) ∈ U ×ˢ Metric.ball (0 : ℂ) ρ :=
    Set.mk_mem_prod hX (mem_ball_zero_iff.mpr hu)
  have hA : AnalyticAt ℂ (fun p : ComplexSpace n × ℂ => T i p.1 p.2) (X, u) := han i (X, u) hmem
  have hin : AnalyticAt ℂ (fun w : ℂ => (X, w)) u := analyticAt_const.prod analyticAt_id
  exact (hA.comp hin).differentiableAt

/-- Cauchy estimate: on the disc of radius `ρ/2` around any point of norm `< ρ/2`,
the derivative of `u ↦ T i X u` is at most `C^(i+1) i! / (ρ/2)`. -/
private theorem trunc_deriv_bound {n : ℕ} {U : Set (ComplexSpace n)} {ρ C : ℝ} (hρ : 0 < ρ)
    (T : ℕ → ComplexSpace n → ℂ → ℂ)
    (han : ∀ i, AnalyticOnNhd ℂ (fun p : ComplexSpace n × ℂ => T i p.1 p.2) (U ×ˢ Metric.ball 0 ρ))
    (hbd : ∀ i X u, X ∈ U → ‖u‖ < ρ → ‖T i X u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (i : ℕ) {X : ComplexSpace n} (hX : X ∈ U) {c : ℂ} (hc : ‖c‖ < ρ / 2) :
    ‖deriv (T i X) c‖ ≤ C ^ (i + 1) * (i.factorial : ℝ) / (ρ / 2) := by
  have hnear : ∀ z : ℂ, ‖z - c‖ ≤ ρ / 2 → ‖z‖ < ρ := by
    intro z hz
    have h1 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
      calc ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
    linarith
  have hd : DiffContOnCl ℂ (T i X) (Metric.ball c (ρ / 2)) := by
    constructor
    · intro z hz
      have hz' : ‖z - c‖ ≤ ρ / 2 := by
        have h2 : dist z c < ρ / 2 := hz
        rw [dist_eq_norm] at h2
        linarith
      exact (trunc_differentiableAt T han i hX (hnear z hz')).differentiableWithinAt
    · intro z hz
      have hz' : ‖z - c‖ ≤ ρ / 2 := by
        have h2 : z ∈ Metric.closedBall c (ρ / 2) := Metric.closure_ball_subset_closedBall hz
        rw [Metric.mem_closedBall, dist_eq_norm] at h2
        exact h2
      exact (trunc_differentiableAt T han i hX (hnear z hz')).continuousAt.continuousWithinAt
  have hsph : ∀ z ∈ Metric.sphere c (ρ / 2), ‖T i X z‖ ≤ C ^ (i + 1) * (i.factorial : ℝ) := by
    intro z hz
    have hz' : ‖z - c‖ = ρ / 2 := by
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      exact hz
    exact hbd i X z hX (hnear z hz'.le)
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hρ) hd hsph

/-- Lipschitz bound of one truncation term on the disc `‖u‖ < ρ/2`. -/
private theorem trunc_lip {n : ℕ} {U : Set (ComplexSpace n)} {ρ C : ℝ} (hρ : 0 < ρ)
    (T : ℕ → ComplexSpace n → ℂ → ℂ)
    (han : ∀ i, AnalyticOnNhd ℂ (fun p : ComplexSpace n × ℂ => T i p.1 p.2) (U ×ˢ Metric.ball 0 ρ))
    (hbd : ∀ i X u, X ∈ U → ‖u‖ < ρ → ‖T i X u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (i : ℕ) {X : ComplexSpace n} (hX : X ∈ U) {u w : ℂ} (hu : ‖u‖ < ρ / 2) (hw : ‖w‖ < ρ / 2) :
    ‖T i X u - T i X w‖ ≤ C ^ (i + 1) * (i.factorial : ℝ) / (ρ / 2) * ‖u - w‖ := by
  have hmem : ∀ x ∈ Metric.ball (0 : ℂ) (ρ / 2), ‖x‖ < ρ / 2 := fun x hx => mem_ball_zero_iff.mp hx
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => trunc_differentiableAt T han i hX (by linarith [hmem x hx]))
    (fun x hx => trunc_deriv_bound hρ T han hbd i hX (hmem x hx)) (convex_ball _ _)
    (mem_ball_zero_iff.mpr hw) (mem_ball_zero_iff.mpr hu)

/-- Lipschitz bound of the tail `u ↦ ∑_{i<M} s^(i+1) T (i+1) X u` on the disc `‖u‖ < ρ/2`,
with constant `1/16` under the numerical hypothesis `hK`. -/
private theorem trunc_tail_lip {n : ℕ} {U : Set (ComplexSpace n)} {ρ C : ℝ} (hρ : 0 < ρ)
    (T : ℕ → ComplexSpace n → ℂ → ℂ)
    (han : ∀ i, AnalyticOnNhd ℂ (fun p : ComplexSpace n × ℂ => T i p.1 p.2) (U ×ˢ Metric.ball 0 ρ))
    (hbd : ∀ i X u, X ∈ U → ‖u‖ < ρ → ‖T i X u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (M : ℕ) (s : ℂ) {X : ComplexSpace n} (hX : X ∈ U)
    (hK : ∑ i ∈ Finset.range M,
      ‖s‖ ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ) / (ρ / 2)) ≤ 1 / 16)
    {u w : ℂ} (hu : ‖u‖ < ρ / 2) (hw : ‖w‖ < ρ / 2) :
    ‖(∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X u) -
        ∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X w‖ ≤ 1 / 16 * ‖u - w‖ := by
  have hsplit : (∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X u) -
      ∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X w =
      ∑ i ∈ Finset.range M, s ^ (i + 1) * (T (i + 1) X u - T (i + 1) X w) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm
  rw [hsplit]
  calc ‖∑ i ∈ Finset.range M, s ^ (i + 1) * (T (i + 1) X u - T (i + 1) X w)‖
      ≤ ∑ i ∈ Finset.range M,
          ‖s‖ ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ) / (ρ / 2) * ‖u - w‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (trunc_lip hρ T han hbd (i + 1) hX hu hw)
          (by positivity)
    _ = (∑ i ∈ Finset.range M,
          ‖s‖ ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ) / (ρ / 2))) * ‖u - w‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 1 / 16 * ‖u - w‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)

/-- The tail `∑_{i<M} s^(i+1) T (i+1) X u` is at most `ρ/32` on the closed disc of radius `ρ`
(strictly inside), given the numerical bound `hS`. -/
private theorem trunc_tail_bound {n : ℕ} {U : Set (ComplexSpace n)} {ρ C : ℝ}
    (T : ℕ → ComplexSpace n → ℂ → ℂ)
    (hbd : ∀ i X u, X ∈ U → ‖u‖ < ρ → ‖T i X u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (M : ℕ) (s : ℂ) {X : ComplexSpace n} (hX : X ∈ U) {u : ℂ} (hu : ‖u‖ < ρ)
    (hS : ∑ i ∈ Finset.range M, ‖s‖ ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ)) ≤ ρ / 32) :
    ‖∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X u‖ ≤ ρ / 32 := by
  refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun i _ => ?_) hS)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (hbd (i + 1) X u hX hu) (by positivity)

/-- Finite sums in the variable `u` of the truncated terms split off the constant term `u`. -/
private theorem trunc_split {n : ℕ} {U : Set (ComplexSpace n)} {ρ : ℝ}
    (T : ℕ → ComplexSpace n → ℂ → ℂ) (h0 : ∀ X u, X ∈ U → ‖u‖ < ρ → T 0 X u = u)
    (M : ℕ) (s : ℂ) {X : ComplexSpace n} (hX : X ∈ U) {u : ℂ} (hu : ‖u‖ < ρ) :
    ∑ i ∈ Finset.range (M + 1), s ^ i * T i X u =
      u + ∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X u := by
  rw [Finset.sum_range_succ', pow_zero, one_mul, h0 X u hX hu]
  exact add_comm _ _

/-- The truncated sum as a function of the parameters `(s, X)` and the variable `u`. -/
private def truncF {n : ℕ} (T : ℕ → ComplexSpace n → ℂ → ℂ) (M : ℕ)
    (q : (ℂ × ComplexSpace n) × ℂ) : ℂ :=
  ∑ i ∈ Finset.range (M + 1), q.1.1 ^ i * T i q.1.2 q.2

open Classical in
/-- The chosen solution of `∑_{i<N} sⁱ T i X u = v` with `‖u‖ ≤ 3ρ/8`, or `0` when there is none. -/
private def truncInv {n : ℕ} (ρ : ℝ) (T : ℕ → ComplexSpace n → ℂ → ℂ) (N : ℕ) (s : ℂ)
    (X : ComplexSpace n) (v : ℂ) : ℂ :=
  if h : ∃ u : ℂ, ‖u‖ ≤ 3 * ρ / 8 ∧ ∑ i ∈ Finset.range N, s ^ i * T i X u = v then
    Classical.choose h
  else 0

private theorem truncInv_spec {n : ℕ} (ρ : ℝ) (T : ℕ → ComplexSpace n → ℂ → ℂ) (N : ℕ)
    (s : ℂ) (X : ComplexSpace n) (v : ℂ)
    (h : ∃ u : ℂ, ‖u‖ ≤ 3 * ρ / 8 ∧ ∑ i ∈ Finset.range N, s ^ i * T i X u = v) :
    ‖truncInv ρ T N s X v‖ ≤ 3 * ρ / 8 ∧
      ∑ i ∈ Finset.range N, s ^ i * T i X (truncInv ρ T N s X v) = v := by
  unfold truncInv
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- Existence of the solution in `closedBall 0 (3ρ/8)`, by Banach's fixed point theorem for the
`1/4`-contraction `u ↦ v - ∑_{1 ≤ i < N} sⁱ T i X u`. -/
private theorem trunc_exists {n : ℕ} {U : Set (ComplexSpace n)} {ρ C : ℝ} (hρ : 0 < ρ)
    (T : ℕ → ComplexSpace n → ℂ → ℂ)
    (han : ∀ i, AnalyticOnNhd ℂ (fun p : ComplexSpace n × ℂ => T i p.1 p.2) (U ×ˢ Metric.ball 0 ρ))
    (hbd : ∀ i X u, X ∈ U → ‖u‖ < ρ → ‖T i X u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (h0 : ∀ X u, X ∈ U → ‖u‖ < ρ → T 0 X u = u) (M : ℕ) (s : ℂ) {X : ComplexSpace n}
    (hX : X ∈ U)
    (hK : ∑ i ∈ Finset.range M,
      ‖s‖ ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ) / (ρ / 2)) ≤ 1 / 16)
    (hS : ∑ i ∈ Finset.range M, ‖s‖ ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ)) ≤
      ρ / 32)
    {v : ℂ} (hv : ‖v‖ < ρ / 4) :
    ∃ u : ℂ, ‖u‖ ≤ 3 * ρ / 8 ∧ ∑ i ∈ Finset.range (M + 1), s ^ i * T i X u = v := by
  have hmaps : Set.MapsTo (fun u : ℂ => v - ∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X u)
      (Metric.closedBall (0 : ℂ) (3 * ρ / 8)) (Metric.closedBall (0 : ℂ) (3 * ρ / 8)) := by
    intro u hu
    rw [mem_closedBall_zero_iff] at hu
    have hu1 : ‖u‖ < ρ := by linarith
    have hb := trunc_tail_bound T hbd M s hX hu1 hS
    rw [mem_closedBall_zero_iff]
    calc ‖v - ∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X u‖
        ≤ ‖v‖ + ‖∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X u‖ := norm_sub_le _ _
      _ ≤ ρ / 4 + ρ / 32 := add_le_add hv.le hb
      _ ≤ 3 * ρ / 8 := by linarith
  have hlip : ∀ u ∈ Metric.closedBall (0 : ℂ) (3 * ρ / 8),
      ∀ w ∈ Metric.closedBall (0 : ℂ) (3 * ρ / 8),
      ‖(v - ∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X u) -
        (v - ∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X w)‖ ≤ 1 / 16 * ‖u - w‖ := by
    intro u hu w hw
    rw [mem_closedBall_zero_iff] at hu hw
    have e : (v - ∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X u) -
        (v - ∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X w) =
        -((∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X u) -
          ∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X w) := by ring
    rw [e, norm_neg]
    exact trunc_tail_lip hρ T han hbd M s hX hK (by linarith) (by linarith)
  have hsc : IsComplete (Metric.closedBall (0 : ℂ) (3 * ρ / 8)) :=
    Metric.isClosed_closedBall.isComplete
  have hcontr : ContractingWith (1 / 4 : NNReal) (hmaps.restrict _ _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have h := hlip x.1 x.2 y.1 y.2
    rw [Subtype.dist_eq, Subtype.dist_eq, Set.MapsTo.val_restrict_apply,
      Set.MapsTo.val_restrict_apply, dist_eq_norm, dist_eq_norm]
    have hc : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by norm_num
    rw [hc]
    linarith [norm_nonneg (x.1 - y.1)]
  obtain ⟨y, hyS, hyfix, -, -⟩ := ContractingWith.exists_fixedPoint' hsc hmaps hcontr
    (x := 0) (Metric.mem_closedBall_self (by linarith)) (edist_ne_top _ _)
  rw [mem_closedBall_zero_iff] at hyS
  have hy1 : ‖y‖ < ρ := by linarith
  have hyeq : v - ∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X y = y := hyfix
  refine ⟨y, hyS, ?_⟩
  rw [trunc_split T h0 M s hX hy1]
  linear_combination -hyeq

/-- Uniqueness of the solution of the truncated equation in the disc of radius `ρ/2`. -/
private theorem trunc_unique {n : ℕ} {U : Set (ComplexSpace n)} {ρ C : ℝ} (hρ : 0 < ρ)
    (T : ℕ → ComplexSpace n → ℂ → ℂ)
    (han : ∀ i, AnalyticOnNhd ℂ (fun p : ComplexSpace n × ℂ => T i p.1 p.2) (U ×ˢ Metric.ball 0 ρ))
    (hbd : ∀ i X u, X ∈ U → ‖u‖ < ρ → ‖T i X u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (h0 : ∀ X u, X ∈ U → ‖u‖ < ρ → T 0 X u = u) (M : ℕ) (s : ℂ) {X : ComplexSpace n}
    (hX : X ∈ U)
    (hK : ∑ i ∈ Finset.range M,
      ‖s‖ ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ) / (ρ / 2)) ≤ 1 / 16)
    {v u w : ℂ} (hu : ‖u‖ < ρ / 2) (hw : ‖w‖ < ρ / 2)
    (hu_eq : ∑ i ∈ Finset.range (M + 1), s ^ i * T i X u = v)
    (hw_eq : ∑ i ∈ Finset.range (M + 1), s ^ i * T i X w = v) : u = w := by
  have hu1 : ‖u‖ < ρ := by linarith
  have hw1 : ‖w‖ < ρ := by linarith
  rw [trunc_split T h0 M s hX hu1] at hu_eq
  rw [trunc_split T h0 M s hX hw1] at hw_eq
  have hL := trunc_tail_lip hρ T han hbd M s hX hK hu hw
  have hdiff : u - w = -((∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X u) -
      ∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X w) := by
    linear_combination hu_eq - hw_eq
  have h2 : ‖u - w‖ ≤ 1 / 16 * ‖u - w‖ := by
    calc ‖u - w‖ = ‖(∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X u) -
          ∑ i ∈ Finset.range M, s ^ (i + 1) * T (i + 1) X w‖ := by
          rw [hdiff, norm_neg]
      _ ≤ 1 / 16 * ‖u - w‖ := hL
  have h3 : ‖u - w‖ ≤ 0 := by linarith [norm_nonneg (u - w)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h3)

/-- At a point of the disc `‖u‖ < ρ`, the `u`-derivative of the truncated sum is `1` plus a
term of size at most `1/16`. -/
private theorem trunc_deriv_close {n : ℕ} {U : Set (ComplexSpace n)} {ρ C : ℝ} (hρ : 0 < ρ)
    (T : ℕ → ComplexSpace n → ℂ → ℂ)
    (han : ∀ i, AnalyticOnNhd ℂ (fun p : ComplexSpace n × ℂ => T i p.1 p.2) (U ×ˢ Metric.ball 0 ρ))
    (hbd : ∀ i X u, X ∈ U → ‖u‖ < ρ → ‖T i X u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (h0 : ∀ X u, X ∈ U → ‖u‖ < ρ → T 0 X u = u) (M : ℕ) (s : ℂ) {X : ComplexSpace n}
    (hX : X ∈ U)
    (hK : ∑ i ∈ Finset.range M,
      ‖s‖ ^ (i + 1) * (C ^ (i + 1 + 1) * ((i + 1).factorial : ℝ) / (ρ / 2)) ≤ 1 / 16)
    {u : ℂ} (hu : ‖u‖ < ρ / 2) :
    ‖deriv (fun w : ℂ => ∑ i ∈ Finset.range (M + 1), s ^ i * T i X w) u - 1‖ ≤ 1 / 16 := by
  have hu1 : ‖u‖ < ρ := by linarith
  have hderiv : ∀ i ∈ Finset.range (M + 1),
      HasDerivAt (fun w => s ^ i * T i X w) (s ^ i * deriv (T i X) u) u := fun i _ =>
    ((trunc_differentiableAt T han i hX hu1).hasDerivAt).const_mul (s ^ i)
  have hsum : HasDerivAt (fun w => ∑ i ∈ Finset.range (M + 1), s ^ i * T i X w)
      (∑ i ∈ Finset.range (M + 1), s ^ i * deriv (T i X) u) u := HasDerivAt.fun_sum hderiv
  rw [hsum.deriv, Finset.sum_range_succ']
  have hev : T 0 X =ᶠ[nhds u] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu1)] with w hw
    exact h0 X w hX (mem_ball_zero_iff.mp hw)
  have h0d : deriv (T 0 X) u = 1 := by
    rw [hev.deriv_eq]
    exact (hasDerivAt_id u).deriv
  rw [pow_zero, one_mul, h0d, add_sub_cancel_right]
  refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun i _ => ?_) hK)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (trunc_deriv_bound hρ T han hbd (i + 1) hX hu) (by positivity)

/-- The `u`-direction derivative of a function of `(z, u)`, evaluated on `(0, du)`. -/
private theorem fderiv_slice_eq {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (H : Z × ℂ → ℂ) (z : Z) (u : ℂ) (hH : DifferentiableAt ℂ H (z, u)) (du : ℂ) :
    fderiv ℂ H (z, u) (0, du) = deriv (fun w : ℂ => H (z, w)) u * du := by
  have hι : HasFDerivAt (fun w : ℂ => (z, w))
      ((0 : ℂ →L[ℂ] Z).prod (ContinuousLinearMap.id ℂ ℂ)) u :=
    (hasFDerivAt_const z u).prodMk (hasFDerivAt_id u)
  have hcomp : HasFDerivAt (fun w : ℂ => H (z, w))
      ((fderiv ℂ H (z, u)).comp ((0 : ℂ →L[ℂ] Z).prod (ContinuousLinearMap.id ℂ ℂ))) u :=
    hH.hasFDerivAt.comp u hι
  have hdiff : DifferentiableAt ℂ (fun w : ℂ => H (z, w)) u := hcomp.differentiableAt
  have heq := hcomp.unique hdiff.hasDerivAt.hasFDerivAt
  have heq_app : ((fderiv ℂ H (z, u)).comp ((0 : ℂ →L[ℂ] Z).prod (ContinuousLinearMap.id ℂ ℂ))) du =
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun w : ℂ => H (z, w)) u)) du := by
    rw [heq]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at heq_app
  rw [heq_app, mul_comm]

/-- The inverse of the linear map `(dz, du) ↦ (dz, L (dz, 0) + c du)` when `c ≠ 0`. -/
private def truncSliceEquiv (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (L : Z × ℂ →L[ℂ] ℂ) (c : ℂ) (hc : c ≠ 0)
    (hslice : ∀ u : ℂ, L (0, u) = c * u) :
    (Z × ℂ) ≃L[ℂ] (Z × ℂ) := by
  let F : (Z × ℂ) →L[ℂ] (Z × ℂ) := (ContinuousLinearMap.fst ℂ Z ℂ).prod L
  let L_inv : (Z × ℂ) →L[ℂ] ℂ :=
    c⁻¹ • (ContinuousLinearMap.snd ℂ Z ℂ - L.comp ((ContinuousLinearMap.fst ℂ Z ℂ).prod 0))
  let G : (Z × ℂ) →L[ℂ] (Z × ℂ) := (ContinuousLinearMap.fst ℂ Z ℂ).prod L_inv
  have h_add : ∀ (p : Z × ℂ), (p.1, (0 : ℂ)) + (0, p.2) = p := by
    intro p
    ext <;> simp
  have hL_split : ∀ (p : Z × ℂ), L p = L (p.1, 0) + c * p.2 := by
    intro p
    have h1 : L p = L ((p.1, (0 : ℂ)) + (0, p.2)) := by rw [h_add]
    rw [h1, map_add, hslice]
  have hL_inv_apply : ∀ (q : Z × ℂ), L_inv q = c⁻¹ * (q.2 - L (q.1, 0)) := by
    intro q
    change (c⁻¹ • (ContinuousLinearMap.snd ℂ Z ℂ - L.comp ((ContinuousLinearMap.fst ℂ Z ℂ).prod 0))) q =
      c⁻¹ * (q.2 - L (q.1, 0))
    rw [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rfl
  have hleft : Function.LeftInverse G F := by
    intro p
    apply Prod.ext
    · rfl
    · change L_inv (p.1, L p) = p.2
      rw [hL_inv_apply (p.1, L p), hL_split p]
      have : L (p.1, 0) + c * p.2 - L (p.1, 0) = c * p.2 := by ring
      rw [this, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hright : Function.RightInverse G F := by
    intro p
    apply Prod.ext
    · rfl
    · change L (p.1, L_inv p) = p.2
      rw [hL_inv_apply p]
      rw [hL_split (p.1, c⁻¹ * (p.2 - L (p.1, 0)))]
      have : c * (c⁻¹ * (p.2 - L (p.1, 0))) = (c * c⁻¹) * (p.2 - L (p.1, 0)) := by ring
      rw [this, mul_inv_cancel₀ hc, one_mul]
      ring
  exact ContinuousLinearEquiv.equivOfInverse F G hleft hright

/-- Analytic inverse function theorem at a point where the derivative is invertible. -/
private theorem truncAnalyticInverse {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (f : E → F) (c : E) (hf : AnalyticAt 𝕜 f c)
    (i : E ≃L[𝕜] F) (hi : fderiv 𝕜 f c = i.toContinuousLinearMap) :
    ∃ g : F → E, AnalyticAt 𝕜 g (f c) ∧ g (f c) = c ∧
      (∀ᶠ x in nhds c, g (f x) = x) ∧ (∀ᶠ y in nhds (f c), f (g y) = y) := by
  have hd : HasStrictFDerivAt f i.toContinuousLinearMap c := by
    rw [← hi]
    exact hf.hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph f
  have hc : c ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨p, hp⟩ := hf
  have hcoeff : p 1 = (continuousMultilinearCurryFin1 𝕜 E F).symm i.toContinuousLinearMap := by
    apply (continuousMultilinearCurryFin1 𝕜 E F).injective
    rw [(continuousMultilinearCurryFin1 𝕜 E F).apply_symm_apply]
    exact hp.fderiv_eq.symm.trans hi
  have hg : AnalyticAt 𝕜 R.symm (f c) :=
    (R.hasFPowerSeriesAt_symm hc hp hcoeff).analyticAt
  refine ⟨R.symm, hg, ?_, ?_, ?_⟩
  · exact R.left_inv hc
  · exact R.eventually_left_inverse hc
  · exact R.eventually_right_inverse' hc

/-- Near each point of the parameter domain, the solution map is the second component of the analytic
local inverse of `(z, u) ↦ (z, ∑_{i<N} sⁱ T i X u)`, hence analytic there. -/
private theorem trunc_analytic_at {n : ℕ} {U : Set (ComplexSpace n)} {ρ C c₁ : ℝ}
    (hU : IsOpen U) (hρ : 0 < ρ) (hC : 1 ≤ C)
    (hc₁a : c₁ ≤ ρ / (64 * C ^ 2)) (hc₁b : c₁ ≤ 1 / (2 * C))
    (T : ℕ → ComplexSpace n → ℂ → ℂ)
    (han : ∀ i, AnalyticOnNhd ℂ (fun p : ComplexSpace n × ℂ => T i p.1 p.2) (U ×ˢ Metric.ball 0 ρ))
    (hbd : ∀ i X u, X ∈ U → ‖u‖ < ρ → ‖T i X u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (h0 : ∀ X u, X ∈ U → ‖u‖ < ρ → T 0 X u = u) (M : ℕ)
    {p0 : (ℂ × ComplexSpace n) × ℂ}
    (hp0 : ((M + 1 : ℕ) : ℝ) * ‖p0.1.1‖ < c₁ ∧ p0.1.2 ∈ U ∧ ‖p0.2‖ < ρ / 4) :
    AnalyticAt ℂ (fun p : (ℂ × ComplexSpace n) × ℂ => truncInv ρ T (M + 1) p.1.1 p.1.2 p.2) p0 := by
  obtain ⟨hs0, hX0, hv0⟩ := hp0
  obtain ⟨⟨s0, X0⟩, v0⟩ := p0
  dsimp only at hs0 hX0 hv0
  obtain ⟨hS, hK⟩ := trunc_numeric M hρ hC hc₁a hc₁b (norm_nonneg s0) hs0
  obtain ⟨u0, hu0n, hu0eq⟩ := trunc_exists hρ T han hbd h0 M s0 hX0 hK hS hv0
  have hu0 : ‖u0‖ < ρ := by linarith
  have hu0h : ‖u0‖ < ρ / 2 := by linarith
  have hFz_an : AnalyticAt ℂ (truncF T M) ((s0, X0), u0) := by
    have hterm : ∀ i ∈ Finset.range (M + 1),
        AnalyticAt ℂ (fun q : (ℂ × ComplexSpace n) × ℂ => q.1.1 ^ i * T i q.1.2 q.2)
          ((s0, X0), u0) := by
      intro i _
      have hin : AnalyticAt ℂ (fun q : (ℂ × ComplexSpace n) × ℂ => (q.1.2, q.2)) ((s0, X0), u0) :=
        (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
      have hT : AnalyticAt ℂ (fun q : (ℂ × ComplexSpace n) × ℂ => T i q.1.2 q.2) ((s0, X0), u0) :=
        AnalyticAt.comp (f := fun q : (ℂ × ComplexSpace n) × ℂ => (q.1.2, q.2))
          (g := fun p : ComplexSpace n × ℂ => T i p.1 p.2)
          (han i (X0, u0) (Set.mk_mem_prod hX0 (mem_ball_zero_iff.mpr hu0))) hin
      have hp : AnalyticAt ℂ (fun q : (ℂ × ComplexSpace n) × ℂ => q.1.1 ^ i) ((s0, X0), u0) :=
        (analyticAt_fst.comp analyticAt_fst).pow i
      exact hp.mul hT
    show AnalyticAt ℂ
      (fun q : (ℂ × ComplexSpace n) × ℂ => ∑ i ∈ Finset.range (M + 1), q.1.1 ^ i * T i q.1.2 q.2)
      ((s0, X0), u0)
    exact Finset.analyticAt_fun_sum (Finset.range (M + 1)) hterm
  obtain ⟨f, hf_def⟩ : ∃ f : (ℂ × ComplexSpace n) × ℂ → (ℂ × ComplexSpace n) × ℂ,
      f = fun y => (y.1, truncF T M y) := ⟨_, rfl⟩
  have hf_an : AnalyticAt ℂ f ((s0, X0), u0) := by
    rw [hf_def]
    exact analyticAt_fst.prod hFz_an
  have hfderiv : fderiv ℂ f ((s0, X0), u0) =
      (ContinuousLinearMap.fst ℂ (ℂ × ComplexSpace n) ℂ).prod
        (fderiv ℂ (truncF T M) ((s0, X0), u0)) := by
    rw [hf_def]
    have h := ((ContinuousLinearMap.fst ℂ (ℂ × ComplexSpace n) ℂ).differentiableAt).fderiv_prodMk
      hFz_an.differentiableAt
    rw [ContinuousLinearMap.fderiv] at h
    exact h
  have hfq0 : f ((s0, X0), u0) = ((s0, X0), v0) := by
    rw [hf_def]
    exact Prod.ext rfl hu0eq
  have hcb : ‖deriv (fun w : ℂ => truncF T M ((s0, X0), w)) u0 - 1‖ ≤ 1 / 16 :=
    trunc_deriv_close hρ T han hbd h0 M s0 hX0 hK hu0h
  have hc : deriv (fun w : ℂ => truncF T M ((s0, X0), w)) u0 ≠ 0 := by
    intro h
    rw [h] at hcb
    norm_num at hcb
  have hslice : ∀ du : ℂ, fderiv ℂ (truncF T M) ((s0, X0), u0) (0, du) =
      deriv (fun w : ℂ => truncF T M ((s0, X0), w)) u0 * du :=
    fun du => fderiv_slice_eq (truncF T M) (s0, X0) u0 hFz_an.differentiableAt du
  have hi_eq : fderiv ℂ f ((s0, X0), u0) =
      (truncSliceEquiv (ℂ × ComplexSpace n) (fderiv ℂ (truncF T M) ((s0, X0), u0))
        (deriv (fun w : ℂ => truncF T M ((s0, X0), w)) u0) hc hslice).toContinuousLinearMap :=
    hfderiv
  obtain ⟨g, hg_an, hg_val, -, hg_right⟩ := truncAnalyticInverse f _ hf_an _ hi_eq
  rw [hfq0] at hg_an hg_val hg_right
  have hev : (fun p : (ℂ × ComplexSpace n) × ℂ => (g p).2) =ᶠ[nhds ((s0, X0), v0)]
      (fun p : (ℂ × ComplexSpace n) × ℂ => truncInv ρ T (M + 1) p.1.1 p.1.2 p.2) := by
    have hcont : ContinuousAt (fun p : (ℂ × ComplexSpace n) × ℂ => (g p).2) ((s0, X0), v0) :=
      (analyticAt_snd.comp hg_an).continuousAt
    have hgv : (g ((s0, X0), v0)).2 = u0 := by rw [hg_val]
    have hball : Metric.ball (0 : ℂ) (ρ / 2) ∈ nhds (g ((s0, X0), v0)).2 := by
      rw [hgv]
      exact Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith))
    have hpre := hcont.preimage_mem_nhds hball
    have hDopen : IsOpen {p : (ℂ × ComplexSpace n) × ℂ |
        ((M + 1 : ℕ) : ℝ) * ‖p.1.1‖ < c₁ ∧ p.1.2 ∈ U ∧ ‖p.2‖ < ρ / 4} := by
      have h1 : IsOpen {p : (ℂ × ComplexSpace n) × ℂ | ((M + 1 : ℕ) : ℝ) * ‖p.1.1‖ < c₁} :=
        isOpen_lt (continuous_const.mul (continuous_norm.comp (continuous_fst.comp continuous_fst)))
          continuous_const
      have h2 : IsOpen {p : (ℂ × ComplexSpace n) × ℂ | p.1.2 ∈ U} :=
        hU.preimage (continuous_snd.comp continuous_fst)
      have h3 : IsOpen {p : (ℂ × ComplexSpace n) × ℂ | ‖p.2‖ < ρ / 4} :=
        isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
      exact h1.inter (h2.inter h3)
    filter_upwards [hDopen.mem_nhds ⟨hs0, hX0, hv0⟩, hg_right, hpre] with p hpD hpg hpb
    obtain ⟨hpS, hpU, hpV⟩ := hpD
    have hb : ‖(g p).2‖ < ρ / 2 := mem_ball_zero_iff.mp (show (g p).2 ∈ Metric.ball (0 : ℂ) (ρ / 2) from hpb)
    have hfst : (g p).1 = p.1 := by
      have h := congrArg Prod.fst hpg
      rw [hf_def] at h
      exact h
    have hsnd : truncF T M (g p) = p.2 := by
      have h := congrArg Prod.snd hpg
      rw [hf_def] at h
      exact h
    have hsol : ∑ i ∈ Finset.range (M + 1), p.1.1 ^ i * T i p.1.2 (g p).2 = p.2 := by
      have h := hsnd
      unfold truncF at h
      rw [hfst] at h
      exact h
    obtain ⟨hS', hK'⟩ := trunc_numeric M hρ hC hc₁a hc₁b (norm_nonneg p.1.1) hpS
    have hex := trunc_exists hρ T han hbd h0 M p.1.1 hpU hK' hS' hpV
    obtain ⟨hn, hsum⟩ := truncInv_spec ρ T (M + 1) p.1.1 p.1.2 p.2 hex
    have hn' : ‖truncInv ρ T (M + 1) p.1.1 p.1.2 p.2‖ < ρ / 2 := by linarith
    exact (trunc_unique hρ T han hbd h0 M p.1.1 hpU hK' hn' hb hsum hsol).symm
  exact (analyticAt_snd.comp hg_an).congr hev

/-- The truncated family `u ↦ ∑_{i<N} sⁱ T i X u` has an analytic inverse on `N |s| < c₁`, unique in `ball 0 (ρ/2)`.
Proof sketch: Cauchy: `‖∂_u T i X u‖ ≤ 2 C^{i+1} i! / ρ` on `ball 0 (ρ/2)`; with `c₁ := ρ / (64 C²)` and `N |s| < c₁`,
`∑_{1 ≤ i < N} |s|^i 2 C^{i+1} i!/ρ ≤ 1/4` and `∑_{1 ≤ i < N} |s|^i C^{i+1} i! ≤ ρ/16` (`i! |s|^i ≤ (N|s|)^i`), so
`u ↦ v - ∑_{1≤i<N} sⁱ T i X u` maps `closedBall 0 (3ρ/8)` into itself and is a `1/4`-contraction (`ContractingWith.fixedPoint`
or Banach); uniqueness on `ball 0 (ρ/2)` by the same Lipschitz bound. Analyticity: the analytic inverse function theorem
for `(s, X, u) ↦ (s, X, ∑_{i<N} sⁱ T i X u)` at each point (`∂_u` within `1/4` of `1`), as in
`exists_lateral_inverse` (`Pending/LateralInverse.lean`, `analytic_inverse_at`, `lateralSliceEquiv`), and uniqueness to identify
the local inverse with `W N`. Source: `06-additive.tex:285–294,351–364`. -/
theorem exists_truncated_inverse {n : ℕ} {U : Set (ComplexSpace n)} (hU : IsOpen U) {ρ C : ℝ}
    (hρ : 0 < ρ) (hC : 1 ≤ C) (T : ℕ → ComplexSpace n → ℂ → ℂ)
    (han : ∀ i, AnalyticOnNhd ℂ (fun p : ComplexSpace n × ℂ => T i p.1 p.2) (U ×ˢ Metric.ball 0 ρ))
    (hbd : ∀ i X u, X ∈ U → ‖u‖ < ρ → ‖T i X u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (h0 : ∀ X u, X ∈ U → ‖u‖ < ρ → T 0 X u = u) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ W : ℕ → ℂ → ComplexSpace n → ℂ → ℂ, ∀ N : ℕ, 1 ≤ N →
      AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace n × ℂ => W N p.1 p.2.1 p.2.2)
        {p | (N : ℝ) * ‖p.1‖ < c₁ ∧ p.2.1 ∈ U ∧ ‖p.2.2‖ < ρ / 4} ∧
      ∀ (s : ℂ) (X : ComplexSpace n) (v : ℂ), (N : ℝ) * ‖s‖ < c₁ → X ∈ U → ‖v‖ < ρ / 4 →
        ‖W N s X v‖ < ρ / 2 ∧ ∑ i ∈ Finset.range N, s ^ i * T i X (W N s X v) = v ∧
        ∀ u : ℂ, ‖u‖ < ρ / 2 → ∑ i ∈ Finset.range N, s ^ i * T i X u = v → u = W N s X v := by
  have hC0 : 0 < C := by linarith
  have hc₁pos : 0 < min (ρ / (64 * C ^ 2)) (1 / (2 * C)) :=
    lt_min (div_pos hρ (mul_pos (by norm_num) (pow_pos hC0 2)))
      (div_pos one_pos (mul_pos two_pos hC0))
  have hc1a : min (ρ / (64 * C ^ 2)) (1 / (2 * C)) ≤ ρ / (64 * C ^ 2) := min_le_left _ _
  have hc1b : min (ρ / (64 * C ^ 2)) (1 / (2 * C)) ≤ 1 / (2 * C) := min_le_right _ _
  refine ⟨min (ρ / (64 * C ^ 2)) (1 / (2 * C)), hc₁pos, fun N s X v => truncInv ρ T N s X v, ?_⟩
  intro N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨hpS, hpU, hpV⟩ := hp
    have hq : AnalyticAt ℂ (fun p : ℂ × ComplexSpace n × ℂ => ((p.1, p.2.1), p.2.2)) p :=
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
        (analyticAt_snd.comp analyticAt_snd)
    have hA := trunc_analytic_at hU hρ hC hc1a hc1b T han hbd h0 M
      (p0 := ((p.1, p.2.1), p.2.2)) ⟨hpS, hpU, hpV⟩
    exact AnalyticAt.comp
      (g := fun p' : (ℂ × ComplexSpace n) × ℂ => truncInv ρ T (M + 1) p'.1.1 p'.1.2 p'.2)
      (f := fun p : ℂ × ComplexSpace n × ℂ => ((p.1, p.2.1), p.2.2)) hA hq
  · intro s X v hs hX hv
    try dsimp only
    obtain ⟨hS, hK⟩ := trunc_numeric M hρ hC hc1a hc1b (norm_nonneg s) hs
    have hex := trunc_exists hρ T han hbd h0 M s hX hK hS hv
    obtain ⟨hn, hsum⟩ := truncInv_spec ρ T (M + 1) s X v hex
    have hn' : ‖truncInv ρ T (M + 1) s X v‖ < ρ / 2 := by linarith
    refine ⟨by linarith, hsum, fun u hu hsu => ?_⟩
    exact trunc_unique hρ T han hbd h0 M s hX hK hu hn' hsu hsum

end Hilbert16.AdditiveA
