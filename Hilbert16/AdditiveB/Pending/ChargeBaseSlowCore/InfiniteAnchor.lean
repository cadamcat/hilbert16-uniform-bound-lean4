import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.SmallTaylorCauchy
import Hilbert16.OneRateLayers.Pending.SmallTaylorExpansion
/-! # Infinite-anchor profile expansion of the fringe coefficients of a slow expansion -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner chargeArguments chargeSeries
  chargeProfileSum chargeTail)
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeExpansion

variable {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}

/-- A function holomorphic on a ball is Lipschitz on a closed sub-ball of radius `s < ρ`, with constant
`2 M / (ρ - s)`, where `M` bounds it on the ball. The argument is the one of `lipschitz_on_half_ball`, with the
Cauchy discs of radius `(ρ - s) / 2`. -/
private theorem lipschitz_sub_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (c : E) {ρ M s : ℝ} (hρ : 0 < ρ) (hs0 : 0 ≤ s) (hs : s < ρ)
    (hd : DifferentiableOn ℂ f (Metric.ball c ρ))
    (hM : ∀ x ∈ Metric.ball c ρ, ‖f x‖ ≤ M) {u u' : E}
    (hu : u ∈ Metric.closedBall c s) (hu' : u' ∈ Metric.closedBall c s) :
    ‖f u - f u'‖ ≤ 2 * M / (ρ - s) * ‖u - u'‖ := by
  by_cases hv : u - u' = 0
  · have huu : u = u' := sub_eq_zero.mp hv
    simp [huu]
  set v : E := u - u' with hv_def
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvne : ‖v‖ ≠ 0 := hvpos.ne'
  have hρs : ρ - s ≠ 0 := (sub_pos.mpr hs).ne'
  set δ : ℝ := (ρ - s) / 2 with hδ_def
  have hδpos : 0 < δ := by rw [hδ_def]; linarith
  have hδv : δ / ‖v‖ * ‖v‖ = δ := by field_simp
  have hsv : ∀ x : ℝ, (x : ℂ) • v = x • v := fun x =>
    (RCLike.real_smul_eq_coe_smul (K := ℂ) x v).symm
  -- the real segment from `u'` to `u` stays in the closed sub-ball
  have hseg : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → u' + (x : ℂ) • v ∈ Metric.closedBall c s := by
    intro x hx0 hx1
    have hconv := (convex_closedBall c s).add_smul_sub_mem hu' hu
      (⟨hx0, hx1⟩ : x ∈ Set.Icc (0 : ℝ) 1)
    rw [hsv x]
    exact hconv
  -- holomorphy of the restriction to the complex line
  have hline : ∀ t : ℂ, u' + t • v ∈ Metric.ball c ρ →
      DifferentiableAt ℂ (fun t : ℂ => f (u' + t • v)) t := by
    intro t ht
    have hlin : HasDerivAt (fun t : ℂ => u' + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add u'
    exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds ht)).comp t hlin.differentiableAt
  -- discs of radius `δ / ‖v‖` around a segment point stay in the ball
  have hnear : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ t : ℂ, ‖t - x‖ ≤ δ / ‖v‖ →
      u' + t • v ∈ Metric.ball c ρ := by
    intro x hx0 hx1 t ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hs' := hseg x hx0 hx1
    rw [Metric.mem_closedBall, dist_eq_norm] at hs'
    have key : u' + t • v - c = (u' + (x : ℂ) • v - c) + (t - x) • v := by
      rw [sub_smul]
      abel
    rw [key]
    calc ‖(u' + (x : ℂ) • v - c) + (t - x) • v‖
        ≤ ‖u' + (x : ℂ) • v - c‖ + ‖(t - x) • v‖ := norm_add_le _ _
      _ ≤ s + δ / ‖v‖ * ‖v‖ := by
          rw [norm_smul]
          exact add_le_add hs' (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
      _ < ρ := by
          rw [hδv, hδ_def]
          linarith
  -- Cauchy estimate for the derivative along the line at segment points
  have hcauchy : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ‖deriv (fun t : ℂ => f (u' + t • v)) (x : ℂ)‖ ≤ M / (δ / ‖v‖) := by
    intro x hx0 hx1
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (div_pos hδpos hvpos)
    · apply DifferentiableOn.diffContOnCl
      intro t ht
      apply DifferentiableAt.differentiableWithinAt
      apply hline
      apply hnear x hx0 hx1 t
      have ht' := Metric.closure_ball_subset_closedBall ht
      rw [Metric.mem_closedBall, dist_eq_norm] at ht'
      exact ht'
    · intro z hz
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      exact hM _ (hnear x hx0 hx1 z hz.le)
  -- the restriction to the real segment is differentiable
  have hreal : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      HasDerivAt (fun y : ℝ => f (u' + (y : ℂ) • v)) (deriv (fun t : ℂ => f (u' + t • v)) (x : ℂ)) x := by
    intro x hx0 hx1
    have hmem : u' + (x : ℂ) • v ∈ Metric.ball c ρ :=
      hnear x hx0 hx1 (x : ℂ) (by rw [sub_self, norm_zero]; exact (div_pos hδpos hvpos).le)
    exact (hline (x : ℂ) hmem).hasDerivAt.comp_ofReal
  -- mean value inequality on `[0, 1]`
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun y : ℝ => f (u' + (y : ℂ) • v)) (s := Set.Icc (0 : ℝ) 1)
    (C := M / (δ / ‖v‖))
    (fun x hx => (hreal x hx.1 hx.2).differentiableAt)
    (fun x hx => by
      rw [(hreal x hx.1 hx.2).deriv]
      exact hcauchy x hx.1 hx.2)
    (convex_Icc 0 1) (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have e1 : u' + ((1 : ℝ) : ℂ) • v = u := by simp [hv_def]
  have e0 : u' + ((0 : ℝ) : ℂ) • v = u' := by simp
  simp only [e1, e0, sub_zero, norm_one, mul_one] at hmv
  calc ‖f u - f u'‖ ≤ M / (δ / ‖v‖) := hmv
    _ = 2 * M / (ρ - s) * ‖v‖ := by
        rw [hδ_def]
        field_simp

/-- Geometric sum over pairs: `∑_{k,j} y ^ k y ^ j = (1 - y)⁻¹ ^ 2` for `0 ≤ y < 1`. -/
private theorem pair_geometric_hasSum {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    HasSum (fun p : ℕ × ℕ => y ^ p.1 * y ^ p.2) ((1 - y)⁻¹ * (1 - y)⁻¹) := by
  have hg : HasSum (fun n : ℕ => y ^ n) (1 - y)⁻¹ := hasSum_geometric_of_lt_one hy0 hy1
  exact hg.mul hg (Summable.mul_of_nonneg hg.summable hg.summable
    (fun n => pow_nonneg hy0 n) (fun n => pow_nonneg hy0 n))

/-- For `0 ≤ x ≤ 2 / 3` and `N ≤ n`: `x ^ n ≤ x ^ N * ((3 / 2) ^ N * (2 / 3) ^ n)`. -/
private theorem pow_tail_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 / 3) {N n : ℕ} (hn : N ≤ n) :
    x ^ n ≤ x ^ N * ((3 / 2 : ℝ) ^ N * (2 / 3 : ℝ) ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : (3 / 2 : ℝ) ^ N * (2 / 3 : ℝ) ^ N = 1 := by
    rw [← mul_pow]; norm_num
  have h2 : x ^ m ≤ (2 / 3 : ℝ) ^ m := pow_le_pow_left₀ hx0 hx m
  have h3 : (3 / 2 : ℝ) ^ N * (2 / 3 : ℝ) ^ (N + m) = (2 / 3 : ℝ) ^ m := by
    rw [pow_add, show (3 / 2 : ℝ) ^ N * ((2 / 3 : ℝ) ^ N * (2 / 3 : ℝ) ^ m)
      = ((3 / 2 : ℝ) ^ N * (2 / 3 : ℝ) ^ N) * (2 / 3 : ℝ) ^ m by ring, h1, one_mul]
  rw [h3, pow_add]
  exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hx0 N)

/-- If `F` has sum `O` and `‖F (k, j)‖ ≤ M x ^ (k + j)`, then the difference between `O` and the
total-degree partial sum `∑_{k + j < N} F (k, j)` is at most `9 (3/2)^N M x^N`. -/
private theorem pair_tail_bound {x M : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 / 3) (hM : 0 ≤ M)
    {F : ℕ × ℕ → ℂ} {O : ℂ} (hF : HasSum F O)
    (hbd : ∀ p : ℕ × ℕ, ‖F p‖ ≤ M * x ^ (p.1 + p.2)) (N : ℕ) :
    ‖O - ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), F (k, j)‖ ≤
      9 * (3 / 2 : ℝ) ^ N * M * x ^ N := by
  set ind : ℕ × ℕ → ℂ := fun p => if p.1 + p.2 < N then F p else 0 with hind_def
  have hsupp : ∀ p ∉ Finset.range N ×ˢ Finset.range N, ind p = 0 := by
    rintro ⟨k, j⟩ hp
    have hnot : ¬ (k + j < N) := by
      intro h
      apply hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    simp [hind_def, hnot]
  have hind : HasSum ind (∑ p ∈ Finset.range N ×ˢ Finset.range N, ind p) :=
    hasSum_sum_of_ne_finset_zero hsupp
  have hval : ∑ p ∈ Finset.range N ×ˢ Finset.range N, ind p =
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), F (k, j) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hfilt : (Finset.range N).filter (fun j => k + j < N) = Finset.range (N - k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← hfilt, Finset.sum_filter]
  have hF' : HasSum (fun p => F p - ind p) (O - ∑ p ∈ Finset.range N ×ˢ Finset.range N, ind p) :=
    hF.sub hind
  rw [hval] at hF'
  have hgeo : HasSum (fun p : ℕ × ℕ =>
      (M * x ^ N * (3 / 2 : ℝ) ^ N) * ((2 / 3 : ℝ) ^ p.1 * (2 / 3 : ℝ) ^ p.2))
      ((M * x ^ N * (3 / 2 : ℝ) ^ N) * ((1 - 2 / 3 : ℝ)⁻¹ * (1 - 2 / 3 : ℝ)⁻¹)) :=
    (pair_geometric_hasSum (y := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left _
  have h9 : (1 - 2 / 3 : ℝ)⁻¹ * (1 - 2 / 3 : ℝ)⁻¹ = 9 := by norm_num
  have hval2 : (M * x ^ N * (3 / 2 : ℝ) ^ N) * ((1 - 2 / 3 : ℝ)⁻¹ * (1 - 2 / 3 : ℝ)⁻¹) =
      9 * (3 / 2 : ℝ) ^ N * M * x ^ N := by
    rw [h9]; ring
  rw [hval2] at hgeo
  have hle : ∀ p : ℕ × ℕ, ‖F p - ind p‖ ≤
      (M * x ^ N * (3 / 2 : ℝ) ^ N) * ((2 / 3 : ℝ) ^ p.1 * (2 / 3 : ℝ) ^ p.2) := by
    rintro ⟨k, j⟩
    have hpos : 0 ≤ (M * x ^ N * (3 / 2 : ℝ) ^ N) * ((2 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ j) := by
      have hMx : 0 ≤ M * x ^ N * (3 / 2 : ℝ) ^ N :=
        mul_nonneg (mul_nonneg hM (pow_nonneg hx0 N)) (pow_nonneg (by norm_num) N)
      exact mul_nonneg hMx (mul_nonneg (pow_nonneg (by norm_num) k) (pow_nonneg (by norm_num) j))
    by_cases h : N ≤ k + j
    · have hnot : ¬ (k + j < N) := by omega
      have e : F (k, j) - ind (k, j) = F (k, j) := by simp [hind_def, hnot]
      rw [e]
      calc ‖F (k, j)‖ ≤ M * x ^ (k + j) := hbd (k, j)
        _ ≤ M * (x ^ N * ((3 / 2 : ℝ) ^ N * (2 / 3 : ℝ) ^ (k + j))) :=
            mul_le_mul_of_nonneg_left (pow_tail_le hx0 hx h) hM
        _ = (M * x ^ N * (3 / 2 : ℝ) ^ N) * ((2 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ j) := by
            rw [pow_add]; ring
    · have hlt : k + j < N := by omega
      have e : F (k, j) - ind (k, j) = 0 := by simp [hind_def, hlt]
      rw [e, norm_zero]
      exact hpos
  exact hF'.norm_le_of_bounded hgeo hle

/-- The two-variable Taylor tail of a function analytic and bounded on a polydisc. -/
private theorem taylor_tail_pair {a : ℕ} (f : (Fin 2 → ℂ) × ComplexSpace a → ℂ) (w : ComplexSpace a)
    {ρT M : ℝ} (hρT : 0 < ρT) (hM : 0 ≤ M)
    (hf : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ i, ‖y.1 i‖ ≤ ρT) →
      AnalyticAt ℂ f y ∧ ‖f y‖ ≤ M)
    (z t : ℂ) (hρ : max ‖z‖ ‖t‖ ≤ 2 / 3 * ρT) (N : ℕ) :
    ‖f (![z, t], w) - ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k),
        smallTaylorCoeff f ((0 : Fin 2 → ℂ), w) ![k, j] * z ^ k * t ^ j‖ ≤
      9 * (3 / 2 : ℝ) ^ N * M * (max ‖z‖ ‖t‖ / ρT) ^ N := by
  have hz : ‖z‖ ≤ max ‖z‖ ‖t‖ := le_max_left _ _
  have ht : ‖t‖ ≤ max ‖z‖ ‖t‖ := le_max_right _ _
  have hρ0 : 0 ≤ max ‖z‖ ‖t‖ := le_trans (norm_nonneg z) hz
  have hρlt : max ‖z‖ ‖t‖ < ρT := by
    have : (2 / 3 : ℝ) * ρT < ρT := by linarith
    linarith
  have hcoef : ∀ k j : ℕ, ‖smallTaylorCoeff f ((0 : Fin 2 → ℂ), w) ![k, j]‖ ≤ M / ρT ^ (k + j) := by
    intro k j
    have h := Hilbert16.OneRateLayers.smallTaylorCoeff_norm_le_polydisc
      (c := ((0 : Fin 2 → ℂ), w)) hρT
      (fun y hy hn => hf y hy (fun i => by simpa using hn i)) (![k, j] : Fin 2 → ℕ)
    have hs : ∑ i : Fin 2, (![k, j] : Fin 2 → ℕ) i = k + j := by
      simp [Fin.sum_univ_two]
    rw [hs] at h
    exact h
  have hh : ∀ i, ‖(![z, t] : Fin 2 → ℂ) i‖ < ρT := by
    intro i
    fin_cases i
    · show ‖z‖ < ρT
      linarith
    · show ‖t‖ < ρT
      linarith
  have H := Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc
    (c := ((0 : Fin 2 → ℂ), w)) (ρ := ρT) hρT
    (fun y hy hn => (hf y hy (fun i => by simpa using hn i)).1) hh
  have hvec : ∀ β : Fin 2 → ℕ, (![β 0, β 1] : Fin 2 → ℕ) = β := by
    intro β
    funext i
    fin_cases i <;> rfl
  have hH2 : HasSum (fun p : ℕ × ℕ =>
      smallTaylorCoeff f ((0 : Fin 2 → ℂ), w) ![p.1, p.2] * z ^ p.1 * t ^ p.2)
      (f (![z, t], w)) := by
    rw [← (finTwoArrowEquiv ℕ).hasSum_iff]
    convert H using 1
    · funext β
      show smallTaylorCoeff f ((0 : Fin 2 → ℂ), w) ![β 0, β 1] * z ^ (β 0) * t ^ (β 1) = _
      rw [hvec β, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp
  have hx0 : 0 ≤ max ‖z‖ ‖t‖ / ρT := div_nonneg hρ0 hρT.le
  have hx : max ‖z‖ ‖t‖ / ρT ≤ 2 / 3 := by
    rw [div_le_iff₀ hρT]
    linarith
  have hbd : ∀ p : ℕ × ℕ,
      ‖smallTaylorCoeff f ((0 : Fin 2 → ℂ), w) ![p.1, p.2] * z ^ p.1 * t ^ p.2‖ ≤
        M * (max ‖z‖ ‖t‖ / ρT) ^ (p.1 + p.2) := by
    rintro ⟨k, j⟩
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 := hcoef k j
    have h2 : ‖z‖ ^ k ≤ (max ‖z‖ ‖t‖) ^ k := pow_le_pow_left₀ (norm_nonneg z) hz k
    have h3 : ‖t‖ ^ j ≤ (max ‖z‖ ‖t‖) ^ j := pow_le_pow_left₀ (norm_nonneg t) ht j
    have hMρ : 0 ≤ M / ρT ^ (k + j) := div_nonneg hM (pow_nonneg hρT.le _)
    calc ‖smallTaylorCoeff f ((0 : Fin 2 → ℂ), w) ![k, j]‖ * ‖z‖ ^ k * ‖t‖ ^ j
        ≤ (M / ρT ^ (k + j)) * (max ‖z‖ ‖t‖) ^ k * (max ‖z‖ ‖t‖) ^ j :=
          mul_le_mul (mul_le_mul h1 h2 (pow_nonneg (norm_nonneg z) _) hMρ) h3
            (pow_nonneg (norm_nonneg t) _) (mul_nonneg hMρ (pow_nonneg hρ0 _))
      _ = M * (max ‖z‖ ‖t‖ / ρT) ^ (k + j) := by
          rw [div_pow]
          ring
  exact pair_tail_bound hx0 hx hM hH2 hbd N

/-- A one-variable power series whose sum is bounded by `L ‖z‖ ^ K` near `0` has zero coefficients
below `K`: each coefficient `c n` with `n < K` is forced to vanish by letting `z → 0` in the tail estimate. -/
private theorem one_dim_coeff_eq_zero_of_bound {c : ℕ → ℂ} {f : ℂ → ℂ} {ρ L : ℝ} {K : ℕ} (hρ : 0 < ρ)
    (hsum : ∀ z : ℂ, ‖z‖ < ρ → HasSum (fun n => c n * z ^ n) (f z))
    (hbd : ∀ z : ℂ, ‖z‖ < ρ → ‖f z‖ ≤ L * ‖z‖ ^ K) :
    ∀ n, n < K → c n = 0 := by
  have hρ2 : (0 : ℝ) < ρ / 2 := by linarith
  -- the coefficients are bounded at the radius `ρ / 2`
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ k : ℕ, ‖c k‖ * (ρ / 2) ^ k ≤ B := by
    have hs := hsum ((ρ / 2 : ℝ) : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hρ2.le]; linarith)
    have ht := (hs.summable.tendsto_atTop_zero).norm
    rw [norm_zero] at ht
    obtain ⟨B, hBu⟩ := (show Filter.Tendsto (fun k => ‖c k * ((ρ / 2 : ℝ) : ℂ) ^ k‖) Filter.atTop
      (nhds 0) from ht).bddAbove_range
    refine ⟨B, fun k => ?_⟩
    have h := hBu (Set.mem_range_self k)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ2.le] at h
    exact h
  have hB0 : 0 ≤ B := le_trans (by simpa using norm_nonneg (c 0)) (hB 0)
  -- the tail estimate for `‖z‖ ≤ ρ / 4`
  have key : ∀ n, n < K → (∀ m, m < n → c m = 0) → c n = 0 := by
    intro n hnK hlow
    have htail : ∀ z : ℂ, ‖z‖ < ρ → ‖z‖ ≤ ρ / 4 →
        ‖c n‖ * ‖z‖ ^ n ≤ L * ‖z‖ ^ K + 2 * B * (‖z‖ / (ρ / 2)) ^ (n + 1) := by
      intro z hz hz4
      set x : ℝ := ‖z‖ / (ρ / 2) with hx_def
      have hx0 : 0 ≤ x := div_nonneg (norm_nonneg z) hρ2.le
      have hx : x ≤ 1 / 2 := by
        rw [hx_def, div_le_iff₀ hρ2]
        linarith
      have hzx : ‖z‖ = x * (ρ / 2) := by
        rw [hx_def]
        field_simp
      have hS : HasSum (fun m : ℕ => c (m + (n + 1)) * z ^ (m + (n + 1)))
          (f z - c n * z ^ n) := by
        have h1 := (hasSum_nat_add_iff' (n + 1)).mpr (hsum z hz)
        have hlow' : ∑ i ∈ Finset.range (n + 1), c i * z ^ i = c n * z ^ n := by
          rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
            rw [hlow i (Finset.mem_range.mp hi), zero_mul]), zero_add]
        rw [hlow'] at h1
        exact h1
      have hdom : HasSum (fun m : ℕ => (B * x ^ (n + 1)) * x ^ m)
          ((B * x ^ (n + 1)) * (1 - x)⁻¹) :=
        (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left _
      have hterm : ∀ m : ℕ, ‖c (m + (n + 1)) * z ^ (m + (n + 1))‖ ≤ (B * x ^ (n + 1)) * x ^ m := by
        intro m
        have e : ‖c (m + (n + 1)) * z ^ (m + (n + 1))‖ =
            ‖c (m + (n + 1))‖ * ‖z‖ ^ (m + (n + 1)) := by
          rw [norm_mul, norm_pow]
        rw [e, hzx, mul_pow]
        calc ‖c (m + (n + 1))‖ * (x ^ (m + (n + 1)) * (ρ / 2) ^ (m + (n + 1)))
            = (‖c (m + (n + 1))‖ * (ρ / 2) ^ (m + (n + 1))) * x ^ (m + (n + 1)) := by ring
          _ ≤ B * x ^ (m + (n + 1)) :=
            mul_le_mul_of_nonneg_right (hB _) (pow_nonneg hx0 _)
          _ = (B * x ^ (n + 1)) * x ^ m := by ring
      have hnorm : ‖f z - c n * z ^ n‖ ≤ (B * x ^ (n + 1)) * (1 - x)⁻¹ :=
        hS.norm_le_of_bounded hdom hterm
      have hinv : (1 - x)⁻¹ ≤ 2 := by
        have h2 : (1 / 2 : ℝ) ≤ 1 - x := by linarith
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h2
        norm_num at this
        exact this
      have hBx : 0 ≤ B * x ^ (n + 1) := mul_nonneg hB0 (pow_nonneg hx0 _)
      have hfz := hbd z hz
      have hsplit : c n * z ^ n = f z - (f z - c n * z ^ n) := by ring
      have hcn : ‖c n‖ * ‖z‖ ^ n ≤ L * ‖z‖ ^ K + 2 * B * x ^ (n + 1) := by
        rw [← norm_pow, ← norm_mul, hsplit]
        calc ‖f z - (f z - c n * z ^ n)‖ ≤ ‖f z‖ + ‖f z - c n * z ^ n‖ := norm_sub_le _ _
          _ ≤ L * ‖z‖ ^ K + (B * x ^ (n + 1)) * 2 := by
              refine add_le_add hfz (hnorm.trans ?_)
              exact mul_le_mul_of_nonneg_left hinv hBx
          _ = L * ‖z‖ ^ K + 2 * B * x ^ (n + 1) := by ring
      rw [hx_def] at hcn ⊢
      exact hcn
    -- the estimate at real points
    have hε : ∀ ε : ℝ, 0 < ε → ε ≤ ρ / 4 →
        ‖c n‖ ≤ L * ε ^ (K - n) + 2 * B / (ρ / 2) ^ (n + 1) * ε := by
      intro ε hε0 hε4
      have hz : ‖((ε : ℝ) : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε0.le]
      have h := htail ((ε : ℝ) : ℂ) (by rw [hz]; linarith) (by rw [hz]; exact hε4)
      rw [hz] at h
      have hKn : ε ^ K = ε ^ (K - n) * ε ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hnK.le]
      have e : (L * ε ^ (K - n) + 2 * B / (ρ / 2) ^ (n + 1) * ε) * ε ^ n =
          L * ε ^ K + 2 * B * (ε / (ρ / 2)) ^ (n + 1) := by
        rw [hKn]
        generalize ρ / 2 = q
        ring
      have hpow : 0 < ε ^ n := pow_pos hε0 n
      refine le_of_mul_le_mul_right ?_ hpow
      rw [e]
      exact h
    -- letting `ε → 0` gives `c n = 0`
    have hlim : Filter.Tendsto (fun ε : ℝ => L * ε ^ (K - n) + 2 * B / (ρ / 2) ^ (n + 1) * ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have hcont : Continuous (fun ε : ℝ => L * ε ^ (K - n) + 2 * B / (ρ / 2) ^ (n + 1) * ε) := by
        fun_prop
      have hc1 := hcont.tendsto (0 : ℝ)
      simpa [zero_pow (show K - n ≠ 0 by omega)] using hc1
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖c n‖ ≤ L * ε ^ (K - n) + 2 * B / (ρ / 2) ^ (n + 1) * ε := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρ / 4 by linarith)] with ε hε'
      exact hε ε hε'.1 hε'.2.le
    have hle := ge_of_tendsto hlim hev
    exact norm_le_zero_iff.mp hle
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hnK
    exact key n hnK (fun m hm => ih m hm (lt_trans hm hnK))

/-- The two-variable Taylor expansion of an analytic function on a polydisc, as a sum over pairs of exponents. -/
private theorem hasSum_pair_polydisc {a : ℕ} (f : (Fin 2 → ℂ) × ComplexSpace a → ℂ) (w : ComplexSpace a)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ i, ‖y.1 i‖ ≤ ρ) → AnalyticAt ℂ f y)
    (z t : ℂ) (hz : ‖z‖ < ρ) (ht : ‖t‖ < ρ) :
    HasSum (fun p : ℕ × ℕ => smallTaylorCoeff f ((0 : Fin 2 → ℂ), w) ![p.1, p.2] * z ^ p.1 * t ^ p.2)
      (f (![z, t], w)) := by
  have hh : ∀ i, ‖(![z, t] : Fin 2 → ℂ) i‖ < ρ := by
    intro i
    fin_cases i
    · show ‖z‖ < ρ
      linarith
    · show ‖t‖ < ρ
      linarith
  have H := Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc
    (c := ((0 : Fin 2 → ℂ), w)) (ρ := ρ) hρ
    (fun y hy hn => hf y hy (fun i => by simpa using hn i)) hh
  have hvec : ∀ β : Fin 2 → ℕ, (![β 0, β 1] : Fin 2 → ℕ) = β := by
    intro β
    funext i
    fin_cases i <;> rfl
  rw [← (finTwoArrowEquiv ℕ).hasSum_iff]
  convert H using 1
  · funext β
    show smallTaylorCoeff f ((0 : Fin 2 → ℂ), w) ![β 0, β 1] * z ^ (β 0) * t ^ (β 1) = _
    rw [hvec β, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp

/-- If an analytic function on a polydisc is bounded by `L * ‖v 0‖ ^ K`, then every Taylor coefficient of
order `β` with `β 0 < K` vanishes. Route: regroup the Taylor series by the first exponent, use the
one-variable lemma in the first variable for each fixed second variable, then in the second variable. -/
private theorem smallTaylorCoeff_eq_zero_of_low_bound {a : ℕ} (D : (Fin 2 → ℂ) × ComplexSpace a → ℂ)
    (w : ComplexSpace a) {ρ L : ℝ} (K : ℕ) (hρ : 0 < ρ)
    (hD : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ i, ‖y.1 i‖ ≤ ρ) → AnalyticAt ℂ D y)
    (hbd : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ i, ‖y.1 i‖ ≤ ρ) →
      ‖D y‖ ≤ L * ‖y.1 0‖ ^ K)
    (β : Fin 2 → ℕ) (hβ : β 0 < K) :
    smallTaylorCoeff D ((0 : Fin 2 → ℂ), w) β = 0 := by
  set c : ℕ → ℕ → ℂ := fun n m => smallTaylorCoeff D ((0 : Fin 2 → ℂ), w) ![n, m] with hc
  have hdisc : ∀ s t : ℂ, ‖s‖ < ρ → ‖t‖ < ρ →
      HasSum (fun p : ℕ × ℕ => c p.1 p.2 * s ^ p.1 * t ^ p.2) (D (![s, t], w)) :=
    fun s t hs ht => hasSum_pair_polydisc D w hρ hD s t hs ht
  have hs0 : ‖((ρ / 2 : ℝ) : ℂ)‖ < ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hne : ((ρ / 2 : ℝ) : ℂ) ≠ 0 := by
    have : (ρ / 2 : ℝ) ≠ 0 := by
      have : (0 : ℝ) < ρ / 2 := by linarith
      exact this.ne'
    exact_mod_cast this
  -- the fibres in the second variable are power series with coefficients `c n m`
  have hfib : ∀ t : ℂ, ‖t‖ < ρ → ∀ n : ℕ, HasSum (fun m => c n m * t ^ m) (∑' m, c n m * t ^ m) := by
    intro t ht n
    have h1 := ((hdisc _ t hs0 ht).summable.prod_factor n).mul_left ((((ρ / 2 : ℝ) : ℂ)) ^ n)⁻¹
    have hsum : Summable (fun m => c n m * t ^ m) := by
      refine h1.congr (fun m => ?_)
      field_simp
    exact hsum.hasSum
  -- the sums over the second variable regroup the Taylor series in the first variable
  have hgroup : ∀ s t : ℂ, ‖s‖ < ρ → ‖t‖ < ρ →
      HasSum (fun n => s ^ n * ∑' m, c n m * t ^ m) (D (![s, t], w)) := by
    intro s t hs ht
    refine (hdisc s t hs ht).prod_fiberwise (fun n => ?_)
    have hfn := (hfib t ht n).mul_left (s ^ n)
    convert hfn using 1
    funext m
    simp only
    ring
  -- for fixed `t`, the first-variable coefficients vanish below `K`
  have hC : ∀ t : ℂ, ‖t‖ < ρ → ∀ n : ℕ, n < K → ∑' m, c n m * t ^ m = 0 := by
    intro t ht
    have hb : ∀ s : ℂ, ‖s‖ < ρ → ‖D (![s, t], w)‖ ≤ L * ‖s‖ ^ K := by
      intro s hs
      have h := hbd (![s, t], w) rfl (fun i => by
        fin_cases i
        · show ‖s‖ ≤ ρ
          linarith
        · show ‖t‖ ≤ ρ
          linarith)
      simpa using h
    have hlow := one_dim_coeff_eq_zero_of_bound (c := fun n => ∑' m, c n m * t ^ m)
      (f := fun s => D (![s, t], w)) (K := K) (L := L) hρ
      (fun s hs => by
        convert hgroup s t hs ht using 1
        funext n
        ring)
      hb
    exact fun n hn => hlow n hn
  -- for fixed `β 0`, the second-variable coefficients vanish below `β 1 + 1`
  have hfinal := one_dim_coeff_eq_zero_of_bound (c := fun m => c (β 0) m)
    (f := fun t => ∑' m, c (β 0) m * t ^ m) (K := β 1 + 1) (L := 0) hρ
    (fun t ht => hfib t ht (β 0))
    (fun t ht => by
      show ‖∑' m, c (β 0) m * t ^ m‖ ≤ 0 * ‖t‖ ^ (β 1 + 1)
      rw [hC t ht (β 0) hβ]
      simp)
  have hβeq : (![β 0, β 1] : Fin 2 → ℕ) = β := by
    funext i
    fin_cases i <;> rfl
  rw [← hβeq]
  exact hfinal (β 1) (Nat.lt_succ_self _)

/-- The outer series of one term is Lipschitz in its slot vector on the closed ball of radius `3 / 4` of the
outer radius, with constant `8 M / radius` where `M` is the Gevrey bound of the coefficient. -/
private theorem outer_lipschitz_slots (T : SlowChargeTerm d r θ₀ α₀ room upper) (j : ℕ) (q : ℂ)
    (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hζ : ζ ∈ Metric.ball 0 (2 * r)) (hw : w ∈ room)
    {u u' : ComplexSpace T.slots} (hu : u ∈ Metric.closedBall T.outer.center (3 / 4 * T.outer.radius))
    (hu' : u' ∈ Metric.closedBall T.outer.center (3 / 4 * T.outer.radius)) :
    ‖T.outer.outer j q ζ w u - T.outer.outer j q ζ w u'‖ ≤
      8 * (T.outer.gevrey ^ (j + 1) * (j.factorial : ℝ)) / T.outer.radius * ‖u - u'‖ := by
  have hρ := T.outer.radius_pos
  have hdiff : DifferentiableOn ℂ (fun x : ComplexSpace T.slots => T.outer.outer j q ζ w x)
      (Metric.ball T.outer.center T.outer.radius) := by
    intro x hx
    have hA := T.outer.outer_analytic j (q, ζ, w, x) ⟨hq, hζ, hw, hx⟩
    have hG' : DifferentiableAt ℂ
        (fun x : ComplexSpace T.slots => ((q, ζ, w, x) : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace T.slots))
        x :=
      (differentiableAt_const q).prodMk
        ((differentiableAt_const ζ).prodMk ((differentiableAt_const w).prodMk differentiableAt_id))
    exact ((hA.differentiableAt).comp x hG').differentiableWithinAt
  have hbound : ∀ x ∈ Metric.ball T.outer.center T.outer.radius,
      ‖T.outer.outer j q ζ w x‖ ≤ T.outer.gevrey ^ (j + 1) * (j.factorial : ℝ) :=
    fun x hx => T.outer.outer_bound j q ζ w x hq hζ hw hx
  have hL := lipschitz_sub_ball (fun x : ComplexSpace T.slots => T.outer.outer j q ζ w x)
    T.outer.center hρ (by positivity) (s := 3 / 4 * T.outer.radius) (by linarith) hdiff hbound hu hu'
  have e : 2 * (T.outer.gevrey ^ (j + 1) * (j.factorial : ℝ)) / (T.outer.radius - 3 / 4 * T.outer.radius) =
      8 * (T.outer.gevrey ^ (j + 1) * (j.factorial : ℝ)) / T.outer.radius := by
    have hne : T.outer.radius ≠ 0 := hρ.ne'
    field_simp
    ring
  rw [e] at hL
  exact hL

/-- The polynomial part of the infinite-anchor profiles of one term: a finite sum of the inner jets over
exponents `l ∈ S` with `K ≤ l` is bounded by a common constant times `‖z‖ ^ K`. -/
private theorem inner_poly_bound (T : SlowChargeTerm d r θ₀ α₀ room upper) (N : ℕ) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
      ∀ (S : Finset ℕ) (K : ℕ) (z : ℂ), S ⊆ Finset.range N → (∀ l ∈ S, K ≤ l) → ‖z‖ ≤ 1 →
        ∀ i : Fin T.slots, ‖∑ l ∈ S, (T.inner i).innerInfinite l q w * z ^ l‖ ≤ Cs * ‖z‖ ^ K := by
  choose C hC using fun p : Fin T.slots × ℕ => (T.inner p.1).innerInfinite_bound p.2
  refine ⟨∑ i : Fin T.slots, ∑ l ∈ Finset.range N, max (C (i, l)) 0,
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => le_max_right _ _)), ?_⟩
  intro q w hq hw S K z hS hK hz1 i
  have hterm : ∀ l ∈ S, ‖(T.inner i).innerInfinite l q w * z ^ l‖ ≤ max (C (i, l)) 0 * ‖z‖ ^ K := by
    intro l hl
    rw [norm_mul, norm_pow]
    have hIb : ‖(T.inner i).innerInfinite l q w‖ ≤ max (C (i, l)) 0 :=
      (hC (i, l) q w hq hw).trans (le_max_left _ _)
    have hzl : ‖z‖ ^ l ≤ ‖z‖ ^ K := pow_le_pow_of_le_one (norm_nonneg z) hz1 (hK l hl)
    exact mul_le_mul hIb hzl (pow_nonneg (norm_nonneg z) _) (le_max_right _ _)
  have hsingle : ∑ l ∈ Finset.range N, max (C (i, l)) 0 ≤
      ∑ i' : Fin T.slots, ∑ l ∈ Finset.range N, max (C (i', l)) 0 :=
    Finset.single_le_sum (f := fun i' : Fin T.slots => ∑ l ∈ Finset.range N, max (C (i', l)) 0)
      (fun i' _ => Finset.sum_nonneg (fun l _ => le_max_right _ _)) (Finset.mem_univ i)
  calc ‖∑ l ∈ S, (T.inner i).innerInfinite l q w * z ^ l‖
      ≤ ∑ l ∈ S, ‖(T.inner i).innerInfinite l q w * z ^ l‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ S, max (C (i, l)) 0 * ‖z‖ ^ K := Finset.sum_le_sum hterm
    _ = (∑ l ∈ S, max (C (i, l)) 0) * ‖z‖ ^ K := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ l ∈ Finset.range N, max (C (i, l)) 0) * ‖z‖ ^ K :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hS
          (fun l _ _ => le_max_right _ _)) (pow_nonneg (norm_nonneg z) _)
    _ ≤ (∑ i' : Fin T.slots, ∑ l ∈ Finset.range N, max (C (i', l)) 0) * ‖z‖ ^ K :=
        mul_le_mul_of_nonneg_right hsingle (pow_nonneg (norm_nonneg z) _)

/-- A uniform radius `ρ0` on which, for every order `1 ≤ K ≤ N`, the profile polynomial of the inner kernels of
one term stays within `3 / 4` of the outer radius of the slot centre. -/
private theorem good_radius (T : SlowChargeTerm d r θ₀ α₀ room upper) (N : ℕ) (hr : 0 < r) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ρ0 ≤ 1 ∧ ρ0 < 2 * r ∧ ∀ (K : ℕ) (q : ℂ) (w : ComplexSpace a), 1 ≤ K → K ≤ N →
      q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room → ∀ z : ℂ, ‖z‖ ≤ ρ0 → ∀ i : Fin T.slots,
        ‖(∑ l ∈ Finset.range K, (T.inner i).innerInfinite l q w * z ^ l) - T.outer.center i‖ ≤
          3 / 4 * T.outer.radius := by
  obtain ⟨Cs, hCs, hb⟩ := inner_poly_bound T N
  have hρr := T.outer.radius_pos
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0 : ℝ, ρ0 = min 1 (min r (T.outer.radius / (4 * (Cs + 1)))) := ⟨_, rfl⟩
  have hpos : 0 < ρ0 := by
    rw [hρ0]
    exact lt_min one_pos (lt_min hr (by positivity))
  have hle1 : ρ0 ≤ 1 := by rw [hρ0]; exact min_le_left _ _
  have hler : ρ0 ≤ r := by rw [hρ0]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hlec : ρ0 ≤ T.outer.radius / (4 * (Cs + 1)) := by
    rw [hρ0]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨ρ0, hpos, hle1, by linarith, ?_⟩
  intro K q w hK1 hKN hq hw z hz i
  have hz1 : ‖z‖ ≤ 1 := hz.trans hle1
  have hsplit : ∑ l ∈ Finset.range K, (T.inner i).innerInfinite l q w * z ^ l =
      (T.inner i).innerInfinite 0 q w + ∑ l ∈ Finset.Ico 1 K, (T.inner i).innerInfinite l q w * z ^ l := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < K)]
    simp
  have hsub : Finset.Ico 1 K ⊆ Finset.range N := fun l hl =>
    Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hl; omega)
  have hdev := hb q w hq hw (Finset.Ico 1 K) 1 z hsub (fun l hl => (Finset.mem_Ico.mp hl).1) hz1 i
  have hinf := T.infinite_mem i q w hq hw
  have hsmall : Cs * ‖z‖ ≤ T.outer.radius / 4 := by
    have h1 : Cs * ‖z‖ ≤ Cs * ρ0 := mul_le_mul_of_nonneg_left hz hCs
    have h2 : ρ0 * (4 * (Cs + 1)) ≤ T.outer.radius := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Cs + 1))).mp hlec
      linarith
    nlinarith
  rw [hsplit]
  have e : (T.inner i).innerInfinite 0 q w + ∑ l ∈ Finset.Ico 1 K, (T.inner i).innerInfinite l q w * z ^ l -
      T.outer.center i = ((T.inner i).innerInfinite 0 q w - T.outer.center i) +
        ∑ l ∈ Finset.Ico 1 K, (T.inner i).innerInfinite l q w * z ^ l := by ring
  rw [e]
  have hnorm := norm_add_le ((T.inner i).innerInfinite 0 q w - T.outer.center i)
    (∑ l ∈ Finset.Ico 1 K, (T.inner i).innerInfinite l q w * z ^ l)
  rw [pow_one] at hdev
  linarith

/-- A point of `ℂ` slot vectors lies in the ball of radius `ρ` when its slots are within `3 / 4 ρ` of the centre. -/
private theorem mem_ball_of_slots {m : ℕ} (c U : Fin m → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ i, ‖U i - c i‖ ≤ 3 / 4 * ρ) : U ∈ Metric.ball c ρ := by
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]
  intro i
  simp only [Pi.sub_apply]
  linarith [h i]

/-- The inner kernels of one term are within `Ci (‖z‖ ^ N + R⁻¹ ^ N)` of their profile polynomials
of order `N`, uniformly in the slots. -/
private theorem inner_vector_bound (T : SlowChargeTerm d r θ₀ α₀ room upper) (N : ℕ) :
    ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper →
      ‖q‖ < 2 * R → ‖z‖ < r → w ∈ room → ‖z‖ ^ d * R < 128 * ‖q‖ →
      ∀ i : Fin T.slots, ‖(T.inner i).inner R q z w -
        ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * z ^ l‖ ≤ Ci * (‖z‖ ^ N + R⁻¹ ^ N) := by
  choose C hC using fun i : Fin T.slots => (T.inner i).inner_infinite N
  refine ⟨∑ i : Fin T.slots, max (C i) 0,
    Finset.sum_nonneg (fun i _ => le_max_right _ _), ?_⟩
  intro R q z w hq hqR hz hw hcap i
  have hR : 0 < R := by linarith [norm_nonneg q]
  have hX : 0 ≤ ‖z‖ ^ N + R⁻¹ ^ N :=
    add_nonneg (pow_nonneg (norm_nonneg z) N) (pow_nonneg (inv_nonneg.mpr hR.le) N)
  have hCi : C i ≤ max (C i) 0 := le_max_left _ _
  have hsingle : max (C i) 0 ≤ ∑ i' : Fin T.slots, max (C i') 0 :=
    Finset.single_le_sum (f := fun i' : Fin T.slots => max (C i') 0)
      (fun i' _ => le_max_right _ _) (Finset.mem_univ i)
  have hb := (hC i).2 R q z w hq hqR hz hw hcap
  calc ‖(T.inner i).inner R q z w - ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * z ^ l‖
      ≤ C i * (‖z‖ ^ N + R⁻¹ ^ N) := hb
    _ ≤ max (C i) 0 * (‖z‖ ^ N + R⁻¹ ^ N) :=
        mul_le_mul_of_nonneg_right hCi hX
    _ ≤ (∑ i' : Fin T.slots, max (C i') 0) * (‖z‖ ^ N + R⁻¹ ^ N) :=
        mul_le_mul_of_nonneg_right hsingle hX

/-- The infinite-anchor slice of one term is analytic at points of the small polydisc, where the profile
polynomials stay in the ball of the outer series, and bounded there by the Gevrey bound. -/
private theorem slice_analytic_bound (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ N : ℕ) (q : ℂ)
    (ζ' : Fin 3 → ℂ) (w : ComplexSpace a) (hr : 0 < r) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hw : w ∈ room) (hζ' : ∀ i, ‖ζ' i‖ < 2 * r) {ρ0 : ℝ} (hρ0 : ρ0 < 2 * r)
    (hP : ∀ z : ℂ, ‖z‖ ≤ ρ0 → ∀ i : Fin T.slots,
      ‖(∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * z ^ l) - T.outer.center i‖ ≤
        3 / 4 * T.outer.radius)
    (y : (Fin 2 → ℂ) × ComplexSpace a) (hy : y.2 = w) (hn : ∀ i, ‖y.1 i‖ ≤ ρ0) :
    AnalyticAt ℂ (T.infiniteSlice jQ N q ζ') y ∧
      ‖T.infiniteSlice jQ N q ζ' y‖ ≤ T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) := by
  have hz0 : ‖y.1 0‖ ≤ ρ0 := hn 0
  have hz1 : ‖y.1 1‖ ≤ ρ0 := hn 1
  have hΞball : (![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by linarith)]
    intro i
    fin_cases i
    · exact lt_of_le_of_lt hz0 hρ0
    · exact lt_of_le_of_lt hz1 hρ0
    · exact hζ' 0
    · exact hζ' 1
    · exact hζ' 2
  have hc : ∀ j : Fin 2, AnalyticAt ℂ (fun y' : (Fin 2 → ℂ) × ComplexSpace a => y'.1 j) y := fun j =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).comp
      (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (ComplexSpace a))).analyticAt y
  have hΞa : AnalyticAt ℂ (fun y' : (Fin 2 → ℂ) × ComplexSpace a =>
      (![y'.1 0, y'.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ)) y := by
    refine AnalyticAt.pi (fun i => ?_)
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
  have hI : ∀ (i : Fin T.slots) (l : ℕ), AnalyticAt ℂ (fun y' : (Fin 2 → ℂ) × ComplexSpace a =>
      (T.inner i).innerInfinite l q y'.2) y := by
    intro i l
    have h' : AnalyticAt ℂ (fun p : ℂ × ComplexSpace a => (T.inner i).innerInfinite l p.1 p.2) (q, y.2) := by
      rw [hy]
      exact (T.inner i).innerInfinite_analytic l (q, w) ⟨hq, hw⟩
    exact h'.comp (f := fun y' : (Fin 2 → ℂ) × ComplexSpace a => (q, y'.2))
      (analyticAt_const.prod analyticAt_snd)
  have hUa : AnalyticAt ℂ (fun y' : (Fin 2 → ℂ) × ComplexSpace a =>
      (fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q y'.2 * y'.1 0 ^ l)) y := by
    refine AnalyticAt.pi (fun i => ?_)
    refine Finset.analyticAt_fun_sum _ (fun l _ => ?_)
    exact (hI i l).mul ((hc 0).pow l)
  have hUmem : ∀ i : Fin T.slots,
      ‖(∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q y.2 * y.1 0 ^ l) - T.outer.center i‖ ≤
        3 / 4 * T.outer.radius := by
    intro i
    rw [hy]
    exact hP (y.1 0) hz0 i
  have hUball : (fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q y.2 * y.1 0 ^ l) ∈
      Metric.ball T.outer.center T.outer.radius :=
    mem_ball_of_slots _ _ T.outer.radius_pos hUmem
  have hwy : y.2 ∈ room := by rw [hy]; exact hw
  have hG : AnalyticAt ℂ (fun y' : (Fin 2 → ℂ) × ComplexSpace a =>
      ((q, ![y'.1 0, y'.1 1, ζ' 0, ζ' 1, ζ' 2], y'.2,
        fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q y'.2 * y'.1 0 ^ l) :
          ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace T.slots)) y :=
    analyticAt_const.prod (hΞa.prod (analyticAt_snd.prod hUa))
  have hH := T.outer.outer_analytic jQ (q, ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2], y.2,
      fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q y.2 * y.1 0 ^ l)
      ⟨hq, hΞball, hwy, hUball⟩
  have hAt : AnalyticAt ℂ (T.infiniteSlice jQ N q ζ') y :=
    AnalyticAt.comp (f := fun y' : (Fin 2 → ℂ) × ComplexSpace a => ((q, ![y'.1 0, y'.1 1, ζ' 0, ζ' 1, ζ' 2], y'.2,
      fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q y'.2 * y'.1 0 ^ l) :
        ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace T.slots)) (x := y) hH hG
  exact ⟨hAt, T.outer.outer_bound jQ q _ y.2 _ hq hΞball hwy hUball⟩

/-- The Taylor coefficients of a difference of two analytic functions are the differences of the coefficients. -/
private theorem smallTaylorCoeff_sub_eq {a : ℕ} (F G : (Fin 2 → ℂ) × ComplexSpace a → ℂ)
    (w : ComplexSpace a) (hF : AnalyticAt ℂ F ((0 : Fin 2 → ℂ), w))
    (hG : AnalyticAt ℂ G ((0 : Fin 2 → ℂ), w)) (β : Fin 2 → ℕ) :
    smallTaylorCoeff (fun y => F y - G y) ((0 : Fin 2 → ℂ), w) β =
      smallTaylorCoeff F ((0 : Fin 2 → ℂ), w) β - smallTaylorCoeff G ((0 : Fin 2 → ℂ), w) β := by
  unfold smallTaylorCoeff
  have hF' : ContDiffAt ℂ (Hilbert16.OneRateLayers.multiIndexList β).length F ((0 : Fin 2 → ℂ), w) :=
    hF.contDiffAt
  have hG' : ContDiffAt ℂ (Hilbert16.OneRateLayers.multiIndexList β).length G ((0 : Fin 2 → ℂ), w) :=
    hG.contDiffAt
  rw [show (fun y => F y - G y) = F - G from rfl, iteratedFDeriv_sub_apply hF' hG']
  simp only [ContinuousMultilinearMap.sub_apply, sub_div]

/-- The infinite-anchor slices of one term at two orders `N ≥ K ≥ 1` have the same Taylor coefficients
of order `β` with `β 0 < K`: their difference is `O(‖v 0‖ ^ K)` on the polydisc, so it has no such coefficient. -/
private theorem slice_coeff_eq (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ N K : ℕ) (q : ℂ)
    (ζ' : Fin 3 → ℂ) (w : ComplexSpace a) (hr : 0 < r) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hw : w ∈ room) (hζ' : ∀ i, ‖ζ' i‖ < 2 * r) {ρ0 : ℝ} (hρpos : 0 < ρ0) (hρ1 : ρ0 ≤ 1)
    (hρ0 : ρ0 < 2 * r)
    (hP : ∀ K' : ℕ, 1 ≤ K' → K' ≤ N → ∀ z : ℂ, ‖z‖ ≤ ρ0 → ∀ i : Fin T.slots,
      ‖(∑ l ∈ Finset.range K', (T.inner i).innerInfinite l q w * z ^ l) - T.outer.center i‖ ≤
        3 / 4 * T.outer.radius)
    {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ (S : Finset ℕ) (K' : ℕ) (z : ℂ), S ⊆ Finset.range N → (∀ l ∈ S, K' ≤ l) → ‖z‖ ≤ 1 →
      ∀ i : Fin T.slots, ‖∑ l ∈ S, (T.inner i).innerInfinite l q w * z ^ l‖ ≤ Cs * ‖z‖ ^ K')
    (hK1 : 1 ≤ K) (hKN : K ≤ N) (β : Fin 2 → ℕ) (hβ : β 0 < K) :
    smallTaylorCoeff (T.infiniteSlice jQ N q ζ') ((0 : Fin 2 → ℂ), w) β =
      smallTaylorCoeff (T.infiniteSlice jQ K q ζ') ((0 : Fin 2 → ℂ), w) β := by
  have hN1 : 1 ≤ N := le_trans hK1 hKN
  have hPN : ∀ z : ℂ, ‖z‖ ≤ ρ0 → ∀ i : Fin T.slots,
      ‖(∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * z ^ l) - T.outer.center i‖ ≤
        3 / 4 * T.outer.radius := fun z hz i => hP N hN1 le_rfl z hz i
  have hPK : ∀ z : ℂ, ‖z‖ ≤ ρ0 → ∀ i : Fin T.slots,
      ‖(∑ l ∈ Finset.range K, (T.inner i).innerInfinite l q w * z ^ l) - T.outer.center i‖ ≤
        3 / 4 * T.outer.radius := fun z hz i => hP K hK1 hKN z hz i
  have hΞ : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, (∀ i, ‖y.1 i‖ ≤ ρ0) →
      (![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) := by
    intro y hn
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by linarith)]
    intro i
    fin_cases i
    · exact lt_of_le_of_lt (hn 0) hρ0
    · exact lt_of_le_of_lt (hn 1) hρ0
    · exact hζ' 0
    · exact hζ' 1
    · exact hζ' 2
  -- the difference of the two slices is bounded by `L ‖v 0‖ ^ K`
  have hbd : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ i, ‖y.1 i‖ ≤ ρ0) →
      ‖(fun y : (Fin 2 → ℂ) × ComplexSpace a => T.infiniteSlice jQ N q ζ' y -
          T.infiniteSlice jQ K q ζ' y) y‖ ≤
        (8 * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) / T.outer.radius * Cs) * ‖y.1 0‖ ^ K := by
    intro y hy hn
    have hz : ‖y.1 0‖ ≤ ρ0 := hn 0
    have hz1 : ‖y.1 0‖ ≤ 1 := hz.trans hρ1
    have hΞb := hΞ y hn
    have hUN : ∀ i : Fin T.slots,
        ‖(∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * y.1 0 ^ l) - T.outer.center i‖ ≤
          3 / 4 * T.outer.radius := fun i => hPN (y.1 0) hz i
    have hUK : ∀ i : Fin T.slots,
        ‖(∑ l ∈ Finset.range K, (T.inner i).innerInfinite l q w * y.1 0 ^ l) - T.outer.center i‖ ≤
          3 / 4 * T.outer.radius := fun i => hPK (y.1 0) hz i
    have hrad : (0 : ℝ) ≤ 3 / 4 * T.outer.radius := by linarith [T.outer.radius_pos]
    have hUNb : (fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * y.1 0 ^ l) ∈
        Metric.closedBall T.outer.center (3 / 4 * T.outer.radius) := by
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hrad]
      intro i
      simp only [Pi.sub_apply]
      exact hUN i
    have hUKb : (fun i : Fin T.slots => ∑ l ∈ Finset.range K, (T.inner i).innerInfinite l q w * y.1 0 ^ l) ∈
        Metric.closedBall T.outer.center (3 / 4 * T.outer.radius) := by
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hrad]
      intro i
      simp only [Pi.sub_apply]
      exact hUK i
    have hL := outer_lipschitz_slots T jQ q _ w hq hΞb hw hUNb hUKb
    have hdiff : ‖(fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * y.1 0 ^ l) -
        (fun i : Fin T.slots => ∑ l ∈ Finset.range K, (T.inner i).innerInfinite l q w * y.1 0 ^ l)‖ ≤
        Cs * ‖y.1 0‖ ^ K := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCs0 (pow_nonneg (norm_nonneg _) _))]
      intro i
      simp only [Pi.sub_apply]
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun l => (T.inner i).innerInfinite l q w * y.1 0 ^ l) hKN
      have hIco : ∑ l ∈ Finset.Ico K N, (T.inner i).innerInfinite l q w * y.1 0 ^ l =
          (∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * y.1 0 ^ l) -
            ∑ l ∈ Finset.range K, (T.inner i).innerInfinite l q w * y.1 0 ^ l := by
        rw [← hsplit]
        ring
      rw [← hIco]
      exact hCs (Finset.Ico K N) K (y.1 0) (fun l hl => Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2)
        (fun l hl => (Finset.mem_Ico.mp hl).1) hz1 i
    have hΦN : T.infiniteSlice jQ N q ζ' y = T.outer.outer jQ q ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] w
        (fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * y.1 0 ^ l) := by
      unfold SlowChargeTerm.infiniteSlice
      rw [hy]
    have hΦK : T.infiniteSlice jQ K q ζ' y = T.outer.outer jQ q ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] w
        (fun i : Fin T.slots => ∑ l ∈ Finset.range K, (T.inner i).innerInfinite l q w * y.1 0 ^ l) := by
      unfold SlowChargeTerm.infiniteSlice
      rw [hy]
    show ‖T.infiniteSlice jQ N q ζ' y - T.infiniteSlice jQ K q ζ' y‖ ≤ _
    rw [hΦN, hΦK]
    have hK0 : 0 ≤ 8 * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) / T.outer.radius :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (le_trans zero_le_one T.outer.one_le_gevrey) _) (Nat.cast_nonneg _))) T.outer.radius_pos.le
    calc _ ≤ 8 * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) / T.outer.radius *
            ‖(fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * y.1 0 ^ l) -
              (fun i : Fin T.slots => ∑ l ∈ Finset.range K, (T.inner i).innerInfinite l q w * y.1 0 ^ l)‖ := hL
      _ ≤ 8 * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) / T.outer.radius *
            (Cs * ‖y.1 0‖ ^ K) := mul_le_mul_of_nonneg_left hdiff hK0
      _ = (8 * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) / T.outer.radius * Cs) * ‖y.1 0‖ ^ K := by
          ring
  have hFan : AnalyticAt ℂ (T.infiniteSlice jQ N q ζ') ((0 : Fin 2 → ℂ), w) :=
    (slice_analytic_bound T jQ N q ζ' w hr hq hw hζ' hρ0 hPN ((0 : Fin 2 → ℂ), w) rfl
      (fun i => by simpa using hρpos.le)).1
  have hGan : AnalyticAt ℂ (T.infiniteSlice jQ K q ζ') ((0 : Fin 2 → ℂ), w) :=
    (slice_analytic_bound T jQ K q ζ' w hr hq hw hζ' hρ0 hPK ((0 : Fin 2 → ℂ), w) rfl
      (fun i => by simpa using hρpos.le)).1
  have hDan : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ i, ‖y.1 i‖ ≤ ρ0) →
      AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a => T.infiniteSlice jQ N q ζ' y -
          T.infiniteSlice jQ K q ζ' y) y := fun y hy hn =>
    ((slice_analytic_bound T jQ N q ζ' w hr hq hw hζ' hρ0 hPN y hy hn).1).sub
      ((slice_analytic_bound T jQ K q ζ' w hr hq hw hζ' hρ0 hPK y hy hn).1)
  have hzero := smallTaylorCoeff_eq_zero_of_low_bound
    (fun y : (Fin 2 → ℂ) × ComplexSpace a => T.infiniteSlice jQ N q ζ' y - T.infiniteSlice jQ K q ζ' y)
    w K hρpos hDan (fun y hy hn => by
      have h := hbd y hy hn
      exact h) β hβ
  rw [smallTaylorCoeff_sub_eq _ _ w hFan hGan β] at hzero
  exact sub_eq_zero.mp hzero

/-- The profile sums are additive in the coefficient families. -/
private theorem chargeProfileSum_sum_fun {ι : Type*} (s : Finset ι)
    (f : ι → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ) (N : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) :
    chargeProfileSum N (fun α q' ζ' w' => ∑ t ∈ s, f t α q' ζ' w') q ζ w =
      ∑ t ∈ s, chargeProfileSum N (f t) q ζ w := by
  unfold chargeProfileSum
  simp only [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
  exact Finset.sum_comm

/-- The profile coefficients of the infinite anchor are the Taylor coefficients of the slice of order `N`. -/
private theorem chargeProfileSum_eq_taylor (T : SlowChargeTerm d r θ₀ α₀ room upper) (jQ N : ℕ) (q : ℂ)
    (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (hr : 0 < r) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hw : w ∈ room) (hζ' : ∀ i, ‖chargeTail ζ i‖ < 2 * r) {ρ0 : ℝ} (hρpos : 0 < ρ0) (hρ1 : ρ0 ≤ 1)
    (hρ0 : ρ0 < 2 * r)
    (hP : ∀ K' : ℕ, 1 ≤ K' → K' ≤ N → ∀ z : ℂ, ‖z‖ ≤ ρ0 → ∀ i : Fin T.slots,
      ‖(∑ l ∈ Finset.range K', (T.inner i).innerInfinite l q w * z ^ l) - T.outer.center i‖ ≤
        3 / 4 * T.outer.radius)
    {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ (S : Finset ℕ) (K' : ℕ) (z : ℂ), S ⊆ Finset.range N → (∀ l ∈ S, K' ≤ l) → ‖z‖ ≤ 1 →
      ∀ i : Fin T.slots, ‖∑ l ∈ S, (T.inner i).innerInfinite l q w * z ^ l‖ ≤ Cs * ‖z‖ ^ K') :
    chargeProfileSum N (T.infiniteCoeff jQ) q ζ w =
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k),
        smallTaylorCoeff (T.infiniteSlice jQ N q (chargeTail ζ)) ((0 : Fin 2 → ℂ), w) ![k, j] *
          ζ 0 ^ k * ζ 1 ^ j := by
  unfold chargeProfileSum
  refine Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun j _ => ?_))
  have hkN : k < N := Finset.mem_range.mp hk
  have hcoef := slice_coeff_eq T jQ N (k + 1) q (chargeTail ζ) w hr hq hw hζ' hρpos hρ1 hρ0 hP hCs0 hCs
    (by omega) (by omega) ![k, j] (by simp)
  have hinf : T.infiniteCoeff jQ ![k, j] q (chargeTail ζ) w =
      smallTaylorCoeff (T.infiniteSlice jQ (k + 1) q (chargeTail ζ)) ((0 : Fin 2 → ℂ), w) ![k, j] := rfl
  rw [hinf, ← hcoef]

/-- Small case: when both profile variables are at most `2 / 3` of the polydisc radius, the fringe coefficient
minus its profile sum is bounded by the outer Lipschitz step plus the Taylor tail. -/
private theorem term_small_case (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper) (N : ℕ) (hN : 1 ≤ N)
    {G : ℝ} (hG : T.outer.gevrey ≤ G) {ρ0 : ℝ} (hρpos : 0 < ρ0) (hρ1 : ρ0 ≤ 1) (hρ0 : ρ0 < 2 * r)
    (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hqR : ‖q‖ < 2 * R) (hζ : ζ ∈ Metric.ball 0 (2 * r / 2))
    (hw : w ∈ room) (hcap : ‖ζ 0‖ ^ d * R < 128 * ‖q‖)
    (hsmall : max ‖ζ 0‖ ‖ζ 1‖ ≤ 2 / 3 * ρ0)
    (hP : ∀ K' : ℕ, 1 ≤ K' → K' ≤ N → ∀ z : ℂ, ‖z‖ ≤ ρ0 → ∀ i : Fin T.slots,
      ‖(∑ l ∈ Finset.range K', (T.inner i).innerInfinite l q w * z ^ l) - T.outer.center i‖ ≤
        3 / 4 * T.outer.radius)
    {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ (S : Finset ℕ) (K' : ℕ) (z : ℂ), S ⊆ Finset.range N → (∀ l ∈ S, K' ≤ l) → ‖z‖ ≤ 1 →
      ∀ i : Fin T.slots, ‖∑ l ∈ S, (T.inner i).innerInfinite l q w * z ^ l‖ ≤ Cs * ‖z‖ ^ K')
    {Ci : ℝ} (hCi0 : 0 ≤ Ci)
    (hCi : ∀ (R' : ℝ) (q' z : ℂ) (w' : ComplexSpace a), q' ∈ additiveInnerRoom θ₀ α₀ upper →
      ‖q'‖ < 2 * R' → ‖z‖ < r → w' ∈ room → ‖z‖ ^ d * R' < 128 * ‖q'‖ → ∀ i : Fin T.slots,
        ‖(T.inner i).inner R' q' z w' -
          ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q' w' * z ^ l‖ ≤ Ci * (‖z‖ ^ N + R'⁻¹ ^ N)) :
    ‖T.fringeCoeff jQ R q ζ w - chargeProfileSum N (T.infiniteCoeff jQ) q ζ w‖ ≤
      (8 * Ci / T.outer.radius + 9 * (3 / 2 : ℝ) ^ N / ρ0 ^ N) * (G ^ (jQ + 1) * (jQ.factorial : ℝ)) *
        (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
  have hζn : ‖ζ‖ < 2 * r / 2 := mem_ball_zero_iff.mp hζ
  have hζi : ∀ i, ‖ζ i‖ < r := fun i => by
    have := norm_le_pi_norm ζ i
    linarith
  have hζ2r : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) := by
    rw [mem_ball_zero_iff]
    linarith
  have hζ' : ∀ i : Fin 3, ‖chargeTail ζ i‖ < 2 * r := by
    intro i
    fin_cases i
    · show ‖ζ 2‖ < 2 * r
      linarith [hζi 2]
    · show ‖ζ 3‖ < 2 * r
      linarith [hζi 3]
    · show ‖ζ 4‖ < 2 * r
      linarith [hζi 4]
  have hz0 : ‖ζ 0‖ ≤ ρ0 := by
    have := le_max_left ‖ζ 0‖ ‖ζ 1‖
    linarith
  have hRpos : 0 < R := by linarith [norm_nonneg q]
  have hrad : (0 : ℝ) ≤ 3 / 4 * T.outer.radius := by linarith [T.outer.radius_pos]
  have hrad0 : 0 ≤ T.outer.radius := T.outer.radius_pos.le
  have hb : 0 ≤ R⁻¹ ^ N := pow_nonneg (inv_nonneg.mpr hRpos.le) N
  have hM0 : 0 ≤ G ^ (jQ + 1) * (jQ.factorial : ℝ) :=
    mul_nonneg (pow_nonneg (le_trans (le_trans zero_le_one T.outer.one_le_gevrey) hG) _) (Nat.cast_nonneg _)
  have hgev0 : 0 ≤ T.outer.gevrey := le_trans zero_le_one T.outer.one_le_gevrey
  have hbdM : T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) ≤ G ^ (jQ + 1) * (jQ.factorial : ℝ) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgev0 hG _) (Nat.cast_nonneg _)
  -- the inner kernels lie in the closed ball of radius `3 / 4` of the outer radius
  have hxRb : T.args R q (ζ 0) w ∈ Metric.closedBall T.outer.center (3 / 4 * T.outer.radius) := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hrad]
    intro i
    simp only [Pi.sub_apply]
    have h := T.inner_mem i R q (ζ 0) w hq hqR (by linarith [hζi 0]) hw hcap
    show ‖(T.inner i).inner R q (ζ 0) w - T.outer.center i‖ ≤ 3 / 4 * T.outer.radius
    linarith [T.outer.radius_pos]
  -- the profile polynomial of order `N` stays in that ball
  have hPb : (fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * ζ 0 ^ l) ∈
      Metric.closedBall T.outer.center (3 / 4 * T.outer.radius) := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hrad]
    intro i
    simp only [Pi.sub_apply]
    exact hP N hN le_rfl (ζ 0) hz0 i
  have hL := outer_lipschitz_slots T jQ q ζ w hq hζ2r hw hxRb hPb
  have hdiff : ‖T.args R q (ζ 0) w -
      (fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * ζ 0 ^ l)‖ ≤
        Ci * (‖ζ 0‖ ^ N + R⁻¹ ^ N) := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCi0 (add_nonneg (pow_nonneg (norm_nonneg _) _) hb))]
    intro i
    simp only [Pi.sub_apply]
    exact hCi R q (ζ 0) w hq hqR (hζi 0) hw hcap i
  -- the slice of order `N` at the profile ratios is the outer series at the profile polynomials
  have e5 : (![ζ 0, ζ 1, chargeTail ζ 0, chargeTail ζ 1, chargeTail ζ 2] : Fin 5 → ℂ) = ζ := by
    funext i
    fin_cases i <;> rfl
  have hΦ : T.infiniteSlice jQ N q (chargeTail ζ) (![ζ 0, ζ 1], w) =
      T.outer.outer jQ q ζ w (fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * ζ 0 ^ l) := by
    show T.outer.outer jQ q ![ζ 0, ζ 1, chargeTail ζ 0, chargeTail ζ 1, chargeTail ζ 2] w
      (fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * ζ 0 ^ l) =
      T.outer.outer jQ q ζ w (fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * ζ 0 ^ l)
    rw [e5]
  have hT := chargeProfileSum_eq_taylor T jQ N q ζ w hr hq hw hζ' hρpos hρ1 hρ0 hP hCs0 hCs
  have hf : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ i, ‖y.1 i‖ ≤ ρ0) →
      AnalyticAt ℂ (T.infiniteSlice jQ N q (chargeTail ζ)) y ∧
        ‖T.infiniteSlice jQ N q (chargeTail ζ) y‖ ≤ G ^ (jQ + 1) * (jQ.factorial : ℝ) := by
    intro y hy hn
    obtain ⟨h1, h2⟩ := slice_analytic_bound T jQ N q (chargeTail ζ) w hr hq hw hζ' hρ0
      (fun z hz i => hP N hN le_rfl z hz i) y hy hn
    exact ⟨h1, h2.trans hbdM⟩
  have hTail := taylor_tail_pair (T.infiniteSlice jQ N q (chargeTail ζ)) w hρpos hM0 hf (ζ 0) (ζ 1) hsmall N
  have hkey : T.fringeCoeff jQ R q ζ w - chargeProfileSum N (T.infiniteCoeff jQ) q ζ w =
      (T.outer.outer jQ q ζ w (T.args R q (ζ 0) w) -
          T.outer.outer jQ q ζ w (fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * ζ 0 ^ l)) +
        (T.infiniteSlice jQ N q (chargeTail ζ) (![ζ 0, ζ 1], w) -
          ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k),
            smallTaylorCoeff (T.infiniteSlice jQ N q (chargeTail ζ)) ((0 : Fin 2 → ℂ), w) ![k, j] *
              ζ 0 ^ k * ζ 1 ^ j) := by
    rw [hT, hΦ]
    unfold SlowChargeTerm.fringeCoeff
    ring
  have hX : 0 ≤ max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N :=
    add_nonneg (pow_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) N) hb
  have ha : ‖ζ 0‖ ^ N ≤ max ‖ζ 0‖ ‖ζ 1‖ ^ N := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) N
  have hK0 : 0 ≤ 8 * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) / T.outer.radius :=
    div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hgev0 _) (Nat.cast_nonneg _))) hrad0
  have hgM : 8 * (T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) / T.outer.radius ≤
      8 * (G ^ (jQ + 1) * (jQ.factorial : ℝ)) / T.outer.radius :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbdM (by norm_num)) hrad0
  have hab : Ci * (‖ζ 0‖ ^ N + R⁻¹ ^ N) ≤ Ci * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) :=
    mul_le_mul_of_nonneg_left (by linarith) hCi0
  have term1 : ‖T.outer.outer jQ q ζ w (T.args R q (ζ 0) w) -
      T.outer.outer jQ q ζ w (fun i : Fin T.slots => ∑ l ∈ Finset.range N, (T.inner i).innerInfinite l q w * ζ 0 ^ l)‖ ≤
        8 * (G ^ (jQ + 1) * (jQ.factorial : ℝ)) / T.outer.radius * (Ci * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) :=
    le_trans hL (le_trans (mul_le_mul_of_nonneg_left hdiff hK0)
      (mul_le_mul hgM hab (mul_nonneg hCi0 (add_nonneg (pow_nonneg (norm_nonneg _) _) hb))
        (div_nonneg (mul_nonneg (by norm_num) hM0) hrad0)))
  have e2 : 9 * (3 / 2 : ℝ) ^ N * (G ^ (jQ + 1) * (jQ.factorial : ℝ)) * (max ‖ζ 0‖ ‖ζ 1‖ / ρ0) ^ N =
      9 * (3 / 2 : ℝ) ^ N / ρ0 ^ N * (G ^ (jQ + 1) * (jQ.factorial : ℝ)) * max ‖ζ 0‖ ‖ζ 1‖ ^ N := by
    rw [div_pow]
    ring
  have term2 : ‖T.infiniteSlice jQ N q (chargeTail ζ) (![ζ 0, ζ 1], w) -
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k),
        smallTaylorCoeff (T.infiniteSlice jQ N q (chargeTail ζ)) ((0 : Fin 2 → ℂ), w) ![k, j] *
          ζ 0 ^ k * ζ 1 ^ j‖ ≤
        9 * (3 / 2 : ℝ) ^ N / ρ0 ^ N * (G ^ (jQ + 1) * (jQ.factorial : ℝ)) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
    refine le_trans hTail ?_
    rw [e2]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) (mul_nonneg (div_nonneg (by positivity) (pow_nonneg hρpos.le _)) hM0)
  rw [hkey]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 8 * (G ^ (jQ + 1) * (jQ.factorial : ℝ)) / T.outer.radius * (Ci * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) +
        9 * (3 / 2 : ℝ) ^ N / ρ0 ^ N * (G ^ (jQ + 1) * (jQ.factorial : ℝ)) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) :=
          add_le_add term1 term2
    _ = (8 * Ci / T.outer.radius + 9 * (3 / 2 : ℝ) ^ N / ρ0 ^ N) * (G ^ (jQ + 1) * (jQ.factorial : ℝ)) *
        (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by ring

/-- Big case: when a profile variable exceeds `2 / 3` of the polydisc radius, the fringe coefficient and the
profile sum are each bounded by the Gevrey bound times a power of the Taylor coefficients. -/
private theorem term_big_case (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper) (N : ℕ) (hN : 1 ≤ N)
    {G : ℝ} (hG : T.outer.gevrey ≤ G) {ρ0 : ℝ} (hρpos : 0 < ρ0) (hρ1 : ρ0 ≤ 1) (hρ0 : ρ0 < 2 * r)
    (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hqR : ‖q‖ < 2 * R) (hζ : ζ ∈ Metric.ball 0 (2 * r / 2))
    (hw : w ∈ room) (hcap : ‖ζ 0‖ ^ d * R < 128 * ‖q‖)
    (hbig : 2 / 3 * ρ0 < max ‖ζ 0‖ ‖ζ 1‖)
    (hP : ∀ K' : ℕ, 1 ≤ K' → K' ≤ N → ∀ z : ℂ, ‖z‖ ≤ ρ0 → ∀ i : Fin T.slots,
      ‖(∑ l ∈ Finset.range K', (T.inner i).innerInfinite l q w * z ^ l) - T.outer.center i‖ ≤
        3 / 4 * T.outer.radius)
    {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ (S : Finset ℕ) (K' : ℕ) (z : ℂ), S ⊆ Finset.range N → (∀ l ∈ S, K' ≤ l) → ‖z‖ ≤ 1 →
      ∀ i : Fin T.slots, ‖∑ l ∈ S, (T.inner i).innerInfinite l q w * z ^ l‖ ≤ Cs * ‖z‖ ^ K') :
    ‖T.fringeCoeff jQ R q ζ w - chargeProfileSum N (T.infiniteCoeff jQ) q ζ w‖ ≤
      (1 + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (r / ρ0) ^ (k + j)) * (3 / (2 * ρ0)) ^ N *
        (G ^ (jQ + 1) * (jQ.factorial : ℝ)) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
  have hRpos : 0 < R := by linarith [norm_nonneg q]
  have hζi : ∀ i, ‖ζ i‖ < r := fun i => by
    have := norm_le_pi_norm ζ i
    have := mem_ball_zero_iff.mp hζ
    linarith
  have hζ2r : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) := by
    rw [mem_ball_zero_iff]
    have := mem_ball_zero_iff.mp hζ
    linarith
  have hζ' : ∀ i : Fin 3, ‖chargeTail ζ i‖ < 2 * r := by
    intro i
    fin_cases i
    · show ‖ζ 2‖ < 2 * r
      linarith [hζi 2]
    · show ‖ζ 3‖ < 2 * r
      linarith [hζi 3]
    · show ‖ζ 4‖ < 2 * r
      linarith [hζi 4]
  have hrad0 : 0 ≤ T.outer.radius := T.outer.radius_pos.le
  have hb : 0 ≤ R⁻¹ ^ N := pow_nonneg (inv_nonneg.mpr hRpos.le) N
  have hgev0 : 0 ≤ T.outer.gevrey := le_trans zero_le_one T.outer.one_le_gevrey
  have hM0 : 0 ≤ G ^ (jQ + 1) * (jQ.factorial : ℝ) :=
    mul_nonneg (pow_nonneg (le_trans hgev0 hG) _) (Nat.cast_nonneg _)
  have hbdM : T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) ≤ G ^ (jQ + 1) * (jQ.factorial : ℝ) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgev0 hG _) (Nat.cast_nonneg _)
  -- the fringe coefficient is bounded by the Gevrey bound
  have hxRball : T.args R q (ζ 0) w ∈ Metric.ball T.outer.center T.outer.radius := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff T.outer.radius_pos]
    intro i
    simp only [Pi.sub_apply]
    have h := T.inner_mem i R q (ζ 0) w hq hqR (by linarith [hζi 0]) hw hcap
    show ‖(T.inner i).inner R q (ζ 0) w - T.outer.center i‖ < T.outer.radius
    linarith [T.outer.radius_pos]
  have hfr : ‖T.fringeCoeff jQ R q ζ w‖ ≤ G ^ (jQ + 1) * (jQ.factorial : ℝ) :=
    le_trans (T.outer.outer_bound jQ q ζ w _ hq hζ2r hw hxRball) hbdM
  have hT := chargeProfileSum_eq_taylor T jQ N q ζ w hr hq hw hζ' hρpos hρ1 hρ0 hP hCs0 hCs
  -- the slice is analytic and bounded on the polydisc of radius `ρ0` about `(0, w)`
  have hfpd : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = ((0 : Fin 2 → ℂ), w).2 →
      (∀ i, ‖y.1 i - ((0 : Fin 2 → ℂ), w).1 i‖ ≤ ρ0) →
      AnalyticAt ℂ (T.infiniteSlice jQ N q (chargeTail ζ)) y ∧
        ‖T.infiniteSlice jQ N q (chargeTail ζ) y‖ ≤ G ^ (jQ + 1) * (jQ.factorial : ℝ) := by
    intro y hy hn
    have hn' : ∀ i, ‖y.1 i‖ ≤ ρ0 := fun i => by simpa using hn i
    obtain ⟨h1, h2⟩ := slice_analytic_bound T jQ N q (chargeTail ζ) w hr hq hw hζ' hρ0
      (fun z hz i => hP N hN le_rfl z hz i) y hy hn'
    exact ⟨h1, h2.trans hbdM⟩
  have hcoef_bd : ∀ k j : ℕ, ‖smallTaylorCoeff (T.infiniteSlice jQ N q (chargeTail ζ)) ((0 : Fin 2 → ℂ), w) ![k, j]‖ ≤
      G ^ (jQ + 1) * (jQ.factorial : ℝ) / ρ0 ^ (k + j) := by
    intro k j
    have h := Hilbert16.OneRateLayers.smallTaylorCoeff_norm_le_polydisc
      (c := ((0 : Fin 2 → ℂ), w)) hρpos hfpd (![k, j] : Fin 2 → ℕ)
    have hs : ∑ t : Fin 2, (![k, j] : Fin 2 → ℕ) t = k + j := by
      simp [Fin.sum_univ_two]
    rw [hs] at h
    exact h
  have hterm : ∀ k j : ℕ, ‖smallTaylorCoeff (T.infiniteSlice jQ N q (chargeTail ζ)) ((0 : Fin 2 → ℂ), w) ![k, j] *
      ζ 0 ^ k * ζ 1 ^ j‖ ≤ (G ^ (jQ + 1) * (jQ.factorial : ℝ)) * (r / ρ0) ^ (k + j) := by
    intro k j
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 := hcoef_bd k j
    have h2 : ‖ζ 0‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg _) (hζi 0).le k
    have h3 : ‖ζ 1‖ ^ j ≤ r ^ j := pow_le_pow_left₀ (norm_nonneg _) (hζi 1).le j
    have hD : 0 ≤ G ^ (jQ + 1) * (jQ.factorial : ℝ) / ρ0 ^ (k + j) :=
      div_nonneg hM0 (pow_nonneg hρpos.le _)
    calc ‖smallTaylorCoeff (T.infiniteSlice jQ N q (chargeTail ζ)) ((0 : Fin 2 → ℂ), w) ![k, j]‖ *
          ‖ζ 0‖ ^ k * ‖ζ 1‖ ^ j
        ≤ (G ^ (jQ + 1) * (jQ.factorial : ℝ) / ρ0 ^ (k + j)) * r ^ k * r ^ j :=
          mul_le_mul (mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) hD) h3 (pow_nonneg (norm_nonneg _) _)
            (mul_nonneg hD (pow_nonneg hr.le _))
      _ = (G ^ (jQ + 1) * (jQ.factorial : ℝ)) * (r / ρ0) ^ (k + j) := by
          rw [div_pow, pow_add r k j]
          ring
  have hTay : ‖∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k),
      smallTaylorCoeff (T.infiniteSlice jQ N q (chargeTail ζ)) ((0 : Fin 2 → ℂ), w) ![k, j] *
        ζ 0 ^ k * ζ 1 ^ j‖ ≤
      (G ^ (jQ + 1) * (jQ.factorial : ℝ)) * ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (r / ρ0) ^ (k + j) := by
    calc _ ≤ ∑ k ∈ Finset.range N, ‖∑ j ∈ Finset.range (N - k),
          smallTaylorCoeff (T.infiniteSlice jQ N q (chargeTail ζ)) ((0 : Fin 2 → ℂ), w) ![k, j] *
            ζ 0 ^ k * ζ 1 ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), ‖smallTaylorCoeff (T.infiniteSlice jQ N q (chargeTail ζ))
          ((0 : Fin 2 → ℂ), w) ![k, j] * ζ 0 ^ k * ζ 1 ^ j‖ :=
          Finset.sum_le_sum (fun k _ => norm_sum_le _ _)
      _ ≤ ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (G ^ (jQ + 1) * (jQ.factorial : ℝ)) * (r / ρ0) ^ (k + j) :=
          Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun j _ => hterm k j))
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
  have hA0 : 0 ≤ ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (r / ρ0) ^ (k + j) :=
    Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun j _ => pow_nonneg (div_nonneg hr.le hρpos.le) _))
  -- `max ‖ζ 0‖ ‖ζ 1‖ > 2 / 3 ρ0` gives `1 ≤ (3 / (2 ρ0) · max)`
  have hmax1 : 1 ≤ 3 / (2 * ρ0) * max ‖ζ 0‖ ‖ζ 1‖ := by
    rw [show 3 / (2 * ρ0) * max ‖ζ 0‖ ‖ζ 1‖ = (3 * max ‖ζ 0‖ ‖ζ 1‖) / (2 * ρ0) by ring,
      le_div_iff₀ (by linarith)]
    linarith
  have hpow1 : 1 ≤ (3 / (2 * ρ0)) ^ N * max ‖ζ 0‖ ‖ζ 1‖ ^ N := by
    rw [← mul_pow]
    exact one_le_pow₀ hmax1
  have hM' : G ^ (jQ + 1) * (jQ.factorial : ℝ) ≤
      (3 / (2 * ρ0)) ^ N * max ‖ζ 0‖ ‖ζ 1‖ ^ N * (G ^ (jQ + 1) * (jQ.factorial : ℝ)) :=
    le_mul_of_one_le_left hM0 hpow1
  have hfinal : ‖T.fringeCoeff jQ R q ζ w - ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k),
      smallTaylorCoeff (T.infiniteSlice jQ N q (chargeTail ζ)) ((0 : Fin 2 → ℂ), w) ![k, j] *
        ζ 0 ^ k * ζ 1 ^ j‖ ≤
      (1 + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (r / ρ0) ^ (k + j)) *
        (G ^ (jQ + 1) * (jQ.factorial : ℝ)) := by
    calc _ ≤ ‖T.fringeCoeff jQ R q ζ w‖ + ‖∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k),
          smallTaylorCoeff (T.infiniteSlice jQ N q (chargeTail ζ)) ((0 : Fin 2 → ℂ), w) ![k, j] *
            ζ 0 ^ k * ζ 1 ^ j‖ := norm_sub_le _ _
      _ ≤ (G ^ (jQ + 1) * (jQ.factorial : ℝ)) + (G ^ (jQ + 1) * (jQ.factorial : ℝ)) *
          ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (r / ρ0) ^ (k + j) :=
          add_le_add hfr hTay
      _ = _ := by ring
  rw [hT]
  have hc : 0 ≤ (1 + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (r / ρ0) ^ (k + j)) := by linarith
  calc _ ≤ _ := hfinal
    _ ≤ (1 + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (r / ρ0) ^ (k + j)) *
          ((3 / (2 * ρ0)) ^ N * max ‖ζ 0‖ ‖ζ 1‖ ^ N * (G ^ (jQ + 1) * (jQ.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hM' hc
    _ = (1 + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (r / ρ0) ^ (k + j)) * (3 / (2 * ρ0)) ^ N *
          (G ^ (jQ + 1) * (jQ.factorial : ℝ)) * max ‖ζ 0‖ ‖ζ 1‖ ^ N := by ring
    _ ≤ (1 + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (r / ρ0) ^ (k + j)) * (3 / (2 * ρ0)) ^ N *
          (G ^ (jQ + 1) * (jQ.factorial : ℝ)) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
          apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb)
          exact mul_nonneg (mul_nonneg hc (pow_nonneg (div_nonneg (by norm_num) (by linarith)) _)) hM0

/-- Per term: the fringe coefficient differs from the infinite-anchor profile sum of order `N` by a constant
times the Gevrey bound and `max^N + R⁻¹^N`. -/
private theorem term_fringe_infinite (hr : 0 < r) (T : SlowChargeTerm d r θ₀ α₀ room upper) (N : ℕ)
    {G : ℝ} (hG : T.outer.gevrey ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r / 2) → w ∈ room →
      ‖ζ 0‖ ^ d * R < 128 * ‖q‖ →
        ‖T.fringeCoeff jQ R q ζ w - chargeProfileSum N (T.infiniteCoeff jQ) q ζ w‖ ≤
          C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
  have hG0 : 0 ≤ G := le_trans (le_trans zero_le_one T.outer.one_le_gevrey) hG
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    refine ⟨1, zero_le_one, fun jQ R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hRpos : 0 < R := by linarith [norm_nonneg q]
    have hζi : ∀ i, ‖ζ i‖ < r := fun i => by
      have := norm_le_pi_norm ζ i
      have := mem_ball_zero_iff.mp hζ
      linarith
    have hζ2r : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff]
      have := mem_ball_zero_iff.mp hζ
      linarith
    have hxRball : T.args R q (ζ 0) w ∈ Metric.ball T.outer.center T.outer.radius := by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff T.outer.radius_pos]
      intro i
      simp only [Pi.sub_apply]
      have h := T.inner_mem i R q (ζ 0) w hq hqR (by linarith [hζi 0]) hw hcap
      show ‖(T.inner i).inner R q (ζ 0) w - T.outer.center i‖ < T.outer.radius
      linarith [T.outer.radius_pos]
    have hfr := T.outer.outer_bound jQ q ζ w _ hq hζ2r hw hxRball
    have hz : chargeProfileSum 0 (T.infiniteCoeff jQ) q ζ w = 0 := by
      simp [chargeProfileSum]
    rw [hz, sub_zero]
    have hM0 : 0 ≤ G ^ (jQ + 1) * (jQ.factorial : ℝ) :=
      mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)
    have hbdM : T.outer.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) ≤ G ^ (jQ + 1) * (jQ.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_trans zero_le_one T.outer.one_le_gevrey) hG _)
        (Nat.cast_nonneg _)
    have h2 : (max ‖ζ 0‖ ‖ζ 1‖ ^ 0 + R⁻¹ ^ 0 : ℝ) = 2 := by norm_num
    rw [h2]
    calc _ ≤ _ := hfr
      _ ≤ G ^ (jQ + 1) * (jQ.factorial : ℝ) := hbdM
      _ ≤ 1 * G ^ (jQ + 1) * (jQ.factorial : ℝ) * 2 := by linarith
  · obtain ⟨ρ0, hρpos, hρ1, hρ0, hPall⟩ := good_radius T N hr
    obtain ⟨Cs, hCs0, hCsall⟩ := inner_poly_bound T N
    obtain ⟨Ci, hCi0, hCi⟩ := inner_vector_bound T N
    have hc1 : 0 ≤ 8 * Ci / T.outer.radius + 9 * (3 / 2 : ℝ) ^ N / ρ0 ^ N :=
      add_nonneg (div_nonneg (mul_nonneg (by norm_num) hCi0) T.outer.radius_pos.le)
        (div_nonneg (by positivity) (pow_nonneg hρpos.le _))
    have hc2 : 0 ≤ (1 + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (r / ρ0) ^ (k + j)) *
        (3 / (2 * ρ0)) ^ N := by
      refine mul_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg (fun k _ => Finset.sum_nonneg
        (fun j _ => pow_nonneg (div_nonneg hr.le hρpos.le) _)))) (pow_nonneg (div_nonneg (by norm_num) (by linarith)) _)
    refine ⟨(8 * Ci / T.outer.radius + 9 * (3 / 2 : ℝ) ^ N / ρ0 ^ N) +
        (1 + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (r / ρ0) ^ (k + j)) * (3 / (2 * ρ0)) ^ N,
      add_nonneg hc1 hc2, fun jQ R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hP : ∀ K' : ℕ, 1 ≤ K' → K' ≤ N → ∀ z : ℂ, ‖z‖ ≤ ρ0 → ∀ i : Fin T.slots,
        ‖(∑ l ∈ Finset.range K', (T.inner i).innerInfinite l q w * z ^ l) - T.outer.center i‖ ≤
          3 / 4 * T.outer.radius :=
      fun K' hK1 hKN z hz i => hPall K' q w hK1 hKN hq hw z hz i
    have hCs : ∀ (S : Finset ℕ) (K' : ℕ) (z : ℂ), S ⊆ Finset.range N → (∀ l ∈ S, K' ≤ l) → ‖z‖ ≤ 1 →
        ∀ i : Fin T.slots, ‖∑ l ∈ S, (T.inner i).innerInfinite l q w * z ^ l‖ ≤ Cs * ‖z‖ ^ K' :=
      fun S K' z hS hK hz i => hCsall q w hq hw S K' z hS hK hz i
    have hM0 : 0 ≤ G ^ (jQ + 1) * (jQ.factorial : ℝ) :=
      mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)
    have hX : 0 ≤ max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N :=
      add_nonneg (pow_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) N)
        (pow_nonneg (inv_nonneg.mpr (by linarith [norm_nonneg q])) N)
    by_cases hsmall : max ‖ζ 0‖ ‖ζ 1‖ ≤ 2 / 3 * ρ0
    · have h := term_small_case hr T N hN hG hρpos hρ1 hρ0 jQ R q ζ w hq hqR hζ hw hcap hsmall hP hCs0 hCs
        hCi0 hCi
      have hle : 8 * Ci / T.outer.radius + 9 * (3 / 2 : ℝ) ^ N / ρ0 ^ N ≤
          (8 * Ci / T.outer.radius + 9 * (3 / 2 : ℝ) ^ N / ρ0 ^ N) +
            (1 + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (r / ρ0) ^ (k + j)) * (3 / (2 * ρ0)) ^ N :=
        le_add_of_nonneg_right hc2
      calc _ ≤ _ := h
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM0) hX
        _ = _ := by ring
    · have hbig : 2 / 3 * ρ0 < max ‖ζ 0‖ ‖ζ 1‖ := not_le.mp hsmall
      have h := term_big_case hr T N hN hG hρpos hρ1 hρ0 jQ R q ζ w hq hqR hζ hw hcap hbig hP hCs0 hCs
      have hle : (1 + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (r / ρ0) ^ (k + j)) * (3 / (2 * ρ0)) ^ N ≤
          (8 * Ci / T.outer.radius + 9 * (3 / 2 : ℝ) ^ N / ρ0 ^ N) +
            (1 + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k), (r / ρ0) ^ (k + j)) * (3 / (2 * ρ0)) ^ N :=
        le_add_of_nonneg_left hc1
      calc _ ≤ _ := h
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM0) hX
        _ = _ := by ring

/-- The fringe coefficient of an expansion is its profile Taylor polynomial of order `N` with the infinite-anchor
coefficients, up to `max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N`.
Proof sketch. Per term, `ζ ∈ ball 0 r`, `v = (ζ 0, ζ 1)`, `ζ' = chargeTail ζ`. (1) Replace the inner kernels by their
profile polynomials: `‖inner_i R q (ζ 0) w - ∑_{l<N} innerInfinite_i l q w (ζ 0)^l‖ ≤ C_N (‖ζ 0‖^N + R⁻¹^N)` (`inner_infinite`);
when this is below `radius / 4` the polynomial lies in the `3/4` polydisc and the Lipschitz bound of `u ↦ outer` (as in
`exists_fringe_anchor`) gives `‖fringeCoeff - infiniteSlice jQ N q ζ' (v, w)‖ ≤ L g^{jQ+1} jQ! C_N (‖ζ0‖^N + R⁻¹^N)`;
otherwise `‖ζ 0‖^N + R⁻¹^N ≥ radius / (4 C_N)` and both sides are bounded by `C g^{jQ+1} jQ!` (`outer_bound`; the
truncated profile sum bounded by `∑_α C_α r^α`). (2) `v ↦ infiniteSlice jQ N q ζ' (v, w)` is analytic and bounded on the
closed bidisc of radius `ρ_N ∈ (0, r/2]` small enough that the polynomial argument stays in the `3/4` polydisc
(`infinite_mem`, `innerInfinite_bound`), so its Taylor remainder after total degree `N` is `≤ C'_N g^{jQ+1} jQ! max ‖v‖^N`
for `‖v‖ ≤ ρ_N / 2` (Cauchy coefficient bounds, `smallTaylorCoeff_norm_le_polydisc`, geometric tail), and for
`ρ_N / 2 < ‖v‖ < r` the trivial bound suffices. (3) Its Taylor coefficients of order `α` with `α 0 + α 1 < N` are
`infiniteCoeff jQ α` (the coefficient depends only on the inner polynomials up to degree `α 0`), so the Taylor
polynomial of degree `< N` is `chargeProfileSum N (infiniteCoeff jQ) q ζ w`. Sum over the terms of `π`; `G := max g`.
Source: `06-additive.tex:1005–1020,1299–1311`. -/
theorem exists_fringe_infinite (hr : 0 < r) (hθ₀ : 1 ≤ θ₀)
    (E : SlowChargeExpansion d r θ₀ α₀ room upper) (π : ℤ × ℤ × ℕ × ℕ) :
    ∃ G : ℝ, 0 < G ∧ ∀ N : ℕ, ∃ constant : ℝ, 0 < constant ∧
      ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r / 2) →
        w ∈ room → ‖ζ 0‖ ^ d * R < 128 * ‖q‖ →
          ‖E.fringe π jQ R q ζ w - chargeProfileSum N (E.infinite π jQ) q ζ w‖ ≤
            constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
  have hnn : ∀ t : Fin E.count, 0 ≤ (E.term t).outer.gevrey := fun t =>
    le_trans zero_le_one (E.term t).outer.one_le_gevrey
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = 1 + ∑ s : Fin E.count, (E.term s).outer.gevrey := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ s : Fin E.count, (E.term s).outer.gevrey :=
    Finset.sum_nonneg (fun s _ => hnn s)
  have hG0 : 0 < G := by
    rw [hGdef]
    linarith
  have hGt : ∀ t : Fin E.count, (E.term t).outer.gevrey ≤ G := fun t => by
    have h := Finset.single_le_sum (f := fun s : Fin E.count => (E.term s).outer.gevrey)
      (fun s _ => hnn s) (Finset.mem_univ t)
    rw [hGdef]
    linarith
  refine ⟨G, hG0, fun N => ?_⟩
  choose C hC0 hC using fun t : Fin E.count => term_fringe_infinite hr (E.term t) N (hGt t)
  have hCsum0 : 0 ≤ ∑ t : Fin E.count, C t := Finset.sum_nonneg (fun t _ => hC0 t)
  refine ⟨1 + ∑ t : Fin E.count, C t, by linarith, ?_⟩
  intro jQ R q ζ w hq hqR hζ hw hcap
  have hRpos : 0 < R := by linarith [norm_nonneg q]
  have hX : 0 ≤ max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N :=
    add_nonneg (pow_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) N)
      (pow_nonneg (inv_nonneg.mpr hRpos.le) N)
  have hK : 0 ≤ G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) :=
    mul_nonneg (mul_nonneg (pow_nonneg hG0.le _) (Nat.cast_nonneg _)) hX
  have hfr : E.fringe π jQ R q ζ w = ∑ t ∈ E.termsOf π, (E.term t).fringeCoeff jQ R q ζ w := rfl
  have hlin : chargeProfileSum N (E.infinite π jQ) q ζ w =
      ∑ t ∈ E.termsOf π, chargeProfileSum N ((E.term t).infiniteCoeff jQ) q ζ w :=
    chargeProfileSum_sum_fun (E.termsOf π) (fun t => (E.term t).infiniteCoeff jQ) N q ζ w
  rw [hfr, hlin, ← Finset.sum_sub_distrib]
  calc ‖∑ t ∈ E.termsOf π, ((E.term t).fringeCoeff jQ R q ζ w -
        chargeProfileSum N ((E.term t).infiniteCoeff jQ) q ζ w)‖
      ≤ ∑ t ∈ E.termsOf π, ‖(E.term t).fringeCoeff jQ R q ζ w -
        chargeProfileSum N ((E.term t).infiniteCoeff jQ) q ζ w‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ E.termsOf π, C t * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) :=
        Finset.sum_le_sum (fun t _ => hC t jQ R q ζ w hq hqR hζ hw hcap)
    _ ≤ ∑ t : Fin E.count, C t * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun t _ _ => mul_nonneg (mul_nonneg (mul_nonneg (hC0 t) (pow_nonneg hG0.le _)) (Nat.cast_nonneg _)) hX)
    _ = (∑ t : Fin E.count, C t) * (G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun t _ => by ring)
    _ ≤ (1 + ∑ t : Fin E.count, C t) * (G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) :=
        mul_le_mul_of_nonneg_right (by linarith) hK
    _ = (1 + ∑ t : Fin E.count, C t) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
        ring

end SlowChargeExpansion

end Hilbert16.AdditiveB
