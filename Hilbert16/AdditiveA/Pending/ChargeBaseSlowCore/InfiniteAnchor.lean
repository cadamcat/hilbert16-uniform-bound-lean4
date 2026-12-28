import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.SmallTaylorCauchy
import Hilbert16.OneRateLayers.Pending.SmallTaylorExpansion
/-! # Infinite-anchor profile expansion of the fringe coefficients built from the factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeFactors

variable {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
  {F : ℂ → ℂ → ComplexSpace a → ℂ}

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

/-- Reindexing of a triangular double sum along the diagonal `i = k + α`. -/
private theorem sum_tri_reindex {β : Type*} [AddCommMonoid β] (N : ℕ) (G : ℕ → ℕ → β) :
    ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range (i + 1), G i k =
      ∑ k ∈ Finset.range N, ∑ α ∈ Finset.range (N - k), G (k + α) k := by
  have h : ∀ i k : ℕ, (i ∈ Finset.range N ∧ k ∈ Finset.range (i + 1)) ↔
      (i ∈ Finset.Ico k N ∧ k ∈ Finset.range N) := by
    intro i k
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega
  rw [Finset.sum_comm' h]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_Ico_eq_sum_range]

/-- The triangular double sum of the infinite-anchor coefficients equals the sum over `α < N` of
the inner jets times the triangular Taylor polynomial of the outer factor. -/
private theorem triangular_identity (N : ℕ) (c : ℕ → ℕ → ℂ) (I : ℕ → ℂ) (z t : ℂ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        (∑ k ∈ Finset.range (i + 1), c k j * I (i - k)) * z ^ i * t ^ j =
      ∑ α ∈ Finset.range N, I α * z ^ α *
        ∑ k ∈ Finset.range (N - α), ∑ j ∈ Finset.range (N - α - k), c k j * z ^ k * t ^ j := by
  have hL : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        (∑ k ∈ Finset.range (i + 1), c k j * I (i - k)) * z ^ i * t ^ j =
      ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range (i + 1), ∑ j ∈ Finset.range (N - i),
        c k j * I (i - k) * z ^ i * t ^ j := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  have hR : ∑ α ∈ Finset.range N, I α * z ^ α *
        ∑ k ∈ Finset.range (N - α), ∑ j ∈ Finset.range (N - α - k), c k j * z ^ k * t ^ j =
      ∑ α ∈ Finset.range N, ∑ k ∈ Finset.range (N - α), ∑ j ∈ Finset.range (N - α - k),
        I α * z ^ α * (c k j * z ^ k * t ^ j) := by
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
  have hswap : ∑ α ∈ Finset.range N, ∑ k ∈ Finset.range (N - α), ∑ j ∈ Finset.range (N - α - k),
        I α * z ^ α * (c k j * z ^ k * t ^ j) =
      ∑ k ∈ Finset.range N, ∑ α ∈ Finset.range (N - k), ∑ j ∈ Finset.range (N - α - k),
        I α * z ^ α * (c k j * z ^ k * t ^ j) := by
    apply Finset.sum_comm'
    intro α k
    simp only [Finset.mem_range]
    omega
  rw [hL, hR, hswap]
  refine (sum_tri_reindex N (fun i k => ∑ j ∈ Finset.range (N - i),
    c k j * I (i - k) * z ^ i * t ^ j)).trans ?_
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun α _ => ?_))
  show ∑ j ∈ Finset.range (N - (k + α)), c k j * I (k + α - k) * z ^ (k + α) * t ^ j =
    ∑ j ∈ Finset.range (N - α - k), I α * z ^ α * (c k j * z ^ k * t ^ j)
  have e : N - (k + α) = N - α - k := by omega
  rw [e, Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-- The two-variable Taylor tail of a function analytic and bounded on a polydisc. -/
private theorem taylor_tail_two {a : ℕ} (f : (Fin 2 → ℂ) × ComplexSpace a → ℂ) (w : ComplexSpace a)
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

/-- The outer factor restricted to the two profile ratios is analytic on the closed polydisc of
radius `ρT < 2 r` and bounded there by the Gevrey bound. -/
private theorem outerSlice_hyp (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (hr : 0 < r)
    (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a) {ρT : ℝ}
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hw : w ∈ room) (hρT : ρT < 2 * r)
    (hζ' : ∀ i, ‖ζ' i‖ < 2 * r) :
    ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → (∀ i, ‖y.1 i‖ ≤ ρT) →
      AnalyticAt ℂ (Φ.outerSlice jQ q ζ') y ∧
        ‖Φ.outerSlice jQ q ζ' y‖ ≤ Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) := by
  intro y hy hn
  have hball : (![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) ∈
      Metric.ball (0 : Fin 5 → ℂ) (2 * r) := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by linarith)]
    intro i
    fin_cases i
    · exact lt_of_le_of_lt (hn 0) hρT
    · exact lt_of_le_of_lt (hn 1) hρT
    · exact hζ' 0
    · exact hζ' 1
    · exact hζ' 2
  have hcoord : ∀ i : Fin 5, AnalyticAt ℂ (fun y' : (Fin 2 → ℂ) × ComplexSpace a =>
      (![y'.1 0, y'.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) i) y := by
    intro i
    fin_cases i
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (ComplexSpace a))).analyticAt y
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (ComplexSpace a))).analyticAt y
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
  have hvec : AnalyticAt ℂ (fun y' : (Fin 2 → ℂ) × ComplexSpace a =>
      (![y'.1 0, y'.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ)) y :=
    AnalyticAt.pi hcoord
  have hφ : AnalyticAt ℂ (fun y' : (Fin 2 → ℂ) × ComplexSpace a =>
      (q, ![y'.1 0, y'.1 1, ζ' 0, ζ' 1, ζ' 2], y'.2)) y :=
    analyticAt_const.prod (hvec.prod analyticAt_snd)
  have hwy : y.2 ∈ room := by rw [hy]; exact hw
  have hA : AnalyticAt ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => Φ.outer jQ p.1 p.2.1 p.2.2)
      (q, ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2], y.2) :=
    Φ.outer_analytic jQ (q, ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2], y.2) ⟨hq, hball, hwy⟩
  exact ⟨AnalyticAt.comp (f := fun y' : (Fin 2 → ℂ) × ComplexSpace a =>
      (q, ![y'.1 0, y'.1 1, ζ' 0, ζ' 1, ζ' 2], y'.2)) (x := y) hA hφ,
    Φ.outer_bound jQ q _ y.2 hq hball hwy⟩

/-- The fringe coefficient is its profile Taylor polynomial of order `N` with the infinite-anchor jets,
up to `‖ζ‖ ^ N + R⁻¹ ^ N`.
Proof sketch: put `u = (ζ 0, ζ 1)`, `ζ' = chargeTail ζ`, `ζ ∈ ball 0 r`. (1) `outer jQ q ζ w = outerSlice jQ q ζ' (u, w)`,
and on the closed bidisc of radius `3 r / 2` the slice is analytic and bounded by `g^{jQ+1} jQ!`
(`Φ.outer_bound`, `Φ.outer_analytic`), so its Taylor coefficients `o_β` satisfy `‖o_β‖ ≤ g^{jQ+1} jQ! (3r/2)^{-|β|}`
(`smallTaylorCoeff_norm_le_polydisc`) and `‖outer − T_N‖ ≤ C_N g^{jQ+1} jQ! max ‖u‖ ^ N`
(`hasSum_smallTaylorCoeff_polydisc`, geometric tail with ratio `2/3`). (2) `‖inner − ∑_{α<N} Ii_α z^α‖ ≤
C_N (‖z‖^N + R⁻¹^N)` (`Φ.inner_infinite`, `z = ζ 0`), `‖inner‖ ≤ g`, `‖Ii_α‖ ≤ C_α` (`Φ.innerInfinite_bound`).
(3) `chargeProfileSum N (infiniteCoeff jQ) q ζ w` is the part of total degree `< N` of `T_N · ∑_{α<N} Ii_α z^α`
(definitions); the degree `≥ N` part is `≤ C_N g^{jQ+1} jQ! ‖u‖^N` (`‖u‖ < r`). Combine; `G := g`.
Source: `06-additive.tex:1005–1020,1299–1311`. -/
theorem exists_fringeCoeff_infinite (hr : 0 < r) (hθ₀ : 1 ≤ θ₀)
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) :
    ∃ G : ℝ, 0 < G ∧ ∀ N : ℕ, ∃ constant : ℝ, 0 < constant ∧
      ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r / 2) →
        w ∈ room → ‖ζ 0‖ ^ d * R < 128 * ‖q‖ →
          ‖Φ.fringeCoeff jQ R q ζ w - chargeProfileSum N (Φ.infiniteCoeff jQ) q ζ w‖ ≤
            constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
  refine ⟨Φ.gevrey, by linarith [Φ.one_le_gevrey], fun N => ?_⟩
  obtain ⟨CI, hCIpos, hCI⟩ := Φ.inner_infinite N
  choose Cα hCα using fun α => Φ.innerInfinite_bound α
  have hr' : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have hSsum : 0 ≤ ∑ α ∈ Finset.range N, |Cα α| * r⁻¹ ^ (N - α) :=
    Finset.sum_nonneg (fun α _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr' _))
  refine ⟨CI + 9 * ∑ α ∈ Finset.range N, |Cα α| * r⁻¹ ^ (N - α), by linarith, ?_⟩
  intro jQ R q ζ w hq hRq hζ hw hcap
  have hR : 0 < R := by linarith [norm_nonneg q]
  have hζball : ‖ζ‖ < r := by
    rw [Metric.mem_ball, dist_zero_right, show 2 * r / 2 = r by ring] at hζ
    exact hζ
  have hζi : ∀ i, ‖ζ i‖ < r := fun i => lt_of_le_of_lt (norm_le_pi_norm ζ i) hζball
  have hζ'i : ∀ i : Fin 3, ‖chargeTail ζ i‖ < 2 * r := by
    intro i
    fin_cases i
    · show ‖ζ 2‖ < 2 * r
      linarith [hζi 2]
    · show ‖ζ 3‖ < 2 * r
      linarith [hζi 3]
    · show ‖ζ 4‖ < 2 * r
      linarith [hζi 4]
  have hζ2r : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hGpos : 0 ≤ Φ.gevrey := by linarith [Φ.one_le_gevrey]
  have hM0 : 0 ≤ Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) :=
    mul_nonneg (pow_nonneg hGpos _) (Nat.cast_nonneg _)
  have hρr : max ‖ζ 0‖ ‖ζ 1‖ < r := max_lt (hζi 0) (hζi 1)
  have hρ0 : 0 ≤ max ‖ζ 0‖ ‖ζ 1‖ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hr0 : r ≠ 0 := hr.ne'
  have hf := outerSlice_hyp Φ hr jQ q (chargeTail ζ) w hq hw
    (show 3 * r / 2 < 2 * r by linarith) hζ'i
  -- Taylor tail of the outer slice at the profile ratios `(ζ 0, ζ 1)`
  have hO : Φ.outerSlice jQ q (chargeTail ζ) (![ζ 0, ζ 1], w) = Φ.outer jQ q ζ w := by
    have e5 : (![ζ 0, ζ 1, chargeTail ζ 0, chargeTail ζ 1, chargeTail ζ 2] : Fin 5 → ℂ) = ζ := by
      funext i
      fin_cases i <;> rfl
    show Φ.outer jQ q ![ζ 0, ζ 1, chargeTail ζ 0, chargeTail ζ 1, chargeTail ζ 2] w =
      Φ.outer jQ q ζ w
    rw [e5]
  have hTail : ∀ m : ℕ, ‖Φ.outer jQ q ζ w - ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range (m - k),
      smallTaylorCoeff (Φ.outerSlice jQ q (chargeTail ζ)) ((0 : Fin 2 → ℂ), w) ![k, j] *
        ζ 0 ^ k * ζ 1 ^ j‖ ≤
      9 * (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) * (max ‖ζ 0‖ ‖ζ 1‖ / r) ^ m := by
    intro m
    have h := taylor_tail_two (Φ.outerSlice jQ q (chargeTail ζ)) w (ρT := 3 * r / 2)
      (by linarith) hM0 hf (ζ 0) (ζ 1) (by linarith) m
    rw [hO] at h
    have e : (3 / 2 : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ / (3 * r / 2)) = max ‖ζ 0‖ ‖ζ 1‖ / r := by
      field_simp
    calc _ ≤ 9 * (3 / 2 : ℝ) ^ m * (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) *
          (max ‖ζ 0‖ ‖ζ 1‖ / (3 * r / 2)) ^ m := h
      _ = 9 * (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) *
          ((3 / 2 : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ / (3 * r / 2))) ^ m := by
          rw [mul_pow]; ring
      _ = 9 * (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) * (max ‖ζ 0‖ ‖ζ 1‖ / r) ^ m := by
          rw [e]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, ∀ m, T m = ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range (m - k),
      smallTaylorCoeff (Φ.outerSlice jQ q (chargeTail ζ)) ((0 : Fin 2 → ℂ), w) ![k, j] *
        ζ 0 ^ k * ζ 1 ^ j := ⟨_, fun m => rfl⟩
  have hTail' : ∀ m : ℕ, ‖Φ.outer jQ q ζ w - T m‖ ≤
      9 * (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) * (max ‖ζ 0‖ ‖ζ 1‖ / r) ^ m := by
    intro m
    rw [hT]
    exact hTail m
  -- the profile sum is the convolution of the outer Taylor coefficients with the inner jets
  have hCPS : chargeProfileSum N (Φ.infiniteCoeff jQ) q ζ w =
      ∑ α ∈ Finset.range N, Φ.innerInfinite α q w * ζ 0 ^ α * T (N - α) := by
    have key := triangular_identity N
      (fun k j => smallTaylorCoeff (Φ.outerSlice jQ q (chargeTail ζ)) ((0 : Fin 2 → ℂ), w) ![k, j])
      (fun α => Φ.innerInfinite α q w) (ζ 0) (ζ 1)
    simp only [hT]
    unfold chargeProfileSum
    simp only [infiniteCoeff, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact key
  have hdecomp : Φ.fringeCoeff jQ R q ζ w - chargeProfileSum N (Φ.infiniteCoeff jQ) q ζ w =
      Φ.outer jQ q ζ w * (Φ.inner R q (ζ 0) w -
          ∑ α ∈ Finset.range N, Φ.innerInfinite α q w * ζ 0 ^ α) +
        ∑ α ∈ Finset.range N, Φ.innerInfinite α q w * ζ 0 ^ α * (Φ.outer jQ q ζ w - T (N - α)) := by
    have hsplit : ∑ α ∈ Finset.range N,
        Φ.innerInfinite α q w * ζ 0 ^ α * (Φ.outer jQ q ζ w - T (N - α)) =
        (∑ α ∈ Finset.range N, Φ.innerInfinite α q w * ζ 0 ^ α) * Φ.outer jQ q ζ w -
          ∑ α ∈ Finset.range N, Φ.innerInfinite α q w * ζ 0 ^ α * T (N - α) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun α _ => by ring)
    have hfr : Φ.fringeCoeff jQ R q ζ w = Φ.outer jQ q ζ w * Φ.inner R q (ζ 0) w := rfl
    rw [hsplit, hCPS, hfr]
    ring
  have hE := hCI R q (ζ 0) w hq hRq (hζi 0) hw hcap
  have hOb : ‖Φ.outer jQ q ζ w‖ ≤ Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) :=
    Φ.outer_bound jQ q ζ w hq hζ2r hw
  -- each profile term is bounded by the outer Taylor remainder times the inner jet
  have hterm : ∀ α ∈ Finset.range N,
      ‖Φ.innerInfinite α q w * ζ 0 ^ α * (Φ.outer jQ q ζ w - T (N - α))‖ ≤
        9 * (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) * (|Cα α| * r⁻¹ ^ (N - α)) *
          (max ‖ζ 0‖ ‖ζ 1‖) ^ N := by
    intro α hα
    have hαN : α ≤ N := le_of_lt (Finset.mem_range.mp hα)
    have e1 : ‖Φ.innerInfinite α q w‖ ≤ |Cα α| := le_trans (hCα α q w hq hw) (le_abs_self _)
    have e2 : ‖ζ 0 ^ α‖ ≤ (max ‖ζ 0‖ ‖ζ 1‖) ^ α := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) α
    have e3 : ‖Φ.outer jQ q ζ w - T (N - α)‖ ≤
        9 * (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) *
          ((max ‖ζ 0‖ ‖ζ 1‖) ^ (N - α) * r⁻¹ ^ (N - α)) := by
      have h := hTail' (N - α)
      rwa [div_eq_mul_inv, mul_pow] at h
    have key := mul_le_mul (mul_le_mul e1 e2 (norm_nonneg _) (abs_nonneg _)) e3 (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (pow_nonneg hρ0 _))
    rw [norm_mul, norm_mul]
    refine key.trans (le_of_eq ?_)
    have hpow : (max ‖ζ 0‖ ‖ζ 1‖) ^ N =
        (max ‖ζ 0‖ ‖ζ 1‖) ^ α * (max ‖ζ 0‖ ‖ζ 1‖) ^ (N - α) := by
      rw [← pow_add, Nat.add_sub_cancel' hαN]
    rw [hpow]
    ring
  have hB : ‖∑ α ∈ Finset.range N, Φ.innerInfinite α q w * ζ 0 ^ α *
      (Φ.outer jQ q ζ w - T (N - α))‖ ≤
      9 * (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) *
        (∑ α ∈ Finset.range N, |Cα α| * r⁻¹ ^ (N - α)) * (max ‖ζ 0‖ ‖ζ 1‖) ^ N := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hA : ‖Φ.outer jQ q ζ w * (Φ.inner R q (ζ 0) w -
      ∑ α ∈ Finset.range N, Φ.innerInfinite α q w * ζ 0 ^ α)‖ ≤
      (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) *
        (CI * ((max ‖ζ 0‖ ‖ζ 1‖) ^ N + R⁻¹ ^ N)) := by
    rw [norm_mul]
    refine mul_le_mul hOb ?_ (norm_nonneg _) hM0
    refine hE.trans (mul_le_mul_of_nonneg_left ?_ hCIpos.le)
    have h1 : ‖ζ 0‖ ^ N ≤ (max ‖ζ 0‖ ‖ζ 1‖) ^ N :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) N
    linarith
  have hX0 : 0 ≤ R⁻¹ ^ N := pow_nonneg (inv_nonneg.mpr hR.le) N
  have hX : (max ‖ζ 0‖ ‖ζ 1‖) ^ N ≤ (max ‖ζ 0‖ ‖ζ 1‖) ^ N + R⁻¹ ^ N :=
    le_add_of_nonneg_right hX0
  have hMnn : 0 ≤ 9 * (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) *
      (∑ α ∈ Finset.range N, |Cα α| * r⁻¹ ^ (N - α)) :=
    mul_nonneg (mul_nonneg (by norm_num) hM0) hSsum
  rw [hdecomp]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) *
          (CI * ((max ‖ζ 0‖ ‖ζ 1‖) ^ N + R⁻¹ ^ N)) +
        9 * (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) *
          (∑ α ∈ Finset.range N, |Cα α| * r⁻¹ ^ (N - α)) * (max ‖ζ 0‖ ‖ζ 1‖) ^ N :=
        add_le_add hA hB
    _ ≤ (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) *
          (CI * ((max ‖ζ 0‖ ‖ζ 1‖) ^ N + R⁻¹ ^ N)) +
        9 * (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ)) *
          (∑ α ∈ Finset.range N, |Cα α| * r⁻¹ ^ (N - α)) *
          ((max ‖ζ 0‖ ‖ζ 1‖) ^ N + R⁻¹ ^ N) := by
        have := mul_le_mul_of_nonneg_left hX hMnn
        linarith
    _ = (CI + 9 * ∑ α ∈ Finset.range N, |Cα α| * r⁻¹ ^ (N - α)) * Φ.gevrey ^ (jQ + 1) *
          (jQ.factorial : ℝ) * ((max ‖ζ 0‖ ‖ζ 1‖) ^ N + R⁻¹ ^ N) := by
        ring

end SlowChargeFactors

end Hilbert16.AdditiveA
