import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed
/-! # An entire function small on a segment is small near it

An entire function bounded on a circle is near its Taylor polynomial inside, with the geometric tail of the Cauchy
bounds of its coefficients. A polynomial is the interpolation of its values at equally spaced points of a segment,
and the Lagrange basis at a point near the segment has a factorial bound. So an entire function which is very small
at many points of a short segment, and bounded on a larger circle, is small near the segment. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Polynomial Finset
open scoped Topology Nat NNReal

/-! ## Equally spaced nodes -/

private theorem range_erase_eq (K i : ℕ) (hi : i ≤ K) :
    (range (K + 1)).erase i = range i ∪ Ico (i + 1) (K + 1) := by
  ext j
  simp only [mem_erase, mem_range, mem_union, mem_Ico]
  omega

/-- The product of the distances of an integer to the other integers of an interval. -/
theorem prod_erase_abs_sub (K i : ℕ) (hi : i ≤ K) :
    ∏ j ∈ (range (K + 1)).erase i, |(i : ℝ) - j| = (i ! : ℝ) * ((K - i) ! : ℝ) := by
  have disjoint : Disjoint (range i) (Ico (i + 1) (K + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [mem_range, mem_Ico] at hj hj'
    omega
  rw [range_erase_eq K i hi, prod_union disjoint]
  congr 1
  · have reflect := prod_range_reflect (fun t : ℕ => ((t : ℝ) + 1)) i
    have below : ∀ j ∈ range i, |(i : ℝ) - j| = ((i - 1 - j : ℕ) : ℝ) + 1 := by
      intro j hj
      simp only [mem_range] at hj
      have hj' : (j : ℝ) < i := by exact_mod_cast hj
      rw [abs_of_pos (by linarith)]
      have : (i - 1 - j : ℕ) + 1 = i - j := by omega
      rw [← Nat.cast_add_one, this, Nat.cast_sub hj.le]
    rw [prod_congr rfl below, reflect]
    have := prod_range_add_one_eq_factorial i
    exact_mod_cast this
  · rw [prod_Ico_eq_prod_range]
    have above : ∀ t ∈ range (K + 1 - (i + 1)), |(i : ℝ) - ((i + 1 + t : ℕ) : ℝ)| = (t : ℝ) + 1 := by
      intro t _
      push_cast
      rw [show (i : ℝ) - (i + 1 + t) = -(t + 1) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [prod_congr rfl above, show K + 1 - (i + 1) = K - i by omega]
    have := prod_range_add_one_eq_factorial (K - i)
    exact_mod_cast this

/-- The inverse products of factorials sum to a power of two over a factorial. -/
theorem sum_inv_factorial_mul (K : ℕ) :
    ∑ i ∈ range (K + 1), ((i ! : ℝ) * ((K - i) ! : ℝ))⁻¹ = 2 ^ K / (K ! : ℝ) := by
  have each : ∀ i ∈ range (K + 1), ((i ! : ℝ) * ((K - i) ! : ℝ))⁻¹ = (K.choose i : ℝ) / (K ! : ℝ) := by
    intro i hi
    simp only [mem_range] at hi
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp hi)
    have h' : (K.choose i : ℝ) * (i ! : ℝ) * ((K - i) ! : ℝ) = (K ! : ℝ) := by exact_mod_cast h
    have f0 : (K ! : ℝ) ≠ 0 := by positivity
    have f1 : (i ! : ℝ) ≠ 0 := by positivity
    have f2 : ((K - i) ! : ℝ) ≠ 0 := by positivity
    have f3 : (K.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp hi)).ne'
    rw [← h']
    field_simp
  rw [sum_congr rfl each, ← sum_div]
  congr 1
  have := Nat.sum_range_choose K
  exact_mod_cast this

/-- The Lagrange basis at equally spaced nodes on a line, at a point within `ρ` of all nodes. -/
theorem sum_norm_basis_le {K : ℕ} {δ ρ : ℝ} (hδ : 0 < δ) {ω z : ℂ} (hω : ‖ω‖ = 1)
    (near : ∀ j < K + 1, ‖z - (j : ℂ) * ((δ : ℂ) * ω)‖ ≤ ρ) :
    ∑ i ∈ range (K + 1), ‖eval z (Lagrange.basis (range (K + 1)) (fun j : ℕ => (j : ℂ) * ((δ : ℂ) * ω)) i)‖ ≤
      (2 * ρ / δ) ^ K / (K ! : ℝ) := by
  set v : ℕ → ℂ := fun j => (j : ℂ) * ((δ : ℂ) * ω) with hv
  have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans (near 0 (Nat.succ_pos K))
  have dist (i j : ℕ) : ‖v i - v j‖ = |(i : ℝ) - j| * δ := by
    simp only [hv]
    rw [← sub_mul, norm_mul, norm_mul, hω, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    congr 1
    rw [show (i : ℂ) - j = ((i : ℝ) - j : ℝ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
  have each : ∀ i ∈ range (K + 1), ‖eval z (Lagrange.basis (range (K + 1)) v i)‖ ≤
      (ρ / δ) ^ K * ((i ! : ℝ) * ((K - i) ! : ℝ))⁻¹ := by
    intro i hi
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have form : eval z (Lagrange.basis (range (K + 1)) v i) =
        ∏ j ∈ (range (K + 1)).erase i, ((v i - v j)⁻¹ * (z - v j)) := by
      simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
    rw [form, norm_prod]
    have term : ∀ j ∈ (range (K + 1)).erase i, ‖(v i - v j)⁻¹ * (z - v j)‖ ≤ ρ / δ * |(i : ℝ) - j|⁻¹ := by
      intro j hj
      have hji : j ≠ i := ne_of_mem_erase hj
      have hj' : j < K + 1 := mem_range.mp (mem_of_mem_erase hj)
      have pos : 0 < |(i : ℝ) - j| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hji.symm))
      rw [norm_mul, norm_inv, dist]
      calc (|(i : ℝ) - j| * δ)⁻¹ * ‖z - v j‖ ≤ (|(i : ℝ) - j| * δ)⁻¹ * ρ :=
            mul_le_mul_of_nonneg_left (near j hj') (by positivity)
        _ = ρ / δ * |(i : ℝ) - j|⁻¹ := by field_simp
    calc ∏ j ∈ (range (K + 1)).erase i, ‖(v i - v j)⁻¹ * (z - v j)‖
        ≤ ∏ j ∈ (range (K + 1)).erase i, (ρ / δ * |(i : ℝ) - j|⁻¹) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) term
      _ = (ρ / δ) ^ K * (∏ j ∈ (range (K + 1)).erase i, |(i : ℝ) - j|)⁻¹ := by
          rw [prod_mul_distrib, prod_const, card_erase_of_mem hi, card_range, Nat.add_sub_cancel, prod_inv_distrib]
      _ = (ρ / δ) ^ K * ((i ! : ℝ) * ((K - i) ! : ℝ))⁻¹ := by rw [prod_erase_abs_sub K i hiK]
  calc ∑ i ∈ range (K + 1), ‖eval z (Lagrange.basis (range (K + 1)) v i)‖
      ≤ ∑ i ∈ range (K + 1), (ρ / δ) ^ K * ((i ! : ℝ) * ((K - i) ! : ℝ))⁻¹ := sum_le_sum each
    _ = (ρ / δ) ^ K * (2 ^ K / (K ! : ℝ)) := by rw [← mul_sum, sum_inv_factorial_mul]
    _ = (2 * ρ / δ) ^ K / (K ! : ℝ) := by rw [mul_div_assoc, mul_pow, mul_div_assoc]; ring

/-! ## The Taylor polynomial of an entire function -/

/-- The coefficients of the Cauchy series on a circle where the function is bounded. -/
theorem norm_cauchyPowerSeries_le_of_bound {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (bound : ∀ w ∈ sphere c R, ‖f w‖ ≤ M) (n : ℕ) : ‖cauchyPowerSeries f c R n‖ ≤ M * R⁻¹ ^ n := by
  refine (norm_cauchyPowerSeries_le f c R n).trans ?_
  rw [abs_of_pos hR]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have integral : (∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap c R θ)‖) ≤ M * (2 * Real.pi) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ => ‖f (circleMap c R θ)‖) (C := M) (fun θ _ => by
        rw [norm_norm]
        have on := circleMap_mem_sphere' c R θ
        rw [abs_of_pos hR] at on
        exact bound _ on)
    rw [sub_zero, abs_of_pos (by positivity)] at h
    exact (le_abs_self _).trans h
  calc (2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap c R θ)‖
      ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) := mul_le_mul_of_nonneg_left integral (by positivity)
    _ = M := by rw [mul_comm M, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The Taylor series of an entire function on a disc. -/
theorem hasSum_taylor {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {R : ℝ} (hR : 0 < R) {y : ℂ} (hy : ‖y‖ < R) :
    HasSum (fun n => y ^ n * (cauchyPowerSeries f c R).coeff n) (f (c + y)) := by
  lift R to ℝ≥0 using hR.le
  have series := hf.differentiableOn.hasFPowerSeriesOnBall (R := R) (c := c) (by exact_mod_cast hR)
  have inside : y ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.eball_coe, mem_ball, dist_zero_right]
    exact hy
  have sum := series.hasSum inside
  simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] using sum

/-- An entire function bounded on a circle is near its Taylor polynomial at half the radius, within the geometric
tail. -/
theorem norm_sub_taylor_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (bound : ∀ w ∈ sphere c R, ‖f w‖ ≤ M) (K : ℕ) {y : ℂ} (hy : ‖y‖ ≤ R / 2) :
    ‖f (c + y) - ∑ n ∈ range K, y ^ n * (cauchyPowerSeries f c R).coeff n‖ ≤ 2 * M * (‖y‖ / R) ^ K := by
  have sum := hasSum_taylor hf (c := c) hR (lt_of_le_of_lt hy (by linarith))
  have tail := (hasSum_nat_add_iff' K).mpr sum
  have r0 : 0 ≤ ‖y‖ / R := by positivity
  have r1 : ‖y‖ / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
  have geometric : HasSum (fun i => M * (‖y‖ / R) ^ K * (‖y‖ / R) ^ i) (M * (‖y‖ / R) ^ K * (1 - ‖y‖ / R)⁻¹) :=
    (hasSum_geometric_of_lt_one r0 (by linarith)).mul_left (M * (‖y‖ / R) ^ K)
  have M0 : 0 ≤ M := (norm_nonneg _).trans (bound (c + R) (by simp [abs_of_pos hR]))
  have bounded : ∀ i, ‖y ^ (i + K) * (cauchyPowerSeries f c R).coeff (i + K)‖ ≤
      M * (‖y‖ / R) ^ K * (‖y‖ / R) ^ i := by
    intro i
    rw [norm_mul, norm_pow]
    have coeff : ‖(cauchyPowerSeries f c R).coeff (i + K)‖ ≤ M * R⁻¹ ^ (i + K) := by
      rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
      exact norm_cauchyPowerSeries_le_of_bound hR bound (i + K)
    calc ‖y‖ ^ (i + K) * ‖(cauchyPowerSeries f c R).coeff (i + K)‖ ≤ ‖y‖ ^ (i + K) * (M * R⁻¹ ^ (i + K)) :=
          mul_le_mul_of_nonneg_left coeff (by positivity)
      _ = M * (‖y‖ / R) ^ K * (‖y‖ / R) ^ i := by rw [div_eq_mul_inv]; ring
  have total := tsum_of_norm_bounded geometric bounded
  rw [tail.tsum_eq] at total
  refine total.trans ?_
  have inv : (1 - ‖y‖ / R)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc M * (‖y‖ / R) ^ K * (1 - ‖y‖ / R)⁻¹ ≤ M * (‖y‖ / R) ^ K * 2 :=
        mul_le_mul_of_nonneg_left inv (by positivity)
    _ = 2 * M * (‖y‖ / R) ^ K := by ring

/-! ## Extrapolation from a segment -/

/-- **An entire function small at equally spaced points of a short segment is small near it**: bounded by `M` on
a circle of radius `R` around the start of the segment and by `η` at the `K + 1` points of spacing `δ`, it is
bounded at a point near the segment by the values interpolated with the factorial bound of the basis, plus the
geometric tails of its Taylor polynomial. -/
theorem norm_le_of_segment {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c ω x : ℂ} {R M η δ ρ : ℝ} {K : ℕ}
    (hR : 0 < R) (hδ : 0 < δ) (hω : ‖ω‖ = 1) (bound : ∀ w ∈ sphere c R, ‖f w‖ ≤ M)
    (line : ∀ j < K + 1, ‖f (c + (j : ℂ) * ((δ : ℂ) * ω))‖ ≤ η) (length : (K : ℝ) * δ ≤ R / 2)
    (hx : ‖x - c‖ ≤ R / 2) (hρ : ‖x - c‖ + K * δ ≤ ρ) :
    ‖f x‖ ≤ (η + 2 * M * (K * δ / R) ^ (K + 1)) * ((2 * ρ / δ) ^ K / (K ! : ℝ)) +
      2 * M * (‖x - c‖ / R) ^ (K + 1) := by
  set p := cauchyPowerSeries f c R
  set v : ℕ → ℂ := fun j => (j : ℂ) * ((δ : ℂ) * ω) with hv
  set q : ℂ[X] := ∑ i : Fin (K + 1), C (p.coeff i) * X ^ (i : ℕ) with hq
  have M0 : 0 ≤ M := (norm_nonneg _).trans (bound (c + R) (by simp [abs_of_pos hR]))
  have evalq (y : ℂ) : eval y q = ∑ n ∈ range (K + 1), y ^ n * p.coeff n := by
    rw [hq, eval_finsetSum, ← Fin.sum_univ_eq_sum_range (fun n => y ^ n * p.coeff n)]
    refine sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  have degree : q.degree < #(range (K + 1)) := by
    rw [card_range]
    exact degree_sum_fin_lt _
  have injective : Set.InjOn v (range (K + 1)) := by
    intro i _ j _ h
    have ne : (δ : ℂ) * ω ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne') (by
      intro h0
      rw [h0, norm_zero] at hω
      exact zero_ne_one hω)
    have := mul_right_cancel₀ ne h
    exact_mod_cast this
  have node (j : ℕ) (hj : j < K + 1) : ‖v j‖ ≤ K * δ := by
    simp only [hv]
    rw [norm_mul, norm_mul, hω, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp hj) hδ.le
  have K0 : 0 ≤ (K : ℝ) * δ := by positivity
  have values : ∀ j ∈ range (K + 1), ‖eval (v j) q‖ ≤ η + 2 * M * (K * δ / R) ^ (K + 1) := by
    intro j hj
    have hj' := mem_range.mp hj
    have taylor := norm_sub_taylor_le hf hR bound (K + 1) ((node j hj').trans length)
    rw [← evalq] at taylor
    have small := line j hj'
    have mono : 2 * M * (‖v j‖ / R) ^ (K + 1) ≤ 2 * M * (K * δ / R) ^ (K + 1) := by
      gcongr
      exact node j hj'
    calc ‖eval (v j) q‖ ≤ ‖f (c + v j)‖ + ‖f (c + v j) - eval (v j) q‖ := by
          have := norm_sub_le (f (c + v j)) (f (c + v j) - eval (v j) q)
          rwa [sub_sub_cancel] at this
      _ ≤ η + 2 * M * (K * δ / R) ^ (K + 1) := add_le_add small (taylor.trans mono)
  have interpolate := Lagrange.eq_interpolate injective degree
  have atx : ‖eval (x - c) q‖ ≤ (η + 2 * M * (K * δ / R) ^ (K + 1)) * ((2 * ρ / δ) ^ K / (K ! : ℝ)) := by
    rw [interpolate, Lagrange.interpolate_apply, eval_finsetSum]
    refine (norm_sum_le _ _).trans ?_
    have basis := sum_norm_basis_le (K := K) hδ hω (z := x - c) (ρ := ρ) fun j hj => by
      refine (norm_sub_le _ _).trans ?_
      have := node j hj
      simp only [hv] at this
      linarith
    calc ∑ i ∈ range (K + 1), ‖eval (x - c) (C (eval (v i) q) * Lagrange.basis (range (K + 1)) v i)‖
        ≤ ∑ i ∈ range (K + 1), (η + 2 * M * (K * δ / R) ^ (K + 1)) *
            ‖eval (x - c) (Lagrange.basis (range (K + 1)) v i)‖ := by
          refine sum_le_sum fun i hi => ?_
          rw [eval_mul, eval_C, norm_mul]
          exact mul_le_mul_of_nonneg_right (values i hi) (norm_nonneg _)
      _ = (η + 2 * M * (K * δ / R) ^ (K + 1)) *
            ∑ i ∈ range (K + 1), ‖eval (x - c) (Lagrange.basis (range (K + 1)) v i)‖ := by rw [mul_sum]
      _ ≤ (η + 2 * M * (K * δ / R) ^ (K + 1)) * ((2 * ρ / δ) ^ K / (K ! : ℝ)) := by
          refine mul_le_mul_of_nonneg_left basis ?_
          have := (norm_nonneg _).trans (values 0 (mem_range.mpr (Nat.succ_pos K)))
          exact this
  have taylor := norm_sub_taylor_le hf hR bound (K + 1) hx
  rw [add_sub_cancel, ← evalq] at taylor
  calc ‖f x‖ ≤ ‖eval (x - c) q‖ + ‖f x - eval (x - c) q‖ := by
        have := norm_add_le (eval (x - c) q) (f x - eval (x - c) q)
        rwa [add_sub_cancel] at this
    _ ≤ _ := add_le_add atx taylor

/-- The segment bound with a free number of points on a segment of length `H` at distance `y`. -/
theorem norm_le_of_segment_pow {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c ω x : ℂ} {M η y H : ℝ} (hω : ‖ω‖ = 1)
    (bound : ∀ w ∈ sphere c 1, ‖f w‖ ≤ M) (line : ∀ t ∈ Set.Icc (0 : ℝ) H, ‖f (c + (t : ℂ) * ω)‖ ≤ η)
    (hx : ‖x - c‖ ≤ y) (H0 : 0 < H) (small : y + H ≤ 1 / 2) (K : ℕ) :
    ‖f x‖ ≤ η * (2 * Real.exp 1 * (y + H) / H) ^ K + 2 * M * (y + H) * (2 * Real.exp 1 * (y + H)) ^ K := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (bound (c + 1) (by simp))
  have y0 : 0 ≤ y := (norm_nonneg _).trans hx
  have η0 : 0 ≤ η := (norm_nonneg _).trans (line 0 ⟨le_rfl, H0.le⟩)
  have e1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  rcases Nat.eq_zero_or_pos K with rfl | Kpos
  · have h := norm_le_of_segment (K := 0) (δ := H) (ρ := y + H) (η := η) (x := x) hf one_pos H0 hω bound
      (fun j hj => by
        obtain rfl : j = 0 := by omega
        simpa using line 0 ⟨le_rfl, H0.le⟩) (by simp) (by linarith) (by simp only [CharP.cast_eq_zero, zero_mul, add_zero]; linarith)
    simp only [CharP.cast_eq_zero, zero_mul, zero_div, zero_add, pow_one, mul_zero, add_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one, div_one] at h
    simp only [pow_zero, mul_one]
    nlinarith [norm_nonneg (x - c)]
  · set δ := H / K with hδ
    have K0 : (0 : ℝ) < K := by exact_mod_cast Kpos
    have δ0 : 0 < δ := div_pos H0 K0
    have Kδ : (K : ℝ) * δ = H := by rw [hδ]; field_simp
    have h := norm_le_of_segment (K := K) (δ := δ) (ρ := y + H) (η := η) (x := x) hf one_pos δ0 hω bound
      (fun j hj => by
        have := line ((j : ℝ) * δ) ⟨by positivity, by
          rw [← Kδ]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp hj) δ0.le⟩
        simpa [mul_assoc] using this) (by rw [Kδ]; linarith) (by linarith) (by rw [Kδ]; linarith)
    rw [Kδ, div_one, div_one] at h
    have fact : (2 * (y + H) / δ) ^ K / (K ! : ℝ) ≤ (2 * Real.exp 1 * (y + H) / H) ^ K := by
      have e := Real.pow_div_factorial_le_exp (x := (K : ℝ)) K0.le K
      have eq1 : (2 * (y + H) / δ) ^ K / (K ! : ℝ) = (2 * (y + H) / H) ^ K * ((K : ℝ) ^ K / (K ! : ℝ)) := by
        rw [hδ, show 2 * (y + H) / (H / K) = (2 * (y + H) / H) * K by field_simp, mul_pow, mul_div_assoc]
      have eq2 : (2 * Real.exp 1 * (y + H) / H) ^ K = (2 * (y + H) / H) ^ K * Real.exp 1 ^ K := by
        rw [show 2 * Real.exp 1 * (y + H) / H = (2 * (y + H) / H) * Real.exp 1 by ring, mul_pow]
      rw [eq1, eq2]
      exact mul_le_mul_of_nonneg_left (e.trans_eq (by rw [← Real.exp_nat_mul, mul_one])) (by positivity)
    have yK : y ^ (K + 1) ≤ y * (2 * Real.exp 1 * (y + H)) ^ K := by
      rw [pow_succ, mul_comm]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0 ?_ K) y0
      nlinarith
    have xK : ‖x - c‖ ^ (K + 1) ≤ y ^ (K + 1) := pow_le_pow_left₀ (norm_nonneg _) hx _
    have HK : H ^ (K + 1) * (2 * Real.exp 1 * (y + H) / H) ^ K = H * (2 * Real.exp 1 * (y + H)) ^ K := by
      rw [pow_succ, div_pow]
      field_simp
    calc ‖f x‖ ≤ (η + 2 * M * H ^ (K + 1)) * ((2 * (y + H) / δ) ^ K / (K ! : ℝ)) +
          2 * M * ‖x - c‖ ^ (K + 1) := h
      _ ≤ (η + 2 * M * H ^ (K + 1)) * (2 * Real.exp 1 * (y + H) / H) ^ K + 2 * M * (y * (2 * Real.exp 1 * (y + H)) ^ K) :=
          add_le_add (mul_le_mul_of_nonneg_left fact (by positivity))
            (mul_le_mul_of_nonneg_left (xK.trans yK) (by positivity))
      _ = η * (2 * Real.exp 1 * (y + H) / H) ^ K + 2 * M * (y + H) * (2 * Real.exp 1 * (y + H)) ^ K := by
          rw [add_mul, mul_assoc (2 * M), HK]; ring

/-- A number of points for the segment bound. -/
private theorem exists_points {A B ρ H κ T : ℝ} (H0 : 0 < H) (ρ0 : 0 < ρ) (κ0 : 0 < κ) (κ1 : κ ≤ 1)
    (thick : κ * ρ ^ 2 ≤ H) (small : 2 * Real.exp 1 * ρ ≤ Real.exp (-1)) (T0 : 0 < T) (T1 : T ≤ 1) (B0 : 0 ≤ B)
    (large : 2 * (B + Real.log (4 / T)) * (3 + Real.log (2 * Real.exp 1 / κ)) + Real.log (2 / T) ≤ A) :
    ∃ K : ℕ, Real.exp (-A) * (2 * Real.exp 1 * ρ / H) ^ K + 2 * Real.exp B * ρ * (2 * Real.exp 1 * ρ) ^ K ≤ T := by
  have e0 : 0 < Real.exp 1 := Real.exp_pos 1
  have e1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have pos2 : 0 < 2 * Real.exp 1 * ρ := by positivity
  have em : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have ρhalf : ρ ≤ 1 / 2 := by nlinarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / (2 * Real.exp 1 * ρ)) := ⟨_, rfl⟩
  have L1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ pos2]
    calc Real.exp 1 * (2 * Real.exp 1 * ρ) ≤ Real.exp 1 * Real.exp (-1) := mul_le_mul_of_nonneg_left small e0.le
      _ = 1 := by rw [← Real.exp_add]; simp
  have L0 : 0 < L := by linarith
  have expL : Real.exp (-L) = 2 * Real.exp 1 * ρ := by
    rw [hL, Real.log_div one_ne_zero pos2.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log pos2]
  obtain ⟨X, hX⟩ : ∃ X, X = B + Real.log (4 / T) := ⟨_, rfl⟩
  have log4 : 0 < Real.log (4 / T) := Real.log_pos (by rw [lt_div_iff₀ T0]; linarith)
  have X0 : 0 < X := by rw [hX]; linarith
  have expX : Real.exp (-X) = Real.exp (-B) * (T / 4) := by
    rw [hX, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div]
  have eB : Real.exp B * Real.exp (-B) = 1 := by rw [← Real.exp_add]; simp
  have logT : 0 ≤ Real.log (2 / T) := Real.log_nonneg (by rw [le_div_iff₀ T0]; linarith)
  obtain ⟨a, ha⟩ : ∃ a, a = Real.log (2 * Real.exp 1 / κ) := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by
    rw [ha]
    exact Real.log_nonneg (by rw [le_div_iff₀ κ0]; nlinarith)
  rw [← hX, ← ha] at large
  have first : Real.exp (-A) ≤ T / 2 := by
    have : Real.log (2 / T) ≤ A := by nlinarith
    calc Real.exp (-A) ≤ Real.exp (-Real.log (2 / T)) := Real.exp_le_exp.mpr (by linarith)
      _ = T / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have Mbig : 0 ≤ Real.exp B := (Real.exp_pos B).le
  by_cases few : X ≤ L
  · refine ⟨0, ?_⟩
    simp only [pow_zero, mul_one]
    have ρL : 2 * Real.exp 1 * ρ ≤ Real.exp (-X) := by rw [← expL]; exact Real.exp_le_exp.mpr (by linarith)
    rw [expX] at ρL
    have : Real.exp B * (2 * Real.exp 1 * ρ) ≤ T / 4 := by
      calc Real.exp B * (2 * Real.exp 1 * ρ) ≤ Real.exp B * (Real.exp (-B) * (T / 4)) :=
            mul_le_mul_of_nonneg_left ρL Mbig
        _ = T / 4 := by rw [← mul_assoc, eB, one_mul]
    have : 2 * Real.exp B * ρ ≤ T / 2 := by nlinarith
    linarith
  · push Not at few
    obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈X / L⌉₊ := ⟨_, rfl⟩
    have KX : X / L ≤ K := by rw [hK]; exact Nat.le_ceil _
    have KL : X ≤ K * L := by rwa [div_le_iff₀ L0] at KX
    have Kup : (K : ℝ) * L ≤ 2 * X := by
      have c1 := Nat.ceil_lt_add_one (show 0 ≤ X / L by positivity)
      rw [← hK] at c1
      have := mul_le_mul_of_nonneg_right c1.le L0.le
      have eq : (X / L + 1) * L = X + L := by field_simp
      linarith
    refine ⟨K, ?_⟩
    have second : 2 * Real.exp B * ρ * (2 * Real.exp 1 * ρ) ^ K ≤ T / 2 := by
      have pw : (2 * Real.exp 1 * ρ) ^ K = Real.exp (-(K * L)) := by
        rw [← expL, ← Real.exp_nat_mul]
        congr 1
        ring
      have le : Real.exp (-(K * L)) ≤ Real.exp (-X) := Real.exp_le_exp.mpr (by linarith)
      rw [pw]
      calc 2 * Real.exp B * ρ * Real.exp (-(K * L)) ≤ 2 * Real.exp B * ρ * Real.exp (-X) :=
            mul_le_mul_of_nonneg_left le (by positivity)
        _ = 2 * ρ * (Real.exp B * Real.exp (-B)) * (T / 4) := by rw [expX]; ring
        _ ≤ T / 2 := by rw [eB]; nlinarith [mul_le_mul_of_nonneg_right ρhalf T0.le]
    have ratio : 2 * Real.exp 1 * ρ / H ≤ Real.exp (L * (3 + a)) := by
      have r1 : 2 * Real.exp 1 * ρ / H ≤ 2 * Real.exp 1 / (κ * ρ) := by
        rw [div_le_div_iff₀ H0 (by positivity)]
        nlinarith
      refine r1.trans ?_
      have eqlog : Real.log (2 * Real.exp 1 / (κ * ρ)) = a + Real.log (2 * Real.exp 1) + L := by
        rw [ha, hL, ← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
        congr 1
        field_simp
      rw [← Real.exp_log (show 0 < 2 * Real.exp 1 / (κ * ρ) by positivity), eqlog]
      refine Real.exp_le_exp.mpr ?_
      have l2e : Real.log (2 * Real.exp 1) ≤ 2 := by
        rw [Real.log_mul two_ne_zero e0.ne', Real.log_exp]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have grow : a ≤ L * a := le_mul_of_one_le_left a0 L1
      have expand : L * (3 + a) = 3 * L + L * a := by ring
      linarith
    have firstK : Real.exp (-A) * (2 * Real.exp 1 * ρ / H) ^ K ≤ T / 2 := by
      have pw : (2 * Real.exp 1 * ρ / H) ^ K ≤ Real.exp (L * (3 + a)) ^ K :=
        pow_le_pow_left₀ (by positivity) ratio K
      have expo : (K : ℝ) * (L * (3 + a)) ≤ 2 * X * (3 + a) := by
        have := mul_le_mul_of_nonneg_right Kup (show 0 ≤ 3 + a by linarith)
        linarith [show (K : ℝ) * (L * (3 + a)) = (K * L) * (3 + a) by ring]
      have pw' : Real.exp (L * (3 + a)) ^ K = Real.exp (K * (L * (3 + a))) := (Real.exp_nat_mul _ _).symm
      calc Real.exp (-A) * (2 * Real.exp 1 * ρ / H) ^ K ≤ Real.exp (-A) * Real.exp (2 * X * (3 + a)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            rw [pw'] at pw
            exact pw.trans (Real.exp_le_exp.mpr expo)
        _ = Real.exp (-(A - 2 * X * (3 + a))) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-Real.log (2 / T)) := Real.exp_le_exp.mpr (by linarith)
        _ = T / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith

/-- **An entire function exponentially small on a short segment near a point is small at the point**, when the
segment is not too thin against its distance and the smallness beats a multiple of the logarithm of its bound on
the unit circle. -/
theorem norm_le_of_segment_small {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c ω x : ℂ} {A B y H κ T : ℝ} (hω : ‖ω‖ = 1)
    (bound : ∀ w ∈ sphere c 1, ‖f w‖ ≤ Real.exp B)
    (line : ∀ t ∈ Set.Icc (0 : ℝ) H, ‖f (c + (t : ℂ) * ω)‖ ≤ Real.exp (-A))
    (hx : ‖x - c‖ ≤ y) (H0 : 0 < H) (κ0 : 0 < κ) (κ1 : κ ≤ 1) (thick : κ * (y + H) ^ 2 ≤ H)
    (small : 2 * Real.exp 1 * (y + H) ≤ Real.exp (-1)) (T0 : 0 < T) (T1 : T ≤ 1) (B0 : 0 ≤ B)
    (large : 2 * (B + Real.log (4 / T)) * (3 + Real.log (2 * Real.exp 1 / κ)) + Real.log (2 / T) ≤ A) :
    ‖f x‖ ≤ T := by
  have y0 : 0 ≤ y := (norm_nonneg _).trans hx
  have half : y + H ≤ 1 / 2 := by
    have e1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have em : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith
  obtain ⟨K, hK⟩ := exists_points H0 (by linarith) κ0 κ1 thick small T0 T1 B0 large
  exact (norm_le_of_segment_pow hf hω bound line hx H0 half K).trans hK

#print axioms prod_erase_abs_sub
#print axioms sum_inv_factorial_mul
#print axioms sum_norm_basis_le
#print axioms norm_cauchyPowerSeries_le_of_bound
#print axioms hasSum_taylor
#print axioms norm_sub_taylor_le
#print axioms norm_le_of_segment
#print axioms norm_le_of_segment_pow
#print axioms norm_le_of_segment_small

end Hilbert16.CleanRoom
