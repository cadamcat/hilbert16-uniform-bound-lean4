import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.Blueprint.Controls
/-! # Exponentials of inner factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Taylor coefficients at `0` of `t ↦ exp (c * ∑ l, b l * t ^ l)`, given by the derivative
recursion `(k + 1) e_{k+1} = ∑_{l ≤ k} c (l + 1) b (l + 1) e_{k - l}`. -/
private def expSeq (c : ℂ) (b : ℕ → ℂ) (k : ℕ) : ℂ :=
  match k with
  | 0 => Complex.exp (c * b 0)
  | k + 1 => (∑ l ∈ Finset.range (k + 1), c * ((l : ℂ) + 1) * b (l + 1) * expSeq c b (k - l)) /
      ((k : ℂ) + 1)
termination_by k
decreasing_by all_goals omega

private theorem expSeq_zero (c : ℂ) (b : ℕ → ℂ) : expSeq c b 0 = Complex.exp (c * b 0) := by
  rw [expSeq]

private theorem expSeq_succ (c : ℂ) (b : ℕ → ℂ) (k : ℕ) :
    expSeq c b (k + 1) = (∑ l ∈ Finset.range (k + 1), c * ((l : ℂ) + 1) * b (l + 1) *
      expSeq c b (k - l)) / ((k : ℂ) + 1) := by
  rw [expSeq]

/-- The exponential is Lipschitz on a disc: if `‖a‖, ‖b‖ ≤ M` then `‖exp a - exp b‖ ≤ 2 e^M ‖a - b‖`. -/
private theorem norm_exp_sub_exp_le' {a b : ℂ} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ‖Complex.exp a - Complex.exp b‖ ≤ 2 * Real.exp M * ‖a - b‖ := by
  have hexpM : ∀ z : ℂ, ‖z‖ ≤ M → ‖Complex.exp z‖ ≤ Real.exp M := by
    intro z hz
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)
  by_cases h1 : ‖a - b‖ ≤ 1
  · have hsplit : Complex.exp a = Complex.exp b * Complex.exp (a - b) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hfac : Complex.exp a - Complex.exp b = Complex.exp b * (Complex.exp (a - b) - 1) := by
      rw [hsplit]; ring
    rw [hfac, norm_mul]
    have h2 := Complex.norm_exp_sub_one_le h1
    have h3 := hexpM b hb
    calc ‖Complex.exp b‖ * ‖Complex.exp (a - b) - 1‖ ≤ Real.exp M * (2 * ‖a - b‖) :=
          mul_le_mul h3 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = 2 * Real.exp M * ‖a - b‖ := by ring
  · have h1' : 1 < ‖a - b‖ := not_le.mp h1
    have h3 := hexpM a ha
    have h4 := hexpM b hb
    calc ‖Complex.exp a - Complex.exp b‖ ≤ ‖Complex.exp a‖ + ‖Complex.exp b‖ := norm_sub_le _ _
      _ ≤ 2 * Real.exp M := by linarith
      _ ≤ 2 * Real.exp M * ‖a - b‖ := le_mul_of_one_le_right (by positivity) h1'.le

/-- A family of coefficients `b l x` that are analytic in `x` gives analytic `expSeq` in `x`. -/
private theorem expSeq_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {c : ℂ} {b : ℕ → E → ℂ} (hb : ∀ l, AnalyticOnNhd ℂ (b l) U) (k : ℕ) :
    AnalyticOnNhd ℂ (fun x => expSeq c (fun l => b l x) k) U := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · have hfun : (fun x => expSeq c (fun l => b l x) 0) = fun x => Complex.exp (c * b 0 x) := by
        funext x; rw [expSeq_zero]
      rw [hfun]
      exact (analyticOnNhd_const.mul (hb 0)).cexp
    · have hfun : (fun x => expSeq c (fun l => b l x) (k + 1)) = fun x =>
          (∑ l ∈ Finset.range (k + 1), c * ((l : ℂ) + 1) * b (l + 1) x *
            expSeq c (fun l => b l x) (k - l)) / ((k : ℂ) + 1) := by
        funext x; rw [expSeq_succ]
      rw [hfun]
      refine AnalyticOnNhd.div_const ?_
      intro z hz
      exact Finset.analyticAt_fun_sum _ (fun l _ =>
        (((analyticOnNhd_const (v := c * ((l : ℂ) + 1))).mul (hb (l + 1))).mul
          (ih (k - l) (by omega))) z hz)

/-- The `i`-th derivative at `0` of a polynomial `∑_{j<M} a_j t^j`. -/
private theorem iteratedDeriv_poly_zero (M i : ℕ) (a : ℕ → ℂ) :
    iteratedDeriv i (fun t : ℂ => ∑ j ∈ Finset.range M, a j * t ^ j) 0 =
      if i < M then (i.factorial : ℂ) * a i else 0 := by
  have hcd : ∀ j ∈ Finset.range M, ContDiffAt ℂ i (fun t : ℂ => a j * t ^ j) 0 := fun j _ =>
    contDiffAt_const.mul (contDiff_id.pow j).contDiffAt
  rw [iteratedDeriv_fun_sum hcd]
  have hterm : ∀ j ∈ Finset.range M, iteratedDeriv i (fun t : ℂ => a j * t ^ j) 0 =
      a j * ((j.descFactorial i : ℂ) * (0 : ℂ) ^ (j - i)) := by
    intro j _
    rw [iteratedDeriv_const_mul _ (contDiff_id.pow j).contDiffAt]
    simp [iteratedDeriv_pow]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp only [Nat.sub_self, pow_zero, Nat.descFactorial_self, mul_one]
      push_cast
      ring
    · intro j _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      · simp [zero_pow (by omega : j - i ≠ 0)]
    · intro hni
      exact absurd (Finset.mem_range.mpr hi) hni
  · apply Finset.sum_eq_zero
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : j < i)]

/-- Derivative of `exp (c * P)` for a polynomial `P = ∑_{l ≤ M} b_l s^l` with `b_{M+1} = 0`. -/
private theorem expPoly_hasDerivAt (c : ℂ) (b : ℕ → ℂ) (M : ℕ) (hb : b (M + 1) = 0) (t : ℂ) :
    HasDerivAt (fun s : ℂ => Complex.exp (c * ∑ l ∈ Finset.range (M + 1), b l * s ^ l))
      ((∑ i ∈ Finset.range (M + 1), c * ((i : ℂ) + 1) * b (i + 1) * t ^ i) *
        Complex.exp (c * ∑ l ∈ Finset.range (M + 1), b l * t ^ l)) t := by
  have hP : HasDerivAt (fun s : ℂ => ∑ l ∈ Finset.range (M + 1), b l * s ^ l)
      (∑ l ∈ Finset.range (M + 1), b l * ((l : ℂ) * t ^ (l - 1))) t := by
    apply HasDerivAt.fun_sum
    intro l _
    exact (hasDerivAt_pow l t).const_mul (b l)
  have hE := ((hP.const_mul c).cexp)
  have hid : c * ∑ l ∈ Finset.range (M + 1), b l * ((l : ℂ) * t ^ (l - 1)) =
      ∑ i ∈ Finset.range (M + 1), c * ((i : ℂ) + 1) * b (i + 1) * t ^ i := by
    rw [Finset.sum_range_succ' (fun l => b l * ((l : ℂ) * t ^ (l - 1))),
      Finset.sum_range_succ (fun i => c * ((i : ℂ) + 1) * b (i + 1) * t ^ i), hb]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  convert hE using 1
  rw [hid]
  ring

/-- The Taylor coefficients of `exp (c * P)` at `0` are the factorials times the recursion values. -/
private theorem iteratedDeriv_expPoly_eq (c : ℂ) (b : ℕ → ℂ) (M : ℕ)
    (hb : ∀ l, M + 1 ≤ l → b l = 0) (k : ℕ) :
    iteratedDeriv k (fun s : ℂ => Complex.exp (c * ∑ l ∈ Finset.range (M + 1), b l * s ^ l)) 0 =
      (k.factorial : ℂ) * expSeq c b k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [iteratedDeriv_zero, expSeq_zero]
      have h0 : ∑ l ∈ Finset.range (M + 1), b l * (0 : ℂ) ^ l = b 0 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro l _ hl
          simp [zero_pow hl]
        · intro h
          exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) h
      simp [h0]
    · have hT : ∀ i : ℕ, iteratedDeriv i (fun t : ℂ => ∑ j ∈ Finset.range (M + 1),
          c * ((j : ℂ) + 1) * b (j + 1) * t ^ j) 0 =
          (i.factorial : ℂ) * (c * ((i : ℂ) + 1) * b (i + 1)) := by
        intro i
        rw [iteratedDeriv_poly_zero]
        split_ifs with hi
        · rfl
        · have hbi : b (i + 1) = 0 := hb (i + 1) (by omega)
          simp [hbi]
      have hderiv : deriv (fun s : ℂ => Complex.exp (c * ∑ l ∈ Finset.range (M + 1), b l * s ^ l)) =
          fun t => (∑ j ∈ Finset.range (M + 1), c * ((j : ℂ) + 1) * b (j + 1) * t ^ j) *
            Complex.exp (c * ∑ l ∈ Finset.range (M + 1), b l * t ^ l) := by
        funext t
        exact (expPoly_hasDerivAt c b M (hb (M + 1) (by omega)) t).deriv
      have hD : ContDiffAt ℂ k (fun t : ℂ => ∑ j ∈ Finset.range (M + 1),
          c * ((j : ℂ) + 1) * b (j + 1) * t ^ j) 0 := by fun_prop
      have hf : ContDiffAt ℂ k (fun s : ℂ => Complex.exp (c * ∑ l ∈ Finset.range (M + 1),
          b l * s ^ l)) 0 := by fun_prop
      rw [iteratedDeriv_succ', hderiv, iteratedDeriv_fun_mul hD hf]
      have hterm_eq : ∑ i ∈ Finset.range (k + 1),
          ((k.choose i : ℕ) : ℂ) * iteratedDeriv i (fun t : ℂ => ∑ j ∈ Finset.range (M + 1),
            c * ((j : ℂ) + 1) * b (j + 1) * t ^ j) 0 *
            iteratedDeriv (k - i) (fun s : ℂ => Complex.exp (c * ∑ l ∈ Finset.range (M + 1),
              b l * s ^ l)) 0 =
          ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℕ) : ℂ) *
            ((i.factorial : ℂ) * (c * ((i : ℂ) + 1) * b (i + 1))) *
            (((k - i).factorial : ℂ) * expSeq c b (k - i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hik : i < k + 1 := Finset.mem_range.mp hi
        rw [hT i, ih (k - i) (by omega)]
      have hsum : ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℕ) : ℂ) *
          ((i.factorial : ℂ) * (c * ((i : ℂ) + 1) * b (i + 1))) *
          (((k - i).factorial : ℂ) * expSeq c b (k - i)) =
          (k.factorial : ℂ) * ∑ i ∈ Finset.range (k + 1),
            c * ((i : ℂ) + 1) * b (i + 1) * expSeq c b (k - i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hc : ((k.choose i : ℕ) : ℂ) * ((i.factorial : ℕ) : ℂ) * ((k - i).factorial : ℂ) =
            ((k.factorial : ℕ) : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
        linear_combination (c * ((i : ℂ) + 1) * b (i + 1) * expSeq c b (k - i)) * hc
      have hkne : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
      have hS : ∑ i ∈ Finset.range (k + 1), c * ((i : ℂ) + 1) * b (i + 1) * expSeq c b (k - i) =
          ((k : ℂ) + 1) * expSeq c b (k + 1) := by
        rw [expSeq_succ, mul_div_cancel₀ _ hkne]
      rw [hterm_eq, hsum, hS, Nat.factorial_succ]
      push_cast
      ring

/-- The exponential of a polynomial with coefficients `b_l` (zero beyond degree `M`) is the sum of the
series with the coefficients `expSeq c b k`, at every point. -/
private theorem expPoly_hasSum (c : ℂ) (b : ℕ → ℂ) (M : ℕ) (hb : ∀ l, M + 1 ≤ l → b l = 0)
    (x : ℂ) :
    HasSum (fun k : ℕ => expSeq c b k * x ^ k)
      (Complex.exp (c * ∑ l ∈ Finset.range (M + 1), b l * x ^ l)) := by
  have hf : Differentiable ℂ (fun s : ℂ => Complex.exp (c * ∑ l ∈ Finset.range (M + 1), b l * s ^ l)) := by
    fun_prop
  have h := Complex.hasSum_taylorSeries_of_entire hf 0 x
  convert h using 1
  funext k
  rw [iteratedDeriv_expPoly_eq c b M hb k]
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp only [sub_zero, smul_eq_mul]
  field_simp

/-- Elementary inequality: `M (t)^M ≤ t (t+1)^M` for `t = k + 1`. -/
private theorem nat_pow_key_aux (k M : ℕ) :
    (M : ℝ) * ((k : ℝ) + 1) ^ M ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) ^ M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Nat.cast_zero, pow_zero, mul_one]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have htpos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hsum : (k : ℝ) + 2 = ((k : ℝ) + 1) + 1 := by ring
  rw [hsum]
  have hinvpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hB : 1 + (M : ℝ) * (1 / ((k : ℝ) + 1)) ≤ (1 + 1 / ((k : ℝ) + 1)) ^ M :=
    one_add_mul_le_pow (by linarith) M
  have hfac : ((k : ℝ) + 1 + 1) ^ M = ((k : ℝ) + 1) ^ M * (1 + 1 / ((k : ℝ) + 1)) ^ M := by
    rw [← mul_pow]; congr 1; field_simp
  rw [hfac]
  have htM : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ M := by positivity
  have h2 : ((k : ℝ) + 1) * (1 + (M : ℝ) * (1 / ((k : ℝ) + 1))) = ((k : ℝ) + 1) + M := by
    field_simp
  calc (M : ℝ) * ((k : ℝ) + 1) ^ M ≤ (((k : ℝ) + 1) + M) * ((k : ℝ) + 1) ^ M := by
        have : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ M := by positivity
        nlinarith
    _ = ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ M * (1 + (M : ℝ) * (1 / ((k : ℝ) + 1)))) := by
        rw [← h2]; ring
    _ ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ M * (1 + 1 / ((k : ℝ) + 1)) ^ M) := by
        apply mul_le_mul_of_nonneg_left _ htpos.le
        exact mul_le_mul_of_nonneg_left hB htM


/-- Majorant for the recursion: if the weighted sums of the coefficient moduli stay below `m ≤ M`,
then `‖e_k‖ ρ^k ≤ ‖e_0‖ (k+1)^M` for all `k ≤ K`. -/
private theorem expSeq_majorant (c : ℂ) (b : ℕ → ℂ) {ρ m : ℝ} (hρ : 0 ≤ ρ) (M K : ℕ)
    (hm : ∀ k ≤ K, ∑ l ∈ Finset.range (k + 1), ‖c‖ * (l : ℝ) * ‖b l‖ * ρ ^ l ≤ m)
    (hmM : m ≤ M) :
    ∀ k ≤ K, ‖expSeq c b k‖ * ρ ^ k ≤ ‖expSeq c b 0‖ * ((k : ℝ) + 1) ^ M := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | k
    · simp
    · have hIH : ∀ j ≤ k, ‖expSeq c b j‖ * ρ ^ j ≤ ‖expSeq c b 0‖ * ((j : ℝ) + 1) ^ M :=
        fun j hj => ih j (by omega) (by omega)
      have hsumm : ∑ l ∈ Finset.range (k + 1),
          ‖c‖ * ((l : ℝ) + 1) * ‖b (l + 1)‖ * ρ ^ (l + 1) ≤ m := by
        have h := hm (k + 1) (by omega)
        rw [Finset.sum_range_succ'] at h
        simpa using h
      have he0 : 0 ≤ ‖expSeq c b 0‖ := norm_nonneg _
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hnorm_div : ‖expSeq c b (k + 1)‖ = ‖∑ l ∈ Finset.range (k + 1),
          c * ((l : ℂ) + 1) * b (l + 1) * expSeq c b (k - l)‖ / ((k : ℝ) + 1) := by
        rw [expSeq_succ, norm_div]
        congr 1
        have h1 : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [h1, Complex.norm_natCast]
        push_cast; ring
      -- termwise bound
      have hterm : ∀ l ∈ Finset.range (k + 1),
          ‖c * ((l : ℂ) + 1) * b (l + 1) * expSeq c b (k - l)‖ * ρ ^ (k + 1) ≤
            ‖c‖ * ((l : ℝ) + 1) * ‖b (l + 1)‖ * ρ ^ (l + 1) *
              (‖expSeq c b (k - l)‖ * ρ ^ (k - l)) := by
        intro l hl
        have hl' : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hp : ρ ^ (k + 1) = ρ ^ (l + 1) * ρ ^ (k - l) := by
          rw [← pow_add]; congr 1; omega
        have hn : ‖((l : ℂ) + 1)‖ = (l : ℝ) + 1 := by
          have := Complex.norm_natCast (l + 1)
          push_cast at this
          exact this
        rw [hp]
        simp only [norm_mul]
        rw [hn]
        apply le_of_eq
        ring
      have hS : ‖∑ l ∈ Finset.range (k + 1),
          c * ((l : ℂ) + 1) * b (l + 1) * expSeq c b (k - l)‖ * ρ ^ (k + 1) ≤
          ∑ l ∈ Finset.range (k + 1), ‖c‖ * ((l : ℝ) + 1) * ‖b (l + 1)‖ * ρ ^ (l + 1) *
            (‖expSeq c b 0‖ * ((k : ℝ) + 1) ^ M) := by
        have hn := norm_sum_le (Finset.range (k + 1))
          (fun l => c * ((l : ℂ) + 1) * b (l + 1) * expSeq c b (k - l))
        calc ‖∑ l ∈ Finset.range (k + 1), c * ((l : ℂ) + 1) * b (l + 1) * expSeq c b (k - l)‖ *
              ρ ^ (k + 1) ≤ (∑ l ∈ Finset.range (k + 1),
                ‖c * ((l : ℂ) + 1) * b (l + 1) * expSeq c b (k - l)‖) * ρ ^ (k + 1) :=
              mul_le_mul_of_nonneg_right hn (by positivity)
          _ = ∑ l ∈ Finset.range (k + 1),
                ‖c * ((l : ℂ) + 1) * b (l + 1) * expSeq c b (k - l)‖ * ρ ^ (k + 1) :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ l ∈ Finset.range (k + 1), ‖c‖ * ((l : ℝ) + 1) * ‖b (l + 1)‖ * ρ ^ (l + 1) *
                (‖expSeq c b (k - l)‖ * ρ ^ (k - l)) := Finset.sum_le_sum hterm
          _ ≤ ∑ l ∈ Finset.range (k + 1), ‖c‖ * ((l : ℝ) + 1) * ‖b (l + 1)‖ * ρ ^ (l + 1) *
                (‖expSeq c b 0‖ * ((k : ℝ) + 1) ^ M) := by
              apply Finset.sum_le_sum
              intro l hl
              have hl' : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
              have hμ : 0 ≤ ‖c‖ * ((l : ℝ) + 1) * ‖b (l + 1)‖ * ρ ^ (l + 1) := by positivity
              refine mul_le_mul_of_nonneg_left ?_ hμ
              refine (hIH (k - l) (by omega)).trans ?_
              apply mul_le_mul_of_nonneg_left _ he0
              apply pow_le_pow_left₀ (by positivity)
              have : ((k - l : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k l)
              linarith
      have hsum_eq : ∑ l ∈ Finset.range (k + 1),
          ‖c‖ * ((l : ℝ) + 1) * ‖b (l + 1)‖ * ρ ^ (l + 1) * (‖expSeq c b 0‖ * ((k : ℝ) + 1) ^ M) =
          (∑ l ∈ Finset.range (k + 1), ‖c‖ * ((l : ℝ) + 1) * ‖b (l + 1)‖ * ρ ^ (l + 1)) *
            (‖expSeq c b 0‖ * ((k : ℝ) + 1) ^ M) := (Finset.sum_mul _ _ _).symm
      have hX : 0 ≤ ‖expSeq c b 0‖ * ((k : ℝ) + 1) ^ M := by positivity
      have hbig : (∑ l ∈ Finset.range (k + 1), ‖c‖ * ((l : ℝ) + 1) * ‖b (l + 1)‖ * ρ ^ (l + 1)) *
          (‖expSeq c b 0‖ * ((k : ℝ) + 1) ^ M) ≤ (M : ℝ) * (‖expSeq c b 0‖ * ((k : ℝ) + 1) ^ M) :=
        mul_le_mul_of_nonneg_right (hsumm.trans hmM) hX
      have e2 : ((k : ℝ) + 2) = (k : ℝ) + 1 + 1 := by ring
      have hkey := nat_pow_key_aux k M
      rw [e2] at hkey
      have h3 : (M : ℝ) * (‖expSeq c b 0‖ * ((k : ℝ) + 1) ^ M) ≤
          ((k : ℝ) + 1) * (‖expSeq c b 0‖ * ((k : ℝ) + 1 + 1) ^ M) := by
        have := mul_le_mul_of_nonneg_left hkey he0
        nlinarith
      have hfin : ‖∑ l ∈ Finset.range (k + 1),
          c * ((l : ℂ) + 1) * b (l + 1) * expSeq c b (k - l)‖ * ρ ^ (k + 1) ≤
          ((k : ℝ) + 1) * (‖expSeq c b 0‖ * ((k : ℝ) + 1 + 1) ^ M) := by
        linarith [hS, hsum_eq, hbig, h3]
      rw [hnorm_div, div_mul_eq_mul_div, div_le_iff₀ hkpos]
      push_cast
      linarith [hfin, mul_comm ((k : ℝ) + 1) (‖expSeq c b 0‖ * ((k : ℝ) + 1 + 1) ^ M)]

/-- `l! ≤ (k+1)^l` for `l ≤ k`. -/
private theorem factorial_le_succ_pow {k l : ℕ} (hl : l ≤ k) :
    (l.factorial : ℝ) ≤ ((k : ℝ) + 1) ^ l := by
  have h1 : l.factorial ≤ (k + 1) ^ l :=
    (Nat.factorial_le_pow l).trans (Nat.pow_le_pow_left (by omega) l)
  have h2 : ((l.factorial : ℕ) : ℝ) ≤ (((k + 1) ^ l : ℕ) : ℝ) := Nat.cast_le.mpr h1
  push_cast at h2
  exact h2

/-- `(k+1)^k ≤ e^(k+1) k!`. -/
private theorem succ_pow_le_exp_mul_factorial (k : ℕ) :
    ((k : ℝ) + 1) ^ k ≤ Real.exp 1 ^ (k + 1) * (k.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using Real.one_le_exp (zero_le_one : (0 : ℝ) ≤ 1)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have A : (k : ℝ) ^ k ≤ Real.exp k * (k.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    rwa [div_le_iff₀ (by positivity)] at h
  have hfac : ((k : ℝ) + 1) ^ k = (k : ℝ) ^ k * (1 + 1 / (k : ℝ)) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  have hle : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (k : ℝ))]
  have hpow : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) hle k
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hk1 : Real.exp 1 ^ k = Real.exp k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc ((k : ℝ) + 1) ^ k = (k : ℝ) ^ k * (1 + 1 / (k : ℝ)) ^ k := hfac
    _ ≤ (k : ℝ) ^ k * Real.exp 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (Real.exp k * (k.factorial : ℝ)) * Real.exp 1 := by
          exact mul_le_mul_of_nonneg_right A (Real.exp_pos _).le
    _ = Real.exp 1 ^ (k + 1) * (k.factorial : ℝ) := by
          rw [pow_succ, hk1]; ring

/-- The sum `∑_{l ≤ n} l / 2^l` is at most `2`. -/
private theorem sum_range_div_two_pow_le (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), (l : ℝ) / 2 ^ l ≤ 2 := by
  have key : ∀ n : ℕ, ∑ l ∈ Finset.range (n + 1), (l : ℝ) / 2 ^ l = 2 - ((n : ℝ) + 2) / 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [key n]
  have : (0 : ℝ) ≤ ((n : ℝ) + 2) / 2 ^ n := by positivity
  linarith

/-- The factorial weight against the reciprocal of the scale `2 (k+1)`. -/
private theorem factorial_mul_inv_pow_le {k l : ℕ} (hl : l ≤ k) :
    (l.factorial : ℝ) * (1 / (2 * ((k : ℝ) + 1))) ^ l ≤ (1 / 2) ^ l := by
  have hpos : (0 : ℝ) ≤ (1 / (2 * ((k : ℝ) + 1))) ^ l := by positivity
  calc (l.factorial : ℝ) * (1 / (2 * ((k : ℝ) + 1))) ^ l
      ≤ ((k : ℝ) + 1) ^ l * (1 / (2 * ((k : ℝ) + 1))) ^ l :=
        mul_le_mul_of_nonneg_right (factorial_le_succ_pow hl) hpos
    _ = (1 / 2) ^ l := by
        rw [← mul_pow]; congr 1; field_simp

/-- Regrouping of a product of powers. -/
private theorem mul_pow_four (E P e G K : ℝ) (n : ℕ) :
    E ^ n * P ^ n * (G ^ n * (e ^ n * K)) = (E * P * e * G) ^ n * K := by
  rw [mul_pow, mul_pow, mul_pow]
  ring

/-- `expSeq` only depends on the coefficients up to the index. -/
private theorem expSeq_congr_upto (c : ℂ) (b b' : ℕ → ℂ) (k : ℕ) (h : ∀ l ≤ k, b l = b' l) :
    expSeq c b k = expSeq c b' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [expSeq_zero, expSeq_zero, h 0 le_rfl]
    · rw [expSeq_succ, expSeq_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro l hl
      have hl' : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [h (l + 1) (by omega), ih (k - l) (by omega) (fun j hj => h j (by omega))]

/-- A factorial bound by a power. -/
private theorem factorial_le_pow_of_le {J l : ℕ} (hl : l ≤ J) :
    (l.factorial : ℝ) ≤ (J : ℝ) ^ l := by
  have h1 : l.factorial ≤ J ^ l := (Nat.factorial_le_pow l).trans (Nat.pow_le_pow_left hl l)
  exact_mod_cast h1

/-- The partial sum of a polynomial with Gevrey coefficients at a point of size `≤ p / (M+1)`. -/
private theorem poly_partial_norm_le (b : ℕ → ℂ) (g p : ℝ) (hg : 1 ≤ g) (M : ℕ) (x : ℂ)
    (hb : ∀ l, ‖b l‖ ≤ g ^ (l + 1) * (l.factorial : ℝ)) (hp : ((M : ℝ) + 1) * ‖x‖ ≤ p)
    (hgp : g * p ≤ 1 / 2) :
    ‖∑ l ∈ Finset.range (M + 1), b l * x ^ l‖ ≤ 2 * g := by
  have hg0 : (0 : ℝ) < g := by linarith
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hp0 : 0 ≤ p := le_trans (mul_nonneg (by positivity) hx0) hp
  calc ‖∑ l ∈ Finset.range (M + 1), b l * x ^ l‖
      ≤ ∑ l ∈ Finset.range (M + 1), ‖b l * x ^ l‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ Finset.range (M + 1), g * (1 / 2) ^ l := by
        apply Finset.sum_le_sum
        intro l hl
        have hlM : l ≤ M + 1 := by have := Finset.mem_range.mp hl; omega
        rw [norm_mul, norm_pow]
        have hfac : (l.factorial : ℝ) * ‖x‖ ^ l ≤ p ^ l := by
          calc (l.factorial : ℝ) * ‖x‖ ^ l ≤ ((M : ℝ) + 1) ^ l * ‖x‖ ^ l := by
                apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx0 l)
                have := factorial_le_pow_of_le hlM
                push_cast at this
                exact this
            _ = (((M : ℝ) + 1) * ‖x‖) ^ l := by rw [mul_pow]
            _ ≤ p ^ l := pow_le_pow_left₀ (mul_nonneg (by positivity) hx0) hp l
        calc ‖b l‖ * ‖x‖ ^ l ≤ g ^ (l + 1) * (l.factorial : ℝ) * ‖x‖ ^ l :=
              mul_le_mul_of_nonneg_right (hb l) (pow_nonneg hx0 l)
          _ = g * g ^ l * ((l.factorial : ℝ) * ‖x‖ ^ l) := by rw [pow_succ]; ring
          _ ≤ g * g ^ l * p ^ l := mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = g * (g * p) ^ l := by rw [mul_pow]; ring
          _ ≤ g * (1 / 2) ^ l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgp l) hg0.le
    _ = g * ∑ l ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ l := by rw [Finset.mul_sum]
    _ ≤ g * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hg0.le
    _ = 2 * g := by ring

/-- Truncation estimate: the exponential of a polynomial with Gevrey coefficients, and its
Taylor partial sum of degree `M + 1`, differ by a term of size `2^(-(M+1))` at a point `x`
with `2^⌈2|c|g⌉₊ · 2g(M+1)|x| ≤ 1/2`. -/
private theorem expSeq_tail_bound (c : ℂ) (b : ℕ → ℂ) (g : ℝ) (hg : 1 ≤ g) (M : ℕ)
    (hb : ∀ l, ‖b l‖ ≤ g ^ (l + 1) * (l.factorial : ℝ)) (hbM : ∀ l, M + 1 ≤ l → b l = 0)
    (x : ℂ) (hθ : (2 : ℝ) ^ ⌈2 * ‖c‖ * g⌉₊ * (2 * g * ((M : ℝ) + 1) * ‖x‖) ≤ 1 / 2) :
    ‖Complex.exp (c * ∑ l ∈ Finset.range (M + 1), b l * x ^ l) -
        ∑ k ∈ Finset.range (M + 1), expSeq c b k * x ^ k‖ ≤
      Real.exp (‖c‖ * g) * 2 ^ (⌈2 * ‖c‖ * g⌉₊ + 1) * (1 / 2) ^ (M + 1) := by
  have hg0 : (0 : ℝ) < g := by linarith
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  set ρ : ℝ := 1 / (2 * g * ((M : ℝ) + 1)) with hρ_def
  have hρpos : 0 < ρ := by rw [hρ_def]; positivity
  have hρinv : 1 / ρ = 2 * g * ((M : ℝ) + 1) := by rw [hρ_def]; field_simp
  -- termwise bound on the weights
  have hterm : ∀ l : ℕ, ‖c‖ * (l : ℝ) * ‖b l‖ * ρ ^ l ≤ ‖c‖ * g * ((l : ℝ) / 2 ^ l) := by
    intro l
    by_cases hl : M + 1 ≤ l
    · rw [hbM l hl]
      simp only [norm_zero, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) hg0.le) (by positivity)
    · have hlM : l ≤ M := by omega
      have hkey : ‖b l‖ * ρ ^ l ≤ g * (1 / 2) ^ l := by
        calc ‖b l‖ * ρ ^ l ≤ g ^ (l + 1) * (l.factorial : ℝ) * ρ ^ l :=
              mul_le_mul_of_nonneg_right (hb l) (pow_nonneg hρpos.le l)
          _ = g * ((l.factorial : ℝ) * (1 / (2 * ((M : ℝ) + 1))) ^ l) := by
              have hgne : g ≠ 0 := ne_of_gt hg0
              have e1 : (1 / (2 * g * ((M : ℝ) + 1))) = (1 / g) * (1 / (2 * ((M : ℝ) + 1))) := by
                field_simp
              have h1 : g ^ l * (1 / g) ^ l = 1 := by
                rw [← mul_pow, mul_one_div_cancel hgne, one_pow]
              rw [hρ_def, e1, mul_pow, pow_succ]
              linear_combination (g * (l.factorial : ℝ) * (1 / (2 * ((M : ℝ) + 1))) ^ l) * h1
          _ ≤ g * (1 / 2) ^ l := mul_le_mul_of_nonneg_left (factorial_mul_inv_pow_le hlM) hg0.le
      have hc : 0 ≤ ‖c‖ * (l : ℝ) := mul_nonneg (norm_nonneg _) (Nat.cast_nonneg l)
      calc ‖c‖ * (l : ℝ) * ‖b l‖ * ρ ^ l = (‖c‖ * (l : ℝ)) * (‖b l‖ * ρ ^ l) := by ring
        _ ≤ (‖c‖ * (l : ℝ)) * (g * (1 / 2) ^ l) := mul_le_mul_of_nonneg_left hkey hc
        _ = ‖c‖ * g * ((l : ℝ) / 2 ^ l) := by rw [one_div_pow]; ring
  have hm : ∀ k : ℕ, ∑ l ∈ Finset.range (k + 1), ‖c‖ * (l : ℝ) * ‖b l‖ * ρ ^ l ≤ 2 * ‖c‖ * g := by
    intro k
    calc ∑ l ∈ Finset.range (k + 1), ‖c‖ * (l : ℝ) * ‖b l‖ * ρ ^ l
        ≤ ∑ l ∈ Finset.range (k + 1), ‖c‖ * g * ((l : ℝ) / 2 ^ l) :=
          Finset.sum_le_sum (fun l _ => hterm l)
      _ = ‖c‖ * g * ∑ l ∈ Finset.range (k + 1), (l : ℝ) / 2 ^ l := by rw [Finset.mul_sum]
      _ ≤ ‖c‖ * g * 2 :=
          mul_le_mul_of_nonneg_left (sum_range_div_two_pow_le k) (mul_nonneg (norm_nonneg _) hg0.le)
      _ = 2 * ‖c‖ * g := by ring
  have hMc : 2 * ‖c‖ * g ≤ ((⌈2 * ‖c‖ * g⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hmaj : ∀ k : ℕ, ‖expSeq c b k‖ * ρ ^ k ≤ ‖expSeq c b 0‖ * ((k : ℝ) + 1) ^ ⌈2 * ‖c‖ * g⌉₊ :=
    fun k => expSeq_majorant c b hρpos.le ⌈2 * ‖c‖ * g⌉₊ k (fun j _ => hm j) hMc k le_rfl
  have hE0 : ‖expSeq c b 0‖ ≤ Real.exp (‖c‖ * g) := by
    rw [expSeq_zero, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hb0 : ‖b 0‖ ≤ g := by simpa using hb 0
    calc (c * b 0).re ≤ ‖c * b 0‖ := Complex.re_le_norm _
      _ = ‖c‖ * ‖b 0‖ := norm_mul _ _
      _ ≤ ‖c‖ * g := mul_le_mul_of_nonneg_left hb0 (norm_nonneg _)
  -- the pointwise bound on the series terms
  have hterm_bound : ∀ k : ℕ, ‖expSeq c b k * x ^ k‖ ≤
      Real.exp (‖c‖ * g) * 2 ^ ⌈2 * ‖c‖ * g⌉₊ * (1 / 2) ^ k := by
    intro k
    set Mx := ⌈2 * ‖c‖ * g⌉₊ with hMx
    have hθx : (2 : ℝ) ^ Mx * (‖x‖ / ρ) ≤ 1 / 2 := by
      have : ‖x‖ / ρ = 2 * g * ((M : ℝ) + 1) * ‖x‖ := by rw [← hρinv]; field_simp
      rw [this]; exact hθ
    have hxk : ‖x ^ k‖ = ρ ^ k * (‖x‖ / ρ) ^ k := by
      rw [norm_pow, ← mul_pow]; congr 1; field_simp
    have hpow : ((k : ℝ) + 1) ^ Mx ≤ (2 : ℝ) ^ Mx * ((2 : ℝ) ^ Mx) ^ k := by
      have h1 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 1) := by
        have : k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_two_pow_self).le
        exact_mod_cast this
      calc ((k : ℝ) + 1) ^ Mx ≤ ((2 : ℝ) ^ (k + 1)) ^ Mx := pow_le_pow_left₀ (by positivity) h1 _
        _ = (2 : ℝ) ^ Mx * ((2 : ℝ) ^ Mx) ^ k := by
            rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    have hE0k : ‖expSeq c b 0‖ * ((k : ℝ) + 1) ^ Mx ≤ Real.exp (‖c‖ * g) * ((2 : ℝ) ^ Mx * ((2 : ℝ) ^ Mx) ^ k) := by
      apply mul_le_mul hE0 hpow (by positivity) (Real.exp_pos _).le
    calc ‖expSeq c b k * x ^ k‖ = ‖expSeq c b k‖ * ρ ^ k * (‖x‖ / ρ) ^ k := by
          rw [norm_mul, hxk]; ring
      _ ≤ (‖expSeq c b 0‖ * ((k : ℝ) + 1) ^ Mx) * (‖x‖ / ρ) ^ k :=
          mul_le_mul_of_nonneg_right (hmaj k) (pow_nonneg (div_nonneg (norm_nonneg _) hρpos.le) k)
      _ ≤ (Real.exp (‖c‖ * g) * ((2 : ℝ) ^ Mx * ((2 : ℝ) ^ Mx) ^ k)) * (‖x‖ / ρ) ^ k :=
          mul_le_mul_of_nonneg_right hE0k (pow_nonneg (div_nonneg (norm_nonneg _) hρpos.le) k)
      _ = Real.exp (‖c‖ * g) * (2 : ℝ) ^ Mx * (((2 : ℝ) ^ Mx) * (‖x‖ / ρ)) ^ k := by
          rw [mul_pow]; ring
      _ ≤ Real.exp (‖c‖ * g) * (2 : ℝ) ^ Mx * (1 / 2) ^ k := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by linarith [hθx]) k
  -- the tail of the Taylor series
  have hS := expPoly_hasSum c b M hbM x
  have hT := (hasSum_nat_add_iff' (M + 1)).mpr hS
  have hgeom : HasSum (fun n : ℕ => Real.exp (‖c‖ * g) * (2 : ℝ) ^ ⌈2 * ‖c‖ * g⌉₊ *
      ((1 / 2) ^ (M + 1) * (1 / 2) ^ n)) (Real.exp (‖c‖ * g) * (2 : ℝ) ^ ⌈2 * ‖c‖ * g⌉₊ *
      ((1 / 2) ^ (M + 1) * 2)) :=
    (hasSum_geometric_two.mul_left _).mul_left _
  have hbd : ∀ n : ℕ, ‖expSeq c b (n + (M + 1)) * x ^ (n + (M + 1))‖ ≤
      Real.exp (‖c‖ * g) * (2 : ℝ) ^ ⌈2 * ‖c‖ * g⌉₊ * ((1 / 2) ^ (M + 1) * (1 / 2) ^ n) := by
    intro n
    refine (hterm_bound (n + (M + 1))).trans (le_of_eq ?_)
    rw [pow_add]; ring
  have hfin := hT.norm_le_of_bounded hgeom hbd
  have hsum_eq : ∑ k ∈ Finset.range (M + 1), expSeq c b k * x ^ k =
      ∑ k ∈ Finset.range (M + 1), expSeq c b k * x ^ k := rfl
  calc ‖Complex.exp (c * ∑ l ∈ Finset.range (M + 1), b l * x ^ l) -
        ∑ k ∈ Finset.range (M + 1), expSeq c b k * x ^ k‖
      ≤ Real.exp (‖c‖ * g) * (2 : ℝ) ^ ⌈2 * ‖c‖ * g⌉₊ * ((1 / 2) ^ (M + 1) * 2) := hfin
    _ = Real.exp (‖c‖ * g) * 2 ^ (⌈2 * ‖c‖ * g⌉₊ + 1) * (1 / 2) ^ (M + 1) := by
        rw [pow_succ]; ring

/-- A sum of a truncated nonnegative family is bounded by the sum over the cut. -/
private theorem sum_ite_lt_le (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l) (N k : ℕ) :
    ∑ l ∈ Finset.range (k + 1), (if l < N then f l else 0) ≤ ∑ l ∈ Finset.range N, f l := by
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro l hl
    rw [Finset.mem_filter] at hl
    exact Finset.mem_range.mpr hl.2
  · intro l _ _
    exact hf l

/-- Polynomial times geometric decay, shifted by a fixed index `K`, is summable. -/
private theorem summable_poly_geom (K M : ℕ) :
    Summable (fun n : ℕ => ((K + n + 1 : ℕ) : ℝ) ^ M * (1 / 2 : ℝ) ^ n) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ M * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one M (by norm_num)
  have h2 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := summable_geometric_two
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((h1.add h2).mul_left (2 ^ M * ((K : ℝ) + 1) ^ M))
  have hn : ((K + n + 1 : ℕ) : ℝ) ^ M ≤ ((K : ℝ) + 1) ^ M * (2 ^ M * ((n : ℝ) ^ M + 1)) := by
    have hA : ((K + n + 1 : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * ((n : ℝ) + 1) := by
      push_cast
      nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hB : ((n : ℝ) + 1) ^ M ≤ 2 ^ M * ((n : ℝ) ^ M + 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · rw [Nat.cast_zero, zero_add, one_pow]
        have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ M := pow_nonneg le_rfl M
        calc (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
          _ ≤ 2 ^ M * ((0 : ℝ) ^ M + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
        have h2n : (n : ℝ) + 1 ≤ 2 * n := by linarith
        calc ((n : ℝ) + 1) ^ M ≤ (2 * n) ^ M := pow_le_pow_left₀ (by positivity) h2n M
          _ = 2 ^ M * (n : ℝ) ^ M := by rw [mul_pow]
          _ ≤ 2 ^ M * ((n : ℝ) ^ M + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ((K + n + 1 : ℕ) : ℝ) ^ M ≤ (((K : ℝ) + 1) * ((n : ℝ) + 1)) ^ M :=
          pow_le_pow_left₀ (by positivity) hA M
      _ = ((K : ℝ) + 1) ^ M * ((n : ℝ) + 1) ^ M := mul_pow _ _ _
      _ ≤ ((K : ℝ) + 1) ^ M * (2 ^ M * ((n : ℝ) ^ M + 1)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
  have hgeo : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  calc ((K + n + 1 : ℕ) : ℝ) ^ M * (1 / 2 : ℝ) ^ n
      ≤ ((K : ℝ) + 1) ^ M * (2 ^ M * ((n : ℝ) ^ M + 1)) * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hn hgeo
    _ = 2 ^ M * ((K : ℝ) + 1) ^ M * ((n : ℝ) ^ M * (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n) := by ring

/-- The Gevrey constant of the exponentiated inner factor. -/
private def expGevrey (c : ℂ) (g : ℝ) : ℝ :=
  Real.exp (‖c‖ * g) * 2 ^ (⌈2 * ‖c‖ * g⌉₊ + 1) * Real.exp 1 * (2 * g)

private theorem expGevrey_ge (c : ℂ) {g : ℝ} (hg : 1 ≤ g) :
    Real.exp (‖c‖ * g) ≤ expGevrey c g ∧ 1 ≤ expGevrey c g := by
  have h1 : 1 ≤ Real.exp (‖c‖ * g) := Real.one_le_exp (by have := norm_nonneg c; nlinarith)
  have h2 : (1 : ℝ) ≤ 2 ^ (⌈2 * ‖c‖ * g⌉₊ + 1) := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h4 : (1 : ℝ) ≤ 2 * g := by linarith
  have hE : Real.exp (‖c‖ * g) ≤ expGevrey c g := by
    unfold expGevrey
    have e1 : (1 : ℝ) ≤ 2 ^ (⌈2 * ‖c‖ * g⌉₊ + 1) * Real.exp 1 * (2 * g) := by
      have : (1 : ℝ) ≤ 2 ^ (⌈2 * ‖c‖ * g⌉₊ + 1) * Real.exp 1 := one_le_mul_of_one_le_of_one_le h2 h3
      exact one_le_mul_of_one_le_of_one_le this h4
    have hpos := Real.exp_pos (‖c‖ * g)
    calc Real.exp (‖c‖ * g) = Real.exp (‖c‖ * g) * 1 := (mul_one _).symm
      _ ≤ Real.exp (‖c‖ * g) * (2 ^ (⌈2 * ‖c‖ * g⌉₊ + 1) * Real.exp 1 * (2 * g)) :=
          mul_le_mul_of_nonneg_left e1 hpos.le
      _ = Real.exp (‖c‖ * g) * 2 ^ (⌈2 * ‖c‖ * g⌉₊ + 1) * Real.exp 1 * (2 * g) := by ring
  exact ⟨hE, h1.trans hE⟩

/-- The exponential of an inner quantity is bounded by the exponential of the inner bound. -/
private theorem expInner_inner_bound {a d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (I : SlowChargeInner d r θ₀ α₀ room upper) (c : ℂ) (R : ℝ) (q z : ℂ)
    (w : ComplexSpace a) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hR : ‖q‖ < 2 * R)
    (hz : ‖z‖ < 2 * r) (hw : w ∈ room) (hzR : ‖z‖ ^ d * R < 128 * ‖q‖) :
    ‖Complex.exp (c * I.inner R q z w)‖ ≤ Real.exp (‖c‖ * I.gevrey) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have h1 := I.inner_bound R q z w hq hR hz hw hzR
  calc (c * I.inner R q z w).re ≤ ‖c * I.inner R q z w‖ := Complex.re_le_norm _
    _ = ‖c‖ * ‖I.inner R q z w‖ := norm_mul _ _
    _ ≤ ‖c‖ * I.gevrey := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

/-- The exponential of an inner quantity is analytic on the inner domain. -/
private theorem expInner_inner_analytic {a d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (I : SlowChargeInner d r θ₀ α₀ room upper) (c : ℂ) (R : ℝ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => Complex.exp (c * I.inner R p.1 p.2.1 p.2.2))
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
        p.2.2 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖} :=
  ((analyticOnNhd_const (v := c)).mul (I.inner_analytic R)).cexp

/-- Coefficient-wise anchor estimate for the exponentiated inner quantity. -/
private theorem expInner_inner_anchor {a d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (I : SlowChargeInner d r θ₀ α₀ room upper) (c : ℂ) :
    ∃ c' A P : ℝ, 0 < c' ∧ 0 < A ∧ 0 < P ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖Complex.exp (c * I.inner R q z w) - Complex.exp (c * I.inner R' q z w)‖ ≤
            A * (1 + R) ^ P * Real.exp (-c' * R) := by
  obtain ⟨c₀, A₀, P₀, hc₀, hA₀, hP₀, hI⟩ := I.inner_anchor
  have hgpos : 0 < Real.exp (‖c‖ * I.gevrey) := Real.exp_pos _
  refine ⟨c₀, 2 * Real.exp (‖c‖ * I.gevrey) * (‖c‖ + 1) * A₀, P₀, hc₀, ?_, hP₀, ?_⟩
  · exact mul_pos (mul_pos (mul_pos two_pos hgpos) (by positivity)) hA₀
  intro R R' q z w hR1 hRR' hR'R hq hqR hz hw hzR'
  have hzR : ‖z‖ ^ d * R < 128 * ‖q‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRR' (by positivity)) hzR'
  have hqR' : ‖q‖ < 2 * R' := by linarith
  have hb1 := I.inner_bound R q z w hq hqR hz hw hzR
  have hb2 := I.inner_bound R' q z w hq hqR' hz hw hzR'
  have hMa : ‖c * I.inner R q z w‖ ≤ ‖c‖ * I.gevrey := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hb1 (norm_nonneg _)
  have hMb : ‖c * I.inner R' q z w‖ ≤ ‖c‖ * I.gevrey := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hb2 (norm_nonneg _)
  have hL := norm_exp_sub_exp_le' hMa hMb
  have hdiff : ‖c * I.inner R q z w - c * I.inner R' q z w‖ ≤
      ‖c‖ * (A₀ * (1 + R) ^ P₀ * Real.exp (-c₀ * R)) := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hI R R' q z w hR1 hRR' hR'R hq hqR hz hw hzR') (norm_nonneg _)
  have hY : 0 ≤ A₀ * (1 + R) ^ P₀ * Real.exp (-c₀ * R) :=
    mul_nonneg (mul_nonneg hA₀.le (by positivity)) (Real.exp_pos _).le
  calc ‖Complex.exp (c * I.inner R q z w) - Complex.exp (c * I.inner R' q z w)‖
      ≤ 2 * Real.exp (‖c‖ * I.gevrey) * ‖c * I.inner R q z w - c * I.inner R' q z w‖ := hL
    _ ≤ 2 * Real.exp (‖c‖ * I.gevrey) * (‖c‖ * (A₀ * (1 + R) ^ P₀ * Real.exp (-c₀ * R))) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ ≤ 2 * Real.exp (‖c‖ * I.gevrey) * ((‖c‖ + 1) * (A₀ * (1 + R) ^ P₀ * Real.exp (-c₀ * R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hY) (by positivity)
    _ = 2 * Real.exp (‖c‖ * I.gevrey) * (‖c‖ + 1) * A₀ * (1 + R) ^ P₀ * Real.exp (-c₀ * R) := by
        ring

/-- The formal coefficients of the exponentiated inner factor are bounded by a Gevrey bound. -/
private theorem expInner_innerFormal_bound {a d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (I : SlowChargeInner d r θ₀ α₀ room upper) (c : ℂ) :
    ∀ (k : ℕ) (z : ℂ) (w : ComplexSpace a), ‖z‖ < I.formalRadius → w ∈ room →
      ‖expSeq c (fun l => I.innerFormal l z w) k‖ ≤ expGevrey c I.gevrey ^ (k + 1) * (k.factorial : ℝ) := by
  intro k z w hz hw
  unfold expGevrey
  have hg0 : (0 : ℝ) < I.gevrey := by linarith [I.one_le_gevrey]
  have hg2 : (1 : ℝ) ≤ 2 * I.gevrey := by linarith [I.one_le_gevrey]
  set g : ℝ := I.gevrey with hg_def
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hB : (0 : ℝ) < 2 * g * ((k : ℝ) + 1) := mul_pos (mul_pos two_pos hg0) hk1
  set ρ : ℝ := 1 / (2 * g * ((k : ℝ) + 1)) with hρ_def
  have hρ0 : 0 ≤ ρ := by rw [hρ_def]; exact (one_div_pos.mpr hB).le
  have hρX : ρ * (2 * g * ((k : ℝ) + 1)) = 1 := by
    rw [hρ_def]; exact one_div_mul_cancel (ne_of_gt hB)
  have hterm : ∀ l ≤ k, ‖c‖ * (l : ℝ) * ‖I.innerFormal l z w‖ * ρ ^ l ≤
      ‖c‖ * g * ((l : ℝ) / 2 ^ l) := by
    intro l hl
    have hb : ‖I.innerFormal l z w‖ ≤ g ^ (l + 1) * (l.factorial : ℝ) :=
      I.innerFormal_bound l z w hz hw
    have hkey : ‖I.innerFormal l z w‖ * ρ ^ l ≤ g * (1 / 2) ^ l := by
      calc ‖I.innerFormal l z w‖ * ρ ^ l ≤ g ^ (l + 1) * (l.factorial : ℝ) * ρ ^ l :=
            mul_le_mul_of_nonneg_right hb (pow_nonneg hρ0 l)
        _ = g * ((l.factorial : ℝ) * (1 / (2 * ((k : ℝ) + 1))) ^ l) := by
            have hgne : g ≠ 0 := ne_of_gt hg0
            have e1 : (1 / (2 * g * ((k : ℝ) + 1))) = (1 / g) * (1 / (2 * ((k : ℝ) + 1))) := by
              field_simp
            have h1 : g ^ l * (1 / g) ^ l = 1 := by
              rw [← mul_pow, mul_one_div_cancel hgne, one_pow]
            rw [hρ_def, e1, mul_pow, pow_succ]
            linear_combination (g * (l.factorial : ℝ) * (1 / (2 * ((k : ℝ) + 1))) ^ l) * h1
        _ ≤ g * (1 / 2) ^ l :=
            mul_le_mul_of_nonneg_left (factorial_mul_inv_pow_le hl) hg0.le
    have hc : 0 ≤ ‖c‖ * (l : ℝ) := mul_nonneg (norm_nonneg _) (Nat.cast_nonneg l)
    calc ‖c‖ * (l : ℝ) * ‖I.innerFormal l z w‖ * ρ ^ l
        = (‖c‖ * (l : ℝ)) * (‖I.innerFormal l z w‖ * ρ ^ l) := by ring
      _ ≤ (‖c‖ * (l : ℝ)) * (g * (1 / 2) ^ l) := mul_le_mul_of_nonneg_left hkey hc
      _ = ‖c‖ * g * ((l : ℝ) / 2 ^ l) := by rw [one_div_pow]; ring
  have hm : ∀ k' ≤ k, ∑ l ∈ Finset.range (k' + 1), ‖c‖ * (l : ℝ) * ‖I.innerFormal l z w‖ * ρ ^ l
      ≤ 2 * ‖c‖ * g := by
    intro k' hk'
    calc ∑ l ∈ Finset.range (k' + 1), ‖c‖ * (l : ℝ) * ‖I.innerFormal l z w‖ * ρ ^ l
        ≤ ∑ l ∈ Finset.range (k' + 1), ‖c‖ * g * ((l : ℝ) / 2 ^ l) :=
          Finset.sum_le_sum (fun l hl => hterm l (by have := Finset.mem_range.mp hl; omega))
      _ = ‖c‖ * g * ∑ l ∈ Finset.range (k' + 1), (l : ℝ) / 2 ^ l := by rw [Finset.mul_sum]
      _ ≤ ‖c‖ * g * 2 :=
          mul_le_mul_of_nonneg_left (sum_range_div_two_pow_le k') (mul_nonneg (norm_nonneg _) hg0.le)
      _ = 2 * ‖c‖ * g := by ring
  have hMc : 2 * ‖c‖ * g ≤ ((⌈2 * ‖c‖ * g⌉₊ + 1 : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil (2 * ‖c‖ * g)
    push_cast
    linarith
  have hmaj := expSeq_majorant c (fun l => I.innerFormal l z w) hρ0
    (⌈2 * ‖c‖ * g⌉₊ + 1) k hm hMc k le_rfl
  have hE0 : ‖expSeq c (fun l => I.innerFormal l z w) 0‖ ≤ Real.exp (‖c‖ * g) := by
    rw [expSeq_zero, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hb0 : ‖I.innerFormal 0 z w‖ ≤ g := by
      have := I.innerFormal_bound 0 z w hz hw
      simpa using this
    calc (c * I.innerFormal 0 z w).re ≤ ‖c * I.innerFormal 0 z w‖ := Complex.re_le_norm _
      _ = ‖c‖ * ‖I.innerFormal 0 z w‖ := norm_mul _ _
      _ ≤ ‖c‖ * g := mul_le_mul_of_nonneg_left hb0 (norm_nonneg _)
  have hX : ρ ^ k * (2 * g * ((k : ℝ) + 1)) ^ k = 1 := by
    rw [← mul_pow, hρX, one_pow]
  have hXnn : 0 ≤ (2 * g * ((k : ℝ) + 1)) ^ k := pow_nonneg hB.le k
  have hbound1 : ‖expSeq c (fun l => I.innerFormal l z w) k‖ ≤
      ‖expSeq c (fun l => I.innerFormal l z w) 0‖ * ((k : ℝ) + 1) ^ (⌈2 * ‖c‖ * g⌉₊ + 1) *
        (2 * g * ((k : ℝ) + 1)) ^ k := by
    calc ‖expSeq c (fun l => I.innerFormal l z w) k‖
        = (‖expSeq c (fun l => I.innerFormal l z w) k‖ * ρ ^ k) * (2 * g * ((k : ℝ) + 1)) ^ k := by
          rw [mul_assoc, hX, mul_one]
      _ ≤ (‖expSeq c (fun l => I.innerFormal l z w) 0‖ * ((k : ℝ) + 1) ^ (⌈2 * ‖c‖ * g⌉₊ + 1)) *
          (2 * g * ((k : ℝ) + 1)) ^ k := mul_le_mul_of_nonneg_right hmaj hXnn
      _ = _ := rfl
  have hA_le : ((k : ℝ) + 1) ^ (⌈2 * ‖c‖ * g⌉₊ + 1) ≤
      ((2 : ℝ) ^ (⌈2 * ‖c‖ * g⌉₊ + 1)) ^ (k + 1) := by
    have h1 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 1) := by
      have : k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_two_pow_self).le
      exact_mod_cast this
    calc ((k : ℝ) + 1) ^ (⌈2 * ‖c‖ * g⌉₊ + 1) ≤ ((2 : ℝ) ^ (k + 1)) ^ (⌈2 * ‖c‖ * g⌉₊ + 1) :=
          pow_le_pow_left₀ hk1.le h1 _
      _ = ((2 : ℝ) ^ (⌈2 * ‖c‖ * g⌉₊ + 1)) ^ (k + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hX_le : (2 * g * ((k : ℝ) + 1)) ^ k ≤
      (2 * g) ^ (k + 1) * (Real.exp 1 ^ (k + 1) * (k.factorial : ℝ)) := by
    rw [mul_pow]
    have h1 : (2 * g) ^ k * ((k : ℝ) + 1) ^ k ≤
        (2 * g) ^ k * (Real.exp 1 ^ (k + 1) * (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (succ_pow_le_exp_mul_factorial k) (pow_nonneg (by linarith) k)
    have h2 : (2 * g) ^ k ≤ (2 * g) ^ (k + 1) := pow_le_pow_right₀ hg2 (Nat.le_succ k)
    have h3 : (2 * g) ^ k * (Real.exp 1 ^ (k + 1) * (k.factorial : ℝ)) ≤
        (2 * g) ^ (k + 1) * (Real.exp 1 ^ (k + 1) * (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    exact h1.trans h3
  have hE1 : 1 ≤ Real.exp (‖c‖ * g) := Real.one_le_exp (mul_nonneg (norm_nonneg _) hg0.le)
  have hEk : Real.exp (‖c‖ * g) ≤ Real.exp (‖c‖ * g) ^ (k + 1) := by
    calc Real.exp (‖c‖ * g) = Real.exp (‖c‖ * g) ^ 1 := (pow_one _).symm
      _ ≤ Real.exp (‖c‖ * g) ^ (k + 1) := pow_le_pow_right₀ hE1 (by omega)
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (⌈2 * ‖c‖ * g⌉₊ + 1) := by positivity
  have hXX : (2 * g * ((k : ℝ) + 1)) ^ k ≤ (2 * g) ^ (k + 1) * (Real.exp 1 ^ (k + 1) * (k.factorial : ℝ)) := hX_le
  calc ‖expSeq c (fun l => I.innerFormal l z w) k‖
      ≤ Real.exp (‖c‖ * g) * ((k : ℝ) + 1) ^ (⌈2 * ‖c‖ * g⌉₊ + 1) *
          (2 * g * ((k : ℝ) + 1)) ^ k := by
        refine hbound1.trans ?_
        apply mul_le_mul_of_nonneg_right _ hXnn
        exact mul_le_mul_of_nonneg_right hE0 (pow_nonneg hk1.le _)
    _ ≤ Real.exp (‖c‖ * g) * ((2 : ℝ) ^ (⌈2 * ‖c‖ * g⌉₊ + 1)) ^ (k + 1) *
          ((2 * g) ^ (k + 1) * (Real.exp 1 ^ (k + 1) * (k.factorial : ℝ))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hA_le (Real.exp_pos _).le) hX_le hXnn
        exact mul_nonneg (Real.exp_pos _).le (pow_nonneg hP _)
    _ ≤ Real.exp (‖c‖ * g) ^ (k + 1) * ((2 : ℝ) ^ (⌈2 * ‖c‖ * g⌉₊ + 1)) ^ (k + 1) *
          ((2 * g) ^ (k + 1) * (Real.exp 1 ^ (k + 1) * (k.factorial : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hEk (pow_nonneg hP _)
    _ = (Real.exp (‖c‖ * g) * 2 ^ (⌈2 * ‖c‖ * g⌉₊ + 1) * Real.exp 1 * (2 * g)) ^ (k + 1) *
          (k.factorial : ℝ) := mul_pow_four _ _ _ _ _ _

/-- The formal approximation of the exponentiated inner factor. -/
private theorem expInner_inner_formal {a d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (I : SlowChargeInner d r θ₀ α₀ room upper) (c : ℂ) :
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R < 128 * ‖q‖ →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖Complex.exp (c * I.inner R q z w) -
              ∑ k ∈ Finset.range J, expSeq c (fun l => I.innerFormal l z w) k * q⁻¹ ^ k‖ ≤
            constant * Real.exp (-(decay * ‖q‖)) := by
  obtain ⟨p₀, hp₀, hI⟩ := I.inner_formal
  have hg1 : (1 : ℝ) ≤ I.gevrey := I.one_le_gevrey
  have hg0 : (0 : ℝ) < I.gevrey := by linarith
  have hMpos : (0 : ℝ) < 2 ^ ⌈2 * ‖c‖ * I.gevrey⌉₊ := by positivity
  have hb1 : (0 : ℝ) < 1 / (2 * I.gevrey) := one_div_pos.mpr (by linarith)
  have hb2 : (0 : ℝ) < 1 / (4 * I.gevrey * 2 ^ ⌈2 * ‖c‖ * I.gevrey⌉₊) :=
    one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hg0) hMpos)
  refine ⟨min p₀ (min (1 / (2 * I.gevrey)) (1 / (4 * I.gevrey * 2 ^ ⌈2 * ‖c‖ * I.gevrey⌉₊))),
    lt_min hp₀ (lt_min hb1 hb2), ?_⟩
  intro p hp hpp
  have hpp1 : p ≤ p₀ := hpp.trans (min_le_left _ _)
  have hpp2 : p ≤ 1 / (2 * I.gevrey) := hpp.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hpp3 : p ≤ 1 / (4 * I.gevrey * 2 ^ ⌈2 * ‖c‖ * I.gevrey⌉₊) :=
    hpp.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨dI, CI, hdI, hCI, hIp⟩ := hI p hp hpp1
  have hgp : I.gevrey * p ≤ 1 / 2 := by
    rw [le_div_iff₀ (by linarith)] at hpp2
    linarith
  have hpM : (2 : ℝ) ^ ⌈2 * ‖c‖ * I.gevrey⌉₊ * (2 * I.gevrey * p) ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hpp3
    nlinarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := 2 * Real.exp (2 * ‖c‖ * I.gevrey) * ‖c‖ * CI +
    Real.exp (‖c‖ * I.gevrey) * 2 ^ (⌈2 * ‖c‖ * I.gevrey⌉₊ + 1) with hK_def
  have hKpos : 0 < K := by
    have h1 : 0 ≤ 2 * Real.exp (2 * ‖c‖ * I.gevrey) * ‖c‖ * CI :=
      mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) hCI.le
    have h2 : 0 < Real.exp (‖c‖ * I.gevrey) * 2 ^ (⌈2 * ‖c‖ * I.gevrey⌉₊ + 1) := by positivity
    rw [hK_def]; linarith
  set δ : ℝ := min dI (p * Real.log 2 / 2) with hδ_def
  have hδpos : 0 < δ := lt_min hdI (div_pos (mul_pos hp hlog2) two_pos)
  refine ⟨δ, K, hδpos, hKpos, ?_⟩
  intro R q z w hq hqR hz hw hzR J hJlo hJhi
  rcases Nat.eq_zero_or_pos J with rfl | hJpos
  · have hq0 : ‖q‖ = 0 := by
      have h0 : p * ‖q‖ ≤ 0 := by simpa using hJlo
      nlinarith [norm_nonneg q]
    have hKge : Real.exp (‖c‖ * I.gevrey) ≤ K := by
      have h1 : Real.exp (‖c‖ * I.gevrey) ≤
          Real.exp (‖c‖ * I.gevrey) * 2 ^ (⌈2 * ‖c‖ * I.gevrey⌉₊ + 1) := by
        apply le_mul_of_one_le_right (Real.exp_pos _).le
        exact one_le_pow₀ (by norm_num)
      have h2 : 0 ≤ 2 * Real.exp (2 * ‖c‖ * I.gevrey) * ‖c‖ * CI :=
        mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) hCI.le
      rw [hK_def]; linarith
    have hbd := expInner_inner_bound I c R q z w hq hqR hz hw hzR
    rw [Finset.range_zero, Finset.sum_empty, sub_zero, hq0, mul_zero, neg_zero, Real.exp_zero,
      mul_one]
    exact hbd.trans hKge
  · obtain ⟨M, rfl⟩ : ∃ M, J = M + 1 := ⟨J - 1, by omega⟩
    have hJhi' : ((M : ℝ) + 1) ≤ p * ‖q‖ := by exact_mod_cast hJhi
    have hJlo' : p * ‖q‖ ≤ 2 * ((M : ℝ) + 1) := by exact_mod_cast hJlo
    have hqpos : 0 < ‖q‖ := by
      by_contra hneg
      push_neg at hneg
      nlinarith [norm_nonneg q]
    set x : ℂ := q⁻¹ with hx_def
    have hxq : ‖x‖ * ‖q‖ = 1 := by
      rw [hx_def, norm_inv, inv_mul_cancel₀ (ne_of_gt hqpos)]
    have hMx : ((M : ℝ) + 1) * ‖x‖ ≤ p := by
      have h1 : ((M : ℝ) + 1) * ‖x‖ ≤ p * ‖q‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_right hJhi' (norm_nonneg _)
      calc ((M : ℝ) + 1) * ‖x‖ ≤ p * ‖q‖ * ‖x‖ := h1
        _ = p := by rw [mul_assoc, mul_comm ‖q‖ ‖x‖, hxq, mul_one]
    have hz' : ‖z‖ < I.formalRadius := by
      have := I.formalRadius_gt
      linarith [norm_nonneg z]
    have hb : ∀ l, ‖I.innerFormal l z w‖ ≤ I.gevrey ^ (l + 1) * (l.factorial : ℝ) :=
      fun l => I.innerFormal_bound l z w hz' hw
    set bJ : ℕ → ℂ := fun l => if l < M + 1 then I.innerFormal l z w else 0 with hbJ_def
    have hbJ_bd : ∀ l, ‖bJ l‖ ≤ I.gevrey ^ (l + 1) * (l.factorial : ℝ) := by
      intro l
      simp only [hbJ_def]
      split_ifs
      · exact hb l
      · rw [norm_zero]
        exact mul_nonneg (pow_nonneg hg0.le _) (Nat.cast_nonneg _)
    have hbJ_zero : ∀ l, M + 1 ≤ l → bJ l = 0 := by
      intro l hl
      simp only [hbJ_def]
      rw [if_neg (by omega)]
    have hbJ_eq : ∀ l ∈ Finset.range (M + 1), bJ l = I.innerFormal l z w := by
      intro l hl
      simp only [hbJ_def]
      rw [if_pos (Finset.mem_range.mp hl)]
    have hpoly : ∑ l ∈ Finset.range (M + 1), bJ l * x ^ l =
        ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * x ^ l :=
      Finset.sum_congr rfl (fun l hl => by rw [hbJ_eq l hl])
    have hcoef : ∀ k ∈ Finset.range (M + 1),
        expSeq c (fun l => I.innerFormal l z w) k = expSeq c bJ k := by
      intro k hk
      have hk' : k < M + 1 := Finset.mem_range.mp hk
      exact expSeq_congr_upto c _ _ k
        (fun l hl => (hbJ_eq l (Finset.mem_range.mpr (by omega))).symm)
    have hθ : (2 : ℝ) ^ ⌈2 * ‖c‖ * I.gevrey⌉₊ * (2 * I.gevrey * ((M : ℝ) + 1) * ‖x‖) ≤ 1 / 2 := by
      have h1 : 2 * I.gevrey * ((M : ℝ) + 1) * ‖x‖ = 2 * I.gevrey * (((M : ℝ) + 1) * ‖x‖) := by
        ring
      rw [h1]
      have h2 : 2 * I.gevrey * (((M : ℝ) + 1) * ‖x‖) ≤ 2 * I.gevrey * p :=
        mul_le_mul_of_nonneg_left hMx (by linarith)
      have h3 : (2 : ℝ) ^ ⌈2 * ‖c‖ * I.gevrey⌉₊ * (2 * I.gevrey * (((M : ℝ) + 1) * ‖x‖)) ≤
          (2 : ℝ) ^ ⌈2 * ‖c‖ * I.gevrey⌉₊ * (2 * I.gevrey * p) :=
        mul_le_mul_of_nonneg_left h2 hMpos.le
      linarith
    have htail := expSeq_tail_bound c bJ I.gevrey hg1 M hbJ_bd hbJ_zero x hθ
    rw [hpoly] at htail
    have hsumE : ∑ k ∈ Finset.range (M + 1), expSeq c bJ k * x ^ k =
        ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * x ^ k :=
      Finset.sum_congr rfl (fun k hk => by rw [hcoef k hk])
    rw [hsumE] at htail
    have hinner_b : ‖I.inner R q z w‖ ≤ I.gevrey := I.inner_bound R q z w hq hqR hz hw hzR
    have hS_b := poly_partial_norm_le (fun l => I.innerFormal l z w) I.gevrey p hg1 M x hb hMx hgp
    have hIp' := hIp R q z w hq hqR hz hw hzR (M + 1) hJlo hJhi
    have hMa : ‖c * I.inner R q z w‖ ≤ 2 * ‖c‖ * I.gevrey := by
      have h1 : ‖c‖ * ‖I.inner R q z w‖ ≤ ‖c‖ * I.gevrey :=
        mul_le_mul_of_nonneg_left hinner_b (norm_nonneg _)
      have h2 : ‖c‖ * I.gevrey ≤ 2 * ‖c‖ * I.gevrey := by nlinarith [norm_nonneg c]
      rw [norm_mul]; linarith
    have hMb : ‖c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * x ^ l‖ ≤
        2 * ‖c‖ * I.gevrey := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hS_b (norm_nonneg c)).trans (le_of_eq (by ring))
    have hdiff : ‖c * I.inner R q z w - c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * x ^ l‖ ≤
        ‖c‖ * (CI * Real.exp (-(dI * ‖q‖))) := by
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left hIp' (norm_nonneg _)
    have hL := norm_exp_sub_exp_le' hMa hMb
    have hL' : ‖Complex.exp (c * I.inner R q z w) -
        Complex.exp (c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * x ^ l)‖ ≤
        2 * Real.exp (2 * ‖c‖ * I.gevrey) * (‖c‖ * (CI * Real.exp (-(dI * ‖q‖)))) :=
      hL.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
    have hE1 : Real.exp (-(dI * ‖q‖)) ≤ Real.exp (-(δ * ‖q‖)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (min_le_left dI (p * Real.log 2 / 2)) (norm_nonneg q)
      linarith
    have hhalf : (1 / 2 : ℝ) ^ (M + 1) ≤ Real.exp (-(δ * ‖q‖)) := by
      have heq : (1 / 2 : ℝ) ^ (M + 1) = Real.exp (((M + 1 : ℕ) : ℝ) * Real.log (1 / 2)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [heq]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (1 / 2 : ℝ) = - Real.log 2 := by rw [one_div, Real.log_inv]
      have hδ2 : δ ≤ p * Real.log 2 / 2 := min_le_right _ _
      rw [hlog]
      push_cast
      have h1 := mul_le_mul_of_nonneg_right hδ2 (norm_nonneg q)
      have h2 := mul_le_mul_of_nonneg_right hJlo' hlog2.le
      have key2 : δ * ‖q‖ ≤ ((M : ℝ) + 1) * Real.log 2 := by linarith
      linarith
    have htail' : ‖Complex.exp (c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * x ^ l) -
        ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * x ^ k‖ ≤
        Real.exp (‖c‖ * I.gevrey) * 2 ^ (⌈2 * ‖c‖ * I.gevrey⌉₊ + 1) * Real.exp (-(δ * ‖q‖)) :=
      htail.trans (mul_le_mul_of_nonneg_left hhalf (by positivity))
    have key : ‖Complex.exp (c * I.inner R q z w) -
        ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * x ^ k‖ ≤
        ‖Complex.exp (c * I.inner R q z w) -
          Complex.exp (c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * x ^ l)‖ +
        ‖Complex.exp (c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * x ^ l) -
          ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * x ^ k‖ := by
      have heq : Complex.exp (c * I.inner R q z w) -
          ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * x ^ k =
          (Complex.exp (c * I.inner R q z w) -
            Complex.exp (c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * x ^ l)) +
          (Complex.exp (c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * x ^ l) -
            ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * x ^ k) := by
        ring
      rw [heq]
      exact norm_add_le _ _
    have hfinal : 2 * Real.exp (2 * ‖c‖ * I.gevrey) * (‖c‖ * (CI * Real.exp (-(dI * ‖q‖)))) +
        Real.exp (‖c‖ * I.gevrey) * 2 ^ (⌈2 * ‖c‖ * I.gevrey⌉₊ + 1) * Real.exp (-(δ * ‖q‖)) ≤
        K * Real.exp (-(δ * ‖q‖)) := by
      have hcC : 0 ≤ ‖c‖ * CI := mul_nonneg (norm_nonneg _) hCI.le
      have h1 : 2 * Real.exp (2 * ‖c‖ * I.gevrey) * (‖c‖ * (CI * Real.exp (-(dI * ‖q‖)))) ≤
          2 * Real.exp (2 * ‖c‖ * I.gevrey) * (‖c‖ * CI) * Real.exp (-(δ * ‖q‖)) := by
        have h2 : ‖c‖ * (CI * Real.exp (-(dI * ‖q‖))) ≤ ‖c‖ * CI * Real.exp (-(δ * ‖q‖)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hE1 hcC
        calc 2 * Real.exp (2 * ‖c‖ * I.gevrey) * (‖c‖ * (CI * Real.exp (-(dI * ‖q‖))))
            = 2 * Real.exp (2 * ‖c‖ * I.gevrey) * (‖c‖ * (CI * Real.exp (-(dI * ‖q‖)))) := rfl
          _ ≤ 2 * Real.exp (2 * ‖c‖ * I.gevrey) * (‖c‖ * CI * Real.exp (-(δ * ‖q‖))) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * Real.exp (2 * ‖c‖ * I.gevrey) * (‖c‖ * CI) * Real.exp (-(δ * ‖q‖)) := by ring
      calc 2 * Real.exp (2 * ‖c‖ * I.gevrey) * (‖c‖ * (CI * Real.exp (-(dI * ‖q‖))))
          + Real.exp (‖c‖ * I.gevrey) * 2 ^ (⌈2 * ‖c‖ * I.gevrey⌉₊ + 1) * Real.exp (-(δ * ‖q‖))
          ≤ 2 * Real.exp (2 * ‖c‖ * I.gevrey) * (‖c‖ * CI) * Real.exp (-(δ * ‖q‖)) +
            Real.exp (‖c‖ * I.gevrey) * 2 ^ (⌈2 * ‖c‖ * I.gevrey⌉₊ + 1) * Real.exp (-(δ * ‖q‖)) :=
            add_le_add h1 le_rfl
        _ = K * Real.exp (-(δ * ‖q‖)) := by rw [hK_def]; ring
    calc ‖Complex.exp (c * I.inner R q z w) -
          ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * x ^ k‖
        ≤ _ := key
      _ ≤ 2 * Real.exp (2 * ‖c‖ * I.gevrey) * (‖c‖ * (CI * Real.exp (-(dI * ‖q‖)))) +
            Real.exp (‖c‖ * I.gevrey) * 2 ^ (⌈2 * ‖c‖ * I.gevrey⌉₊ + 1) * Real.exp (-(δ * ‖q‖)) :=
            add_le_add hL' htail'
      _ ≤ K * Real.exp (-(δ * ‖q‖)) := hfinal

/-- The infinite coefficients of the exponentiated inner factor have the z-expansion of
the exponential of the polynomial truncation. -/
private theorem expInner_innerInfinite_bound {a d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (I : SlowChargeInner d r θ₀ α₀ room upper)
    (c : ℂ) : ∀ α : ℕ, ∃ C : ℝ, ∀ (q : ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
        ‖expSeq c (fun β => I.innerInfinite β q w) α‖ ≤ C := by
  intro α
  choose C hC using I.innerInfinite_bound
  set m : ℝ := ∑ l ∈ Finset.range (α + 1), ‖c‖ * (l : ℝ) * max (C l) 0 with hm_def
  refine ⟨Real.exp (‖c‖ * max (C 0) 0) * ((α : ℝ) + 1) ^ ⌈m⌉₊, ?_⟩
  intro q w hq hw
  have hbound : ∀ l, ‖I.innerInfinite l q w‖ ≤ max (C l) 0 := fun l =>
    (hC l q w hq hw).trans (le_max_left _ _)
  have hnn : ∀ l : ℕ, 0 ≤ ‖c‖ * (l : ℝ) * max (C l) 0 := fun l =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg l)) (le_max_right _ _)
  have hm : ∀ k ≤ α, ∑ l ∈ Finset.range (k + 1), ‖c‖ * (l : ℝ) * ‖I.innerInfinite l q w‖ * (1 : ℝ) ^ l
      ≤ m := by
    intro k hk
    calc ∑ l ∈ Finset.range (k + 1), ‖c‖ * (l : ℝ) * ‖I.innerInfinite l q w‖ * (1 : ℝ) ^ l
        ≤ ∑ l ∈ Finset.range (k + 1), ‖c‖ * (l : ℝ) * max (C l) 0 := by
          apply Finset.sum_le_sum
          intro l _
          rw [one_pow, mul_one]
          exact mul_le_mul_of_nonneg_left (hbound l)
            (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg l))
      _ ≤ ∑ l ∈ Finset.range (α + 1), ‖c‖ * (l : ℝ) * max (C l) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun l _ _ => hnn l)
  have hmaj := expSeq_majorant c (fun β => I.innerInfinite β q w) (ρ := 1) (m := m)
    zero_le_one ⌈m⌉₊ α hm (Nat.le_ceil m) α le_rfl
  have hE0 : ‖expSeq c (fun β => I.innerInfinite β q w) 0‖ ≤ Real.exp (‖c‖ * max (C 0) 0) := by
    rw [expSeq_zero, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc (c * I.innerInfinite 0 q w).re ≤ ‖c * I.innerInfinite 0 q w‖ := Complex.re_le_norm _
      _ = ‖c‖ * ‖I.innerInfinite 0 q w‖ := norm_mul _ _
      _ ≤ ‖c‖ * max (C 0) 0 := mul_le_mul_of_nonneg_left (hbound 0) (norm_nonneg _)
  rw [one_pow, mul_one] at hmaj
  have hpow : (0 : ℝ) ≤ ((α : ℝ) + 1) ^ ⌈m⌉₊ := by positivity
  calc ‖expSeq c (fun β => I.innerInfinite β q w) α‖
      ≤ ‖expSeq c (fun β => I.innerInfinite β q w) 0‖ * ((α : ℝ) + 1) ^ ⌈m⌉₊ := hmaj
    _ ≤ Real.exp (‖c‖ * max (C 0) 0) * ((α : ℝ) + 1) ^ ⌈m⌉₊ :=
        mul_le_mul_of_nonneg_right hE0 hpow

/-- The infinite approximation of the exponentiated inner factor. -/
private theorem expInner_inner_infinite {a d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (I : SlowChargeInner d r θ₀ α₀ room upper) (c : ℂ) :
    ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < r → w ∈ room →
        ‖z‖ ^ d * R < 128 * ‖q‖ →
          ‖Complex.exp (c * I.inner R q z w) -
              ∑ α ∈ Finset.range N, expSeq c (fun β => I.innerInfinite β q w) α * z ^ α‖ ≤
            C * (‖z‖ ^ N + R⁻¹ ^ N) := by
  intro N
  rcases le_or_gt r 0 with hr_nonpos | hr
  · refine ⟨1, one_pos, fun R q z w _ _ hz _ _ => ?_⟩
    exact absurd (lt_of_le_of_lt (norm_nonneg z) hz) (not_lt.mpr hr_nonpos)
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · refine ⟨Real.exp (‖c‖ * I.gevrey) + 1, by positivity, ?_⟩
    intro R q z w hq hqR hz hw hzR
    have hzr : ‖z‖ < 2 * r := by linarith [norm_nonneg z]
    have hb := expInner_inner_bound I c R q z w hq hqR hzr hw hzR
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero]
    linarith [Real.exp_pos (‖c‖ * I.gevrey)]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨C0, hC0pos, hC0⟩ := I.inner_infinite (M + 1)
  choose Cb hCb using I.innerInfinite_bound
  set Cp : ℕ → ℝ := fun β => max (Cb β) 0 with hCp_def
  have hCp_nn : ∀ β, 0 ≤ Cp β := fun β => le_max_right _ _
  have hCp_ge : ∀ β (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
      ‖I.innerInfinite β q w‖ ≤ Cp β := fun β q w hq hw => (hCb β q w hq hw).trans (le_max_left _ _)
  have hρ : (0 : ℝ) < 2 * r := by linarith
  set ρ : ℝ := 2 * r with hρ_def
  set mm : ℝ := ∑ β ∈ Finset.range (M + 1), ‖c‖ * (β : ℝ) * Cp β * ρ ^ β with hmm_def
  have hmm_nn : 0 ≤ mm := Finset.sum_nonneg (fun β _ => by
    apply mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg β)) (hCp_nn β))
    exact pow_nonneg hρ.le β)
  set M' : ℕ := ⌈mm⌉₊ with hM'_def
  have hMc : mm ≤ (M' : ℝ) := Nat.le_ceil mm
  set f : ℕ → ℝ := fun n => ((M + 1 + n + 1 : ℕ) : ℝ) ^ M' * (1 / 2 : ℝ) ^ n with hf_def
  have hsumf : Summable f := summable_poly_geom (M + 1) M'
  have hf_nn : ∀ n, 0 ≤ f n := fun n =>
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by norm_num) _)
  set S : ℝ := ∑' n, f n with hS_def
  have hS0 : 0 ≤ S := tsum_nonneg hf_nn
  set e0 : ℝ := Real.exp (‖c‖ * Cp 0) with he0_def
  set ML : ℝ := ‖c‖ * (I.gevrey + ∑ β ∈ Finset.range (M + 1), Cp β * r ^ β) with hML_def
  have hsumr_nn : 0 ≤ ∑ β ∈ Finset.range (M + 1), Cp β * r ^ β :=
    Finset.sum_nonneg (fun β _ => mul_nonneg (hCp_nn β) (pow_nonneg hr.le β))
  refine ⟨2 * Real.exp ML * ‖c‖ * C0 + e0 * S / ρ ^ (M + 1) + 1, ?_, ?_⟩
  · have h2e : 0 ≤ 2 * Real.exp ML := by positivity
    have h1 : 0 ≤ 2 * Real.exp ML * ‖c‖ * C0 := mul_nonneg (mul_nonneg h2e (norm_nonneg _)) hC0pos.le
    have h2 : 0 ≤ e0 * S / ρ ^ (M + 1) := div_nonneg (mul_nonneg (Real.exp_pos _).le hS0) (by positivity)
    linarith
  intro R q z w hq hqR hz hw hzR
  have hz2 : ‖z‖ < 2 * r := by linarith [norm_nonneg z]
  have hRpos : 0 < R := by linarith [norm_nonneg q]
  have hinner_b := I.inner_bound R q z w hq hqR hz2 hw hzR
  -- the coefficients truncated at degree `M`
  set b' : ℕ → ℂ := fun l => if l < M + 1 then I.innerInfinite l q w else 0 with hb'_def
  have hb'_zero : ∀ l, M + 1 ≤ l → b' l = 0 := by
    intro l hl
    simp only [hb'_def]
    rw [if_neg (by omega)]
  have hb'_norm : ∀ l, ‖b' l‖ ≤ if l < M + 1 then Cp l else 0 := by
    intro l
    simp only [hb'_def]
    split_ifs with hl
    · exact hCp_ge l q w hq hw
    · simp
  have hm : ∀ k : ℕ, ∑ l ∈ Finset.range (k + 1), ‖c‖ * (l : ℝ) * ‖b' l‖ * ρ ^ l ≤ mm := by
    intro k
    calc ∑ l ∈ Finset.range (k + 1), ‖c‖ * (l : ℝ) * ‖b' l‖ * ρ ^ l
        ≤ ∑ l ∈ Finset.range (k + 1), (if l < M + 1 then ‖c‖ * (l : ℝ) * Cp l * ρ ^ l else 0) := by
          apply Finset.sum_le_sum
          intro l _
          have hnn : 0 ≤ ‖c‖ * (l : ℝ) := mul_nonneg (norm_nonneg _) (Nat.cast_nonneg l)
          split_ifs with hl
          · have := hb'_norm l
            rw [if_pos hl] at this
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hnn) (pow_nonneg hρ.le l)
          · rw [hb'_zero l (by omega)]
            simp only [norm_zero, mul_zero, zero_mul]
            exact le_rfl
      _ ≤ ∑ l ∈ Finset.range (M + 1), ‖c‖ * (l : ℝ) * Cp l * ρ ^ l := by
          apply sum_ite_lt_le _ (fun l => mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
            (Nat.cast_nonneg l)) (hCp_nn l)) (pow_nonneg hρ.le l)) (M + 1) k
      _ = mm := rfl
  have hE0 : ‖expSeq c b' 0‖ ≤ e0 := by
    rw [expSeq_zero, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hb0 : ‖b' 0‖ ≤ Cp 0 := by
      have := hb'_norm 0
      rw [if_pos (by omega)] at this
      exact this
    calc (c * b' 0).re ≤ ‖c * b' 0‖ := Complex.re_le_norm _
      _ = ‖c‖ * ‖b' 0‖ := norm_mul _ _
      _ ≤ ‖c‖ * Cp 0 := mul_le_mul_of_nonneg_left hb0 (norm_nonneg _)
  have hmaj : ∀ k : ℕ, ‖expSeq c b' k‖ * ρ ^ k ≤ e0 * ((k : ℝ) + 1) ^ M' := fun k =>
    (expSeq_majorant c b' hρ.le M' k (fun k' _ => hm k') hMc k le_rfl).trans
      (mul_le_mul_of_nonneg_right hE0 (by positivity))
  have hθ_nn : 0 ≤ ‖z‖ / ρ := div_nonneg (norm_nonneg _) hρ.le
  have hθ : ‖z‖ / ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hS := expPoly_hasSum c b' M hb'_zero z
  have hT := (hasSum_nat_add_iff' (M + 1)).mpr hS
  have hcomp : HasSum (fun n => e0 * (‖z‖ / ρ) ^ (M + 1) * f n) (e0 * (‖z‖ / ρ) ^ (M + 1) * S) :=
    hsumf.hasSum.mul_left _
  have hbd : ∀ n : ℕ, ‖expSeq c b' (n + (M + 1)) * z ^ (n + (M + 1))‖ ≤
      e0 * (‖z‖ / ρ) ^ (M + 1) * f n := by
    intro n
    have hk := hmaj (n + (M + 1))
    have hzk : ‖z‖ ^ (n + (M + 1)) = ρ ^ (n + (M + 1)) * (‖z‖ / ρ) ^ (n + (M + 1)) := by
      rw [← mul_pow, mul_div_cancel₀ _ (ne_of_gt hρ)]
    have hθpow : (‖z‖ / ρ) ^ (n + (M + 1)) ≤ (‖z‖ / ρ) ^ (M + 1) * (1 / 2) ^ n := by
      rw [add_comm n, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ_nn hθ n) (pow_nonneg hθ_nn _)
    have hcast : ((n + (M + 1) : ℕ) : ℝ) + 1 = ((M + 1 + n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hk' : ‖expSeq c b' (n + (M + 1))‖ * ρ ^ (n + (M + 1)) ≤
        e0 * ((M + 1 + n + 1 : ℕ) : ℝ) ^ M' := by
      rw [← hcast]
      exact hk
    rw [norm_mul, norm_pow, hzk]
    calc ‖expSeq c b' (n + (M + 1))‖ * (ρ ^ (n + (M + 1)) * (‖z‖ / ρ) ^ (n + (M + 1)))
        = (‖expSeq c b' (n + (M + 1))‖ * ρ ^ (n + (M + 1))) * (‖z‖ / ρ) ^ (n + (M + 1)) := by ring
      _ ≤ (e0 * ((M + 1 + n + 1 : ℕ) : ℝ) ^ M') * (‖z‖ / ρ) ^ (n + (M + 1)) :=
          mul_le_mul_of_nonneg_right hk' (pow_nonneg hθ_nn _)
      _ ≤ (e0 * ((M + 1 + n + 1 : ℕ) : ℝ) ^ M') * ((‖z‖ / ρ) ^ (M + 1) * (1 / 2) ^ n) :=
          mul_le_mul_of_nonneg_left hθpow
            (mul_nonneg (Real.exp_pos _).le (pow_nonneg (Nat.cast_nonneg _) _))
      _ = e0 * (‖z‖ / ρ) ^ (M + 1) * f n := by
          simp only [hf_def]
          ring
  have hbound_tail := hT.norm_le_of_bounded hcomp hbd
  have hpartial : ∑ k ∈ Finset.range (M + 1), expSeq c b' k * z ^ k =
      ∑ α ∈ Finset.range (M + 1), expSeq c (fun β => I.innerInfinite β q w) α * z ^ α :=
    Finset.sum_congr rfl (fun k hk => by
      have hk' : k < M + 1 := Finset.mem_range.mp hk
      rw [expSeq_congr_upto c b' (fun β => I.innerInfinite β q w) k (fun l hl => by
        simp only [hb'_def]
        rw [if_pos (by omega)])])
  have hPsum : ∑ l ∈ Finset.range (M + 1), b' l * z ^ l =
      ∑ α ∈ Finset.range (M + 1), I.innerInfinite α q w * z ^ α :=
    Finset.sum_congr rfl (fun l hl => by
      simp only [hb'_def]
      rw [if_pos (Finset.mem_range.mp hl)])
  rw [hPsum, hpartial] at hbound_tail
  have hC0' := hC0 R q z w hq hqR hz hw hzR
  set P : ℂ := ∑ α ∈ Finset.range (M + 1), I.innerInfinite α q w * z ^ α with hP_def
  have hP_b : ‖P‖ ≤ ∑ α ∈ Finset.range (M + 1), Cp α * r ^ α := by
    rw [hP_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun α _ => ?_))
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hCp_ge α q w hq hw) (pow_le_pow_left₀ (norm_nonneg z) hz.le α)
      (by positivity) (hCp_nn α)
  have hsumr_le : ∑ α ∈ Finset.range (M + 1), Cp α * r ^ α ≤ ∑ β ∈ Finset.range (M + 1), Cp β * r ^ β :=
    le_rfl
  have hMa : ‖c * I.inner R q z w‖ ≤ ML := by
    rw [norm_mul]
    have h1 : ‖c‖ * ‖I.inner R q z w‖ ≤ ‖c‖ * I.gevrey :=
      mul_le_mul_of_nonneg_left hinner_b (norm_nonneg _)
    have h2 : ‖c‖ * I.gevrey ≤ ML := by
      rw [hML_def]
      nlinarith [norm_nonneg c, hsumr_nn]
    linarith
  have hMb : ‖c * P‖ ≤ ML := by
    rw [norm_mul]
    have h1 : ‖c‖ * ‖P‖ ≤ ‖c‖ * ∑ α ∈ Finset.range (M + 1), Cp α * r ^ α :=
      mul_le_mul_of_nonneg_left hP_b (norm_nonneg _)
    have h2 : ‖c‖ * ∑ α ∈ Finset.range (M + 1), Cp α * r ^ α ≤ ML := by
      rw [hML_def]
      nlinarith [norm_nonneg c, I.one_le_gevrey]
    linarith
  have hL := norm_exp_sub_exp_le' hMa hMb
  set X : ℝ := ‖z‖ ^ (M + 1) + R⁻¹ ^ (M + 1) with hX_def
  have hRinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hRpos.le
  have hX_nn : 0 ≤ X := add_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg hRinv _)
  have hdiff : ‖c * I.inner R q z w - c * P‖ ≤ ‖c‖ * (C0 * X) := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left hC0' (norm_nonneg _)
  have hsplit : Complex.exp (c * I.inner R q z w) -
      ∑ α ∈ Finset.range (M + 1), expSeq c (fun β => I.innerInfinite β q w) α * z ^ α =
      (Complex.exp (c * I.inner R q z w) - Complex.exp (c * P)) +
      (Complex.exp (c * P) - ∑ α ∈ Finset.range (M + 1), expSeq c (fun β => I.innerInfinite β q w) α * z ^ α) := by
    ring
  have hBX : e0 * (‖z‖ / ρ) ^ (M + 1) * S ≤ (e0 * S / ρ ^ (M + 1)) * X := by
    have heq : e0 * (‖z‖ / ρ) ^ (M + 1) * S = (e0 * S / ρ ^ (M + 1)) * ‖z‖ ^ (M + 1) := by
      rw [div_pow]
      ring
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg (Real.exp_pos _).le hS0) (pow_nonneg hρ.le _))
    exact le_add_of_nonneg_right (pow_nonneg hRinv _)
  have hexp : (2 * Real.exp ML * ‖c‖ * C0 + e0 * S / ρ ^ (M + 1) + 1) * X =
      (2 * Real.exp ML * ‖c‖ * C0) * X + (e0 * S / ρ ^ (M + 1)) * X + X := by ring
  have hAX : 2 * Real.exp ML * (‖c‖ * (C0 * X)) = (2 * Real.exp ML * ‖c‖ * C0) * X := by ring
  calc ‖Complex.exp (c * I.inner R q z w) -
        ∑ α ∈ Finset.range (M + 1), expSeq c (fun β => I.innerInfinite β q w) α * z ^ α‖
      ≤ ‖Complex.exp (c * I.inner R q z w) - Complex.exp (c * P)‖ +
        ‖Complex.exp (c * P) - ∑ α ∈ Finset.range (M + 1), expSeq c (fun β => I.innerInfinite β q w) α * z ^ α‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ ≤ 2 * Real.exp ML * (‖c‖ * (C0 * X)) + e0 * (‖z‖ / ρ) ^ (M + 1) * S :=
        add_le_add (hL.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))) hbound_tail
    _ ≤ (2 * Real.exp ML * ‖c‖ * C0 + e0 * S / ρ ^ (M + 1) + 1) * X := by
        rw [hexp, hAX]
        linarith [hBX, hX_nn]


private theorem norm_exp_le_exp_of_norm_le {w : ℂ} {M : ℝ} (hw : ‖w‖ ≤ M) :
    ‖Complex.exp w‖ ≤ Real.exp M := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hw)

/-- The Taylor coefficient of order `n` at `0` of the exponential of a polynomial of degree `n`. -/
private theorem iteratedDeriv_exp_poly_trunc (c : ℂ) (b : ℕ → ℂ) (n : ℕ) :
    iteratedDeriv n (fun s : ℂ => Complex.exp (c * ∑ l ∈ Finset.range (n + 1), b l * s ^ l)) 0 =
      (n.factorial : ℂ) * expSeq c b n := by
  have h := iteratedDeriv_expPoly_eq c (fun l => if l < n + 1 then b l else 0) n
    (fun l hl => by rw [if_neg (show ¬ (l < n + 1) by omega)]) n
  have hsum : ∀ s : ℂ, (∑ l ∈ Finset.range (n + 1), (if l < n + 1 then b l else 0) * s ^ l) =
      ∑ l ∈ Finset.range (n + 1), b l * s ^ l := fun s =>
    Finset.sum_congr rfl (fun l hl => by rw [if_pos (Finset.mem_range.mp hl)])
  have hcoef : expSeq c (fun l => if l < n + 1 then b l else 0) n = expSeq c b n :=
    expSeq_congr_upto c _ _ n (fun l hl => by rw [if_pos (show l < n + 1 by omega)])
  simp only [hsum] at h
  rw [h, hcoef]

/-- Cauchy estimate for the Taylor coefficient at `0` of a function bounded on a circle. -/
private theorem norm_iteratedDeriv_div_le {h : ℂ → ℂ} {R C : ℝ} (n : ℕ) (hR : 0 < R)
    (hh : DiffContOnCl ℂ h (Metric.ball 0 R)) (hC : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖h z‖ ≤ C) :
    ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ≤ C / R ^ n := by
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hh hC
  have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hfpos]
  calc ‖iteratedDeriv n h 0‖ ≤ (n.factorial : ℝ) * C / R ^ n := h1
    _ = C / R ^ n * (n.factorial : ℝ) := by ring

/-- Bound on the coefficients of the exponential of a polynomial from its coefficient sum. -/
private theorem norm_expSeq_le (c : ℂ) (b : ℕ → ℂ) (n : ℕ) (M : ℝ)
    (hM : ‖c‖ * ∑ l ∈ Finset.range (n + 1), ‖b l‖ ≤ M) :
    ‖expSeq c b n‖ ≤ Real.exp M := by
  have hdiff : DiffContOnCl ℂ
      (fun s : ℂ => Complex.exp (c * ∑ l ∈ Finset.range (n + 1), b l * s ^ l)) (Metric.ball 0 1) :=
    Differentiable.diffContOnCl (by fun_prop)
  have hC : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖Complex.exp (c * ∑ l ∈ Finset.range (n + 1), b l * z ^ l)‖ ≤ Real.exp M := by
    intro z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    apply norm_exp_le_exp_of_norm_le
    refine le_trans ?_ hM
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
    rw [norm_mul, norm_pow, hz1, one_pow, mul_one]
  have h := norm_iteratedDeriv_div_le n one_pos hdiff hC
  have hfac0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfac : iteratedDeriv n
      (fun s : ℂ => Complex.exp (c * ∑ l ∈ Finset.range (n + 1), b l * s ^ l)) 0 /
      (n.factorial : ℂ) = expSeq c b n := by
    rw [iteratedDeriv_exp_poly_trunc, mul_div_cancel_left₀ _ hfac0]
  rw [hfac, one_pow, div_one] at h
  exact h

/-- Lipschitz bound for the coefficients of the exponential of a polynomial, by Cauchy. -/
private theorem norm_expSeq_sub_le (c : ℂ) (b b' : ℕ → ℂ) (n : ℕ) (M : ℝ)
    (hM : ‖c‖ * ∑ l ∈ Finset.range (n + 1), ‖b l‖ ≤ M)
    (hM' : ‖c‖ * ∑ l ∈ Finset.range (n + 1), ‖b' l‖ ≤ M) :
    ‖expSeq c b n - expSeq c b' n‖ ≤
      2 * Real.exp M * ‖c‖ * ∑ l ∈ Finset.range (n + 1), ‖b l - b' l‖ := by
  have hdiff : DiffContOnCl ℂ (fun s : ℂ =>
      Complex.exp (c * ∑ l ∈ Finset.range (n + 1), b l * s ^ l) -
        Complex.exp (c * ∑ l ∈ Finset.range (n + 1), b' l * s ^ l)) (Metric.ball 0 1) :=
    Differentiable.diffContOnCl (by fun_prop)
  have hC : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖Complex.exp (c * ∑ l ∈ Finset.range (n + 1), b l * z ^ l) -
        Complex.exp (c * ∑ l ∈ Finset.range (n + 1), b' l * z ^ l)‖ ≤
      2 * Real.exp M * ‖c‖ * ∑ l ∈ Finset.range (n + 1), ‖b l - b' l‖ := by
    intro z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hP : ‖c * ∑ l ∈ Finset.range (n + 1), b l * z ^ l‖ ≤ M := by
      refine le_trans ?_ hM
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
      rw [norm_mul, norm_pow, hz1, one_pow, mul_one]
    have hP' : ‖c * ∑ l ∈ Finset.range (n + 1), b' l * z ^ l‖ ≤ M := by
      refine le_trans ?_ hM'
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
      rw [norm_mul, norm_pow, hz1, one_pow, mul_one]
    have hL := norm_exp_sub_exp_le' hP hP'
    have hS : ‖c * ∑ l ∈ Finset.range (n + 1), b l * z ^ l -
        c * ∑ l ∈ Finset.range (n + 1), b' l * z ^ l‖ ≤
        ‖c‖ * ∑ l ∈ Finset.range (n + 1), ‖b l - b' l‖ := by
      rw [← mul_sub, norm_mul, ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
      rw [← sub_mul, norm_mul, norm_pow, hz1, one_pow, mul_one]
    calc _ ≤ 2 * Real.exp M * ‖c * ∑ l ∈ Finset.range (n + 1), b l * z ^ l -
          c * ∑ l ∈ Finset.range (n + 1), b' l * z ^ l‖ := hL
      _ ≤ 2 * Real.exp M * (‖c‖ * ∑ l ∈ Finset.range (n + 1), ‖b l - b' l‖) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 2 * Real.exp M * ‖c‖ * ∑ l ∈ Finset.range (n + 1), ‖b l - b' l‖ := by ring
  have h := norm_iteratedDeriv_div_le n one_pos hdiff hC
  have hfac0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hcd : ∀ b0 : ℕ → ℂ, ContDiffAt ℂ n (fun s : ℂ =>
      Complex.exp (c * ∑ l ∈ Finset.range (n + 1), b0 l * s ^ l)) 0 := fun b0 =>
    (by fun_prop : ContDiff ℂ n (fun s : ℂ =>
      Complex.exp (c * ∑ l ∈ Finset.range (n + 1), b0 l * s ^ l))).contDiffAt
  have hsub : iteratedDeriv n (fun s : ℂ => Complex.exp (c * ∑ l ∈ Finset.range (n + 1), b l * s ^ l) -
      Complex.exp (c * ∑ l ∈ Finset.range (n + 1), b' l * s ^ l)) 0 =
      iteratedDeriv n (fun s : ℂ => Complex.exp (c * ∑ l ∈ Finset.range (n + 1), b l * s ^ l)) 0 -
      iteratedDeriv n (fun s : ℂ => Complex.exp (c * ∑ l ∈ Finset.range (n + 1), b' l * s ^ l)) 0 :=
    iteratedDeriv_sub (hcd b) (hcd b')
  rw [hsub, sub_div, iteratedDeriv_exp_poly_trunc, iteratedDeriv_exp_poly_trunc,
    mul_div_cancel_left₀ _ hfac0, mul_div_cancel_left₀ _ hfac0] at h
  rw [one_pow, div_one] at h
  exact h

/-- Taylor coefficients at `0` of `exp (c * g)` for `g` analytic near `0`: the derivative
recursion of `expSeq`. -/
private theorem iteratedDeriv_exp_mul_eq {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R)) (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z => Complex.exp (c * g z)) 0 =
      (k.factorial : ℂ) * expSeq c (fun β => iteratedDeriv β g 0 / (β.factorial : ℂ)) k := by
  have hmem : Metric.ball (0 : ℂ) R ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 hR
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR
  have hdg : AnalyticOnNhd ℂ (deriv g) (Metric.ball 0 R) := hg.deriv
  have hdg0 : ∀ n : ℕ, ContDiffAt ℂ n (deriv g) 0 := fun n => (hdg 0 h0).contDiffAt
  have hE0 : ∀ n : ℕ, ContDiffAt ℂ n (fun z => Complex.exp (c * g z)) 0 := fun n =>
    ((analyticOnNhd_const.mul hg).cexp 0 h0).contDiffAt
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, T = fun β => iteratedDeriv β g 0 / (β.factorial : ℂ) :=
    ⟨_, rfl⟩
  have hTg : ∀ β : ℕ, iteratedDeriv β g 0 = (β.factorial : ℂ) * T β := by
    intro β
    have hβ : (β.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero β
    rw [hT]
    field_simp
  rw [← hT]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  cases k with
  | zero =>
    have hT0 : T 0 = g 0 := by
      have h := hTg 0
      rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at h
      exact h.symm
    rw [iteratedDeriv_zero, expSeq_zero, hT0, Nat.factorial_zero, Nat.cast_one, one_mul]
  | succ k =>
    have hev : deriv (fun z => Complex.exp (c * g z)) =ᶠ[nhds (0 : ℂ)]
        (fun z => (c * deriv g z) * Complex.exp (c * g z)) := by
      filter_upwards [hmem] with z hz
      have hd : HasDerivAt (fun y => c * g y) (c * deriv g z) z :=
        ((hg z hz).differentiableAt.hasDerivAt).const_mul c
      rw [hd.cexp.deriv]
      ring
    have hD : iteratedDeriv (k + 1) (fun z => Complex.exp (c * g z)) 0 =
        iteratedDeriv k (fun z => (c * deriv g z) * Complex.exp (c * g z)) 0 := by
      rw [iteratedDeriv_succ']
      exact hev.iteratedDeriv_eq k
    have hsum : ∀ i ∈ Finset.range (k + 1),
        (k.choose i : ℂ) * iteratedDeriv i (fun z => c * deriv g z) 0 *
          iteratedDeriv (k - i) (fun z => Complex.exp (c * g z)) 0 =
        (k.factorial : ℂ) * (c * ((i : ℂ) + 1) * T (i + 1) * expSeq c T (k - i)) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hD1 : iteratedDeriv i (fun z => c * deriv g z) 0 =
          c * iteratedDeriv (i + 1) g 0 := by
        rw [iteratedDeriv_const_mul c (hdg0 i), iteratedDeriv_succ']
      have hD2 : iteratedDeriv (k - i) (fun z => Complex.exp (c * g z)) 0 =
          ((k - i).factorial : ℂ) * expSeq c T (k - i) := ih (k - i) (by omega)
      have hchoose : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
          (k.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
      rw [hD1, hD2, hTg (i + 1), Nat.factorial_succ i]
      push_cast
      linear_combination (c * ((i : ℂ) + 1) * T (i + 1) * expSeq c T (k - i)) * hchoose
    have hdgc : ContDiffAt ℂ k (fun z => c * deriv g z) 0 := contDiffAt_const.mul (hdg0 k)
    rw [hD, iteratedDeriv_fun_mul hdgc (hE0 k), Finset.sum_congr rfl hsum, ← Finset.mul_sum,
      expSeq_succ]
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [Nat.factorial_succ k]
    push_cast
    field_simp

/-- Taylor coefficients of a finite sum of products with constants. -/
private theorem iteratedDeriv_sum_mul_const {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (w : ι → ℂ) (n : ℕ) (x : ℂ) (hf : ∀ i ∈ s, ContDiffAt ℂ n (f i) x) :
    iteratedDeriv n (fun z => ∑ i ∈ s, f i z * w i) x =
      ∑ i ∈ s, iteratedDeriv n (f i) x * w i := by
  have h : iteratedDeriv n (fun z => ∑ i ∈ s, f i z * w i) x =
      ∑ i ∈ s, iteratedDeriv n (fun z => f i z * w i) x :=
    iteratedDeriv_fun_sum (fun i hi => (hf i hi).mul contDiffAt_const)
  rw [h]
  exact Finset.sum_congr rfl (fun i _ => iteratedDeriv_mul_const_field (f i) (w i))

/-- The family of bounds `Q β p δ C` for `β < N` with a common proportion, decay and constant. -/
private theorem exists_family_bound (Q : ℕ → ℝ → ℝ → ℝ → Prop)
    (hmono : ∀ (β : ℕ) (p δ C δ' C' : ℝ), Q β p δ C → 0 < δ' → δ' ≤ δ → 0 ≤ C → C ≤ C' →
      Q β p δ' C')
    (hfield : ∀ β : ℕ, ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ Q β p δ C) (N : ℕ) :
    ∃ P0 : ℝ, 0 < P0 ∧ ∀ p : ℝ, 0 < p → p ≤ P0 →
      ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ β < N, Q β p δ C := by
  induction N with
  | zero =>
    exact ⟨1, one_pos, fun p _ _ => ⟨1, 1, one_pos, one_pos,
      fun β hβ => absurd hβ (Nat.not_lt_zero β)⟩⟩
  | succ N ih =>
    obtain ⟨P1, hP1, hP1'⟩ := ih
    obtain ⟨p₀, hp₀, hp₀'⟩ := hfield N
    refine ⟨min P1 p₀, lt_min hP1 hp₀, fun p hp hpp => ?_⟩
    obtain ⟨δ, C, hδ, hC, hQ⟩ := hP1' p hp (hpp.trans (min_le_left _ _))
    obtain ⟨δ', C', hδ', hC', hQ'⟩ := hp₀' p hp (hpp.trans (min_le_right _ _))
    refine ⟨min δ δ', C + C', lt_min hδ hδ', by linarith, fun β hβ => ?_⟩
    by_cases hlt : β < N
    · exact hmono β p δ C (min δ δ') (C + C') (hQ β hlt) (lt_min hδ hδ')
        (min_le_left _ _) hC.le (by linarith)
    · have hβN : β = N := by omega
      subst hβN
      exact hmono β p δ' C' (min δ δ') (C + C') hQ' (lt_min hδ hδ')
        (min_le_right _ _) hC'.le (by linarith)

/-- The infinite-coefficient approximation of order `β`, with proportion `p`, decay `δ` and
constant `C`. -/
private def infInnerBound {a d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (I : SlowChargeInner d r θ₀ α₀ room upper) (β : ℕ) (p δ C : ℝ) : Prop :=
  ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
    ∀ J : ℕ, p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
      ‖I.innerInfinite β q w - ∑ k ∈ Finset.range J,
          (iteratedDeriv β (fun z => I.innerFormal k z w) 0 / (β.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
        C * Real.exp (-(δ * ‖q‖))

private theorem infInnerBound_mono {a d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (I : SlowChargeInner d r θ₀ α₀ room upper) (β : ℕ) (p δ C δ' C' : ℝ)
    (h : infInnerBound I β p δ C) (_hδ' : 0 < δ') (hδδ : δ' ≤ δ) (hC : 0 ≤ C) (hCC : C ≤ C') :
    infInnerBound I β p δ' C' := by
  intro q w hq hw J hJlo hJhi
  have h1 := h q w hq hw J hJlo hJhi
  have h2 : Real.exp (-(δ * ‖q‖)) ≤ Real.exp (-(δ' * ‖q‖)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hδδ (norm_nonneg q)
    linarith
  have h3 : C * Real.exp (-(δ * ‖q‖)) ≤ C' * Real.exp (-(δ' * ‖q‖)) :=
    calc C * Real.exp (-(δ * ‖q‖)) ≤ C * Real.exp (-(δ' * ‖q‖)) :=
          mul_le_mul_of_nonneg_left h2 hC
      _ ≤ C' * Real.exp (-(δ' * ‖q‖)) := mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le
  exact h1.trans h3

/-- The infinite coefficients of the exponentiated inner factor, for a positive formal radius. -/
private theorem expInner_infinite_formal_pos {a d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (I : SlowChargeInner d r θ₀ α₀ room upper) (c : ℂ)
    (hR : 0 < I.formalRadius) :
    ∀ α : ℕ, ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖expSeq c (fun β => I.innerInfinite β q w) α -
              ∑ k ∈ Finset.range J,
                (iteratedDeriv α (fun z => expSeq c (fun l => I.innerFormal l z w) k) 0 /
                  (α.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
            constant * Real.exp (-(decay * ‖q‖)) := by
  intro α
  obtain ⟨P0, hP0, hP0'⟩ := exists_family_bound (infInnerBound I) (infInnerBound_mono I)
    I.infinite_formal (α + 1)
  choose CB hCB using I.innerInfinite_bound
  set g : ℝ := I.gevrey with hg_def
  have hg1 : (1 : ℝ) ≤ g := I.one_le_gevrey
  have hg0 : (0 : ℝ) < g := by linarith
  set N : ℕ := ⌈2 * ‖c‖ * g⌉₊ with hN_def
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  set ρ0 : ℝ := min 1 (I.formalRadius / 2) with hρ0_def
  have hρ0pos : 0 < ρ0 := lt_min one_pos (half_pos hR)
  have hρ0le1 : ρ0 ≤ 1 := min_le_left _ _
  have hρ0lt : ρ0 < I.formalRadius := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR)
  set K : ℝ := 1 / ρ0 ^ α with hK_def
  have hKpos : 0 < K := one_div_pos.mpr (pow_pos hρ0pos α)
  have hK1 : 1 ≤ K := by
    have h1 : ρ0 ^ α ≤ 1 := pow_le_one₀ hρ0pos.le hρ0le1
    rw [hK_def, le_div_iff₀ (pow_pos hρ0pos α)]
    linarith
  have hKg1 : 1 ≤ K * g := by nlinarith
  have hKβ : ∀ β : ℕ, β ≤ α → 1 / ρ0 ^ β ≤ K := fun β hβ =>
    one_div_le_one_div_of_le (pow_pos hρ0pos α) (pow_le_pow_of_le_one hρ0pos.le hρ0le1 hβ)
  refine ⟨min P0 (min (1 / (4 * g * 2 ^ N)) (1 / (2 * (K * g)))),
    lt_min hP0 (lt_min (one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hg0) h2N))
      (one_div_pos.mpr (mul_pos two_pos (mul_pos hKpos hg0)))), fun p hp hpp => ?_⟩
  have hpP0 : p ≤ P0 := hpp.trans (min_le_left _ _)
  have hp1 : p ≤ 1 / (4 * g * 2 ^ N) := hpp.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hp2 : p ≤ 1 / (2 * (K * g)) := hpp.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δ, Cinf, hδ, hCinf, hQ⟩ := hP0' p hp hpP0
  have htail : (2 : ℝ) ^ N * (2 * g * p) ≤ 1 / 2 := by
    have h := (le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hg0) h2N)).mp hp1
    calc (2 : ℝ) ^ N * (2 * g * p) = (p * (4 * g * 2 ^ N)) / 2 := by ring
      _ ≤ 1 / 2 := by linarith
  have hKgp : K * g * p ≤ 1 / 2 := by
    have h := (le_div_iff₀ (mul_pos two_pos (mul_pos hKpos hg0))).mp hp2
    calc K * g * p = (p * (2 * (K * g))) / 2 := by ring
      _ ≤ 1 / 2 := by linarith
  set Sabs : ℝ := ∑ l ∈ Finset.range (α + 1), |CB l| with hSabs_def
  set B : ℝ := ‖c‖ * ∑ l ∈ Finset.range (α + 1), (|CB l| + 2 * (K * g)) with hB_def
  set Cc : ℝ := 2 * Real.exp B * ‖c‖ * ((α : ℝ) + 1) * Cinf with hCc_def
  set Cτ0 : ℝ := Real.exp (‖c‖ * g) * 2 ^ (N + 1) * K with hCτ0_def
  have hCc_nonneg : 0 ≤ Cc := by
    rw [hCc_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (Real.exp_pos _).le)
      (norm_nonneg c)) (by positivity)) hCinf.le
  have hCτ0_nonneg : 0 ≤ Cτ0 := by
    rw [hCτ0_def]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) hKpos.le
  set Cons : ℝ := Cc + Cτ0 + Real.exp (‖c‖ * Sabs) with hCons_def
  have hconst : 0 < Cons := by
    have := Real.exp_pos (‖c‖ * Sabs)
    rw [hCons_def]
    linarith
  set decay : ℝ := min δ (p * Real.log 2 / 2) with hdecay_def
  have hdecay : 0 < decay := lt_min hδ (div_pos (mul_pos hp (Real.log_pos one_lt_two)) two_pos)
  refine ⟨decay, Cons, hdecay, hconst, fun q w hq hw J hJlo hJhi => ?_⟩
  rcases Nat.eq_zero_or_pos J with rfl | hJpos
  · -- `J = 0` forces `q = 0`
    have hq0' : ‖q‖ ≤ 0 := by
      by_contra hcon
      push_neg at hcon
      have h1 := mul_pos hp hcon
      simp only [Nat.cast_zero, mul_zero] at hJlo
      linarith
    have hq0 : ‖q‖ = 0 := le_antisymm hq0' (norm_nonneg q)
    rw [Finset.range_zero, Finset.sum_empty, sub_zero, hq0, mul_zero, neg_zero, Real.exp_zero,
      mul_one]
    have hM : ‖c‖ * ∑ l ∈ Finset.range (α + 1), ‖(fun β => I.innerInfinite β q w) l‖ ≤
        ‖c‖ * Sabs := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _ => ?_)) (norm_nonneg _)
      exact (hCB l q w hq hw).trans (le_abs_self _)
    have hE := norm_expSeq_le c (fun β => I.innerInfinite β q w) α _ hM
    have hexp : Real.exp (‖c‖ * Sabs) ≤ Cons := by
      have h1 : 0 ≤ Cc + Cτ0 := add_nonneg hCc_nonneg hCτ0_nonneg
      rw [hCons_def]
      linarith
    exact hE.trans hexp
  · obtain ⟨M, rfl⟩ : ∃ M, J = M + 1 := ⟨J - 1, by omega⟩
    have hJhi' : ((M : ℝ) + 1) ≤ p * ‖q‖ := by exact_mod_cast hJhi
    have hJlo' : p * ‖q‖ ≤ 2 * ((M : ℝ) + 1) := by exact_mod_cast hJlo
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hqpos : 0 < ‖q‖ := by
      by_contra hneg
      push_neg at hneg
      nlinarith [norm_nonneg q]
    set t : ℂ := q⁻¹ with ht_def
    have hxq : ‖t‖ * ‖q‖ = 1 := by
      rw [ht_def, norm_inv, inv_mul_cancel₀ (ne_of_gt hqpos)]
    have hMt : ((M : ℝ) + 1) * ‖t‖ ≤ p := by
      calc ((M : ℝ) + 1) * ‖t‖ ≤ p * ‖q‖ * ‖t‖ := mul_le_mul_of_nonneg_right hJhi' (norm_nonneg _)
        _ = p := by rw [mul_assoc, mul_comm ‖q‖ ‖t‖, hxq, mul_one]
    have hF : ∀ l : ℕ, AnalyticOnNhd ℂ (fun z => I.innerFormal l z w)
        (Metric.ball 0 I.formalRadius) := by
      intro l
      have h := I.innerFormal_analytic l
      exact h.comp (f := fun z : ℂ => (z, w)) (by fun_prop) (fun z hz => ⟨hz, hw⟩)
    have hEa : ∀ k : ℕ, AnalyticOnNhd ℂ (fun z => expSeq c (fun l => I.innerFormal l z w) k)
        (Metric.ball 0 I.formalRadius) := fun k =>
      expSeq_analyticOnNhd (U := Metric.ball 0 I.formalRadius) (c := c)
        (b := fun l z => I.innerFormal l z w) (fun l => hF l) k
    have h0U : (0 : ℂ) ∈ Metric.ball (0 : ℂ) I.formalRadius := Metric.mem_ball_self hR
    have hcd : ∀ (h : ℂ → ℂ) (n : ℕ), AnalyticOnNhd ℂ h (Metric.ball 0 I.formalRadius) →
        ContDiffAt ℂ n h 0 := fun h n hh => (hh 0 h0U).contDiffAt
    have hSa : AnalyticOnNhd ℂ (fun z => ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * t ^ l)
        (Metric.ball 0 I.formalRadius) := fun z hz =>
      Finset.analyticAt_fun_sum _ (fun l _ => ((hF l) z hz).mul analyticAt_const)
    have hΨa : AnalyticOnNhd ℂ (fun z => ∑ k ∈ Finset.range (M + 1),
        expSeq c (fun l => I.innerFormal l z w) k * t ^ k) (Metric.ball 0 I.formalRadius) :=
      fun z hz => Finset.analyticAt_fun_sum _ (fun k _ => ((hEa k) z hz).mul analyticAt_const)
    have hexpa : AnalyticOnNhd ℂ (fun z => Complex.exp
        (c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * t ^ l))
        (Metric.ball 0 I.formalRadius) := (analyticOnNhd_const.mul hSa).cexp
    -- Taylor coefficients of the sum `S` and of `Ψ`
    obtain ⟨s, hs⟩ : ∃ s : ℕ → ℂ, ∀ β, s β = ∑ k ∈ Finset.range (M + 1),
        (iteratedDeriv β (fun z => I.innerFormal k z w) 0 / (β.factorial : ℂ)) * t ^ k :=
      ⟨_, fun β => rfl⟩
    have hTS : ∀ β : ℕ, iteratedDeriv β
        (fun z => ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * t ^ l) 0 / (β.factorial : ℂ) =
        s β := by
      intro β
      have h : iteratedDeriv β (fun z => ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * t ^ l) 0 =
          ∑ l ∈ Finset.range (M + 1), iteratedDeriv β (fun z => I.innerFormal l z w) 0 * t ^ l :=
        iteratedDeriv_sum_mul_const (Finset.range (M + 1)) (fun l z => I.innerFormal l z w)
          (fun l => t ^ l) β 0 (fun l _ => hcd _ β (hF l))
      rw [h, Finset.sum_div, hs β]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have hTΨ : iteratedDeriv α
        (fun z => ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * t ^ k) 0 /
          (α.factorial : ℂ) =
        ∑ k ∈ Finset.range (M + 1), (iteratedDeriv α
          (fun z => expSeq c (fun l => I.innerFormal l z w) k) 0 / (α.factorial : ℂ)) * t ^ k := by
      have h : iteratedDeriv α
          (fun z => ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * t ^ k) 0 =
          ∑ k ∈ Finset.range (M + 1), iteratedDeriv α
            (fun z => expSeq c (fun l => I.innerFormal l z w) k) 0 * t ^ k :=
        iteratedDeriv_sum_mul_const (Finset.range (M + 1))
          (fun k z => expSeq c (fun l => I.innerFormal l z w) k) (fun k => t ^ k) α 0
          (fun k _ => hcd _ α (hEa k))
      rw [h, Finset.sum_div]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have hJet : iteratedDeriv α
        (fun z => Complex.exp (c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * t ^ l)) 0 /
          (α.factorial : ℂ) = expSeq c s α := by
      have h := iteratedDeriv_exp_mul_eq hR hSa c α
      rw [h, mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero α)]
      congr 1
      funext β
      exact hTS β
    -- pointwise tail on the circle of radius `ρ0`
    have htail_pt : ∀ z : ℂ, ‖z‖ = ρ0 →
        ‖Complex.exp (c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * t ^ l) -
          ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * t ^ k‖ ≤
          Real.exp (‖c‖ * g) * 2 ^ (N + 1) * (1 / 2) ^ (M + 1) := by
      intro z hz
      have hzlt : ‖z‖ < I.formalRadius := hz ▸ hρ0lt
      obtain ⟨bJ, hbJ_def⟩ : ∃ bJ : ℕ → ℂ, bJ = fun l => if l < M + 1 then I.innerFormal l z w else 0 :=
        ⟨_, rfl⟩
      have hbJ_bd : ∀ l, ‖bJ l‖ ≤ g ^ (l + 1) * (l.factorial : ℝ) := by
        intro l
        rw [hbJ_def]
        dsimp only
        split_ifs
        · exact I.innerFormal_bound l z w hzlt hw
        · rw [norm_zero]
          exact mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
      have hbJ_zero : ∀ l, M + 1 ≤ l → bJ l = 0 := by
        intro l hl
        rw [hbJ_def]
        dsimp only
        rw [if_neg (show ¬ (l < M + 1) by omega)]
      have hsumJ : ∑ l ∈ Finset.range (M + 1), bJ l * t ^ l =
          ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * t ^ l :=
        Finset.sum_congr rfl (fun l hl => by
          rw [hbJ_def]
          dsimp only
          rw [if_pos (Finset.mem_range.mp hl)])
      have hcoef : ∀ k ∈ Finset.range (M + 1),
          expSeq c bJ k = expSeq c (fun l => I.innerFormal l z w) k := by
        intro k hk
        have hk' : k < M + 1 := Finset.mem_range.mp hk
        refine expSeq_congr_upto c _ _ k (fun l hl => ?_)
        rw [hbJ_def]
        dsimp only
        rw [if_pos (show l < M + 1 by omega)]
      have hsumE : ∑ k ∈ Finset.range (M + 1), expSeq c bJ k * t ^ k =
          ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * t ^ k :=
        Finset.sum_congr rfl (fun k hk => by rw [hcoef k hk])
      have hθ : (2 : ℝ) ^ N * (2 * g * ((M : ℝ) + 1) * ‖t‖) ≤ 1 / 2 := by
        have h1 : 2 * g * ((M : ℝ) + 1) * ‖t‖ = 2 * g * (((M : ℝ) + 1) * ‖t‖) := by ring
        have h2 : 2 * g * (((M : ℝ) + 1) * ‖t‖) ≤ 2 * g * p :=
          mul_le_mul_of_nonneg_left hMt (by linarith)
        calc (2 : ℝ) ^ N * (2 * g * ((M : ℝ) + 1) * ‖t‖)
            = (2 : ℝ) ^ N * (2 * g * ((M : ℝ) + 1) * ‖t‖) := rfl
          _ ≤ (2 : ℝ) ^ N * (2 * g * p) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left h2 h2N.le
          _ ≤ 1 / 2 := htail
      have htl := expSeq_tail_bound c bJ g hg1 M hbJ_bd hbJ_zero t hθ
      rw [hsumJ, hsumE] at htl
      exact htl
    -- Cauchy estimate on the circle for the difference of the two sides
    have hdiffΨ : DiffContOnCl ℂ (fun z => Complex.exp
        (c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * t ^ l) -
        ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * t ^ k)
        (Metric.ball 0 ρ0) :=
      DifferentiableOn.diffContOnCl_ball (U := Metric.ball 0 I.formalRadius)
        (hexpa.sub hΨa).differentiableOn (Metric.closedBall_subset_ball hρ0lt)
    have hcauchy := norm_iteratedDeriv_div_le (h := fun z => Complex.exp
        (c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * t ^ l) -
        ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * t ^ k) α hρ0pos
      hdiffΨ (fun z hz => htail_pt z (mem_sphere_zero_iff_norm.mp hz))
    have hT_diff : iteratedDeriv α (fun z => Complex.exp
        (c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * t ^ l) -
        ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * t ^ k) 0 /
          (α.factorial : ℂ) =
        expSeq c s α - ∑ k ∈ Finset.range (M + 1), (iteratedDeriv α
          (fun z => expSeq c (fun l => I.innerFormal l z w) k) 0 / (α.factorial : ℂ)) * t ^ k := by
      have hA := hcd _ α hexpa
      have hB := hcd _ α hΨa
      have hsubI : iteratedDeriv α (fun z => Complex.exp
          (c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * t ^ l) -
          ∑ k ∈ Finset.range (M + 1), expSeq c (fun l => I.innerFormal l z w) k * t ^ k) 0 =
          iteratedDeriv α (fun z => Complex.exp
          (c * ∑ l ∈ Finset.range (M + 1), I.innerFormal l z w * t ^ l)) 0 -
          iteratedDeriv α (fun z => ∑ k ∈ Finset.range (M + 1),
          expSeq c (fun l => I.innerFormal l z w) k * t ^ k) 0 :=
        iteratedDeriv_sub hA hB
      rw [hsubI, sub_div, hJet, hTΨ]
    set D : ℂ := ∑ k ∈ Finset.range (M + 1), (iteratedDeriv α
      (fun z => expSeq c (fun l => I.innerFormal l z w) k) 0 / (α.factorial : ℂ)) * t ^ k with hD_def
    set E : ℂ := expSeq c (fun β => I.innerInfinite β q w) α with hE_def
    have hEsD : ‖expSeq c s α - D‖ ≤ Cτ0 * (1 / 2) ^ (M + 1) := by
      have h := hcauchy
      rw [hT_diff] at h
      calc ‖expSeq c s α - D‖ ≤ Real.exp (‖c‖ * g) * 2 ^ (N + 1) * (1 / 2) ^ (M + 1) / ρ0 ^ α := h
        _ = Cτ0 * (1 / 2) ^ (M + 1) := by rw [hCτ0_def, hK_def]; ring
    have hbs : ∀ l ∈ Finset.range (α + 1), ‖s l‖ ≤ 2 * (K * g) := by
      intro l hl
      have hlα : l < α + 1 := Finset.mem_range.mp hl
      have hb : ∀ k : ℕ, ‖iteratedDeriv l (fun z => I.innerFormal k z w) 0 / (l.factorial : ℂ)‖ ≤
          (K * g) ^ (k + 1) * (k.factorial : ℝ) := by
        intro k
        have hdiffk : DiffContOnCl ℂ (fun z => I.innerFormal k z w) (Metric.ball 0 ρ0) :=
          DifferentiableOn.diffContOnCl_ball (U := Metric.ball 0 I.formalRadius)
            (hF k).differentiableOn (Metric.closedBall_subset_ball hρ0lt)
        have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) ρ0,
            ‖I.innerFormal k z w‖ ≤ g ^ (k + 1) * (k.factorial : ℝ) := by
          intro z hz
          exact I.innerFormal_bound k z w (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hρ0lt) hw
        have h1 := norm_iteratedDeriv_div_le l hρ0pos hdiffk hsph
        have hgk : 0 ≤ g ^ (k + 1) := by positivity
        have hKk : K ≤ K ^ (k + 1) := le_self_pow₀ hK1 (Nat.succ_ne_zero k)
        calc _ ≤ g ^ (k + 1) * (k.factorial : ℝ) / ρ0 ^ l := h1
          _ = (g ^ (k + 1) * (k.factorial : ℝ)) * (1 / ρ0 ^ l) := by ring
          _ ≤ (g ^ (k + 1) * (k.factorial : ℝ)) * K :=
              mul_le_mul_of_nonneg_left (hKβ l (Nat.lt_succ_iff.mp hlα)) (by positivity)
          _ ≤ (K * g) ^ (k + 1) * (k.factorial : ℝ) := by
              have h3 : g ^ (k + 1) * K ≤ (K * g) ^ (k + 1) := by
                rw [mul_pow]
                calc g ^ (k + 1) * K = K * g ^ (k + 1) := mul_comm _ _
                  _ ≤ K ^ (k + 1) * g ^ (k + 1) := mul_le_mul_of_nonneg_right hKk hgk
              have h4 : (g ^ (k + 1) * (k.factorial : ℝ)) * K =
                  (g ^ (k + 1) * K) * (k.factorial : ℝ) := by ring
              rw [h4]
              exact mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
      rw [hs l]
      exact poly_partial_norm_le (fun k => iteratedDeriv l (fun z => I.innerFormal k z w) 0 /
        (l.factorial : ℂ)) (K * g) p hKg1 M t hb hMt hKgp
    have hM1 : ‖c‖ * ∑ l ∈ Finset.range (α + 1), ‖I.innerInfinite l q w‖ ≤ B := by
      rw [hB_def]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _ => ?_)) (norm_nonneg _)
      have h1 : ‖I.innerInfinite l q w‖ ≤ |CB l| := (hCB l q w hq hw).trans (le_abs_self _)
      have h2 : 0 ≤ 2 * (K * g) := by linarith
      linarith [abs_nonneg (CB l)]
    have hM2 : ‖c‖ * ∑ l ∈ Finset.range (α + 1), ‖s l‖ ≤ B := by
      rw [hB_def]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l hl => ?_)) (norm_nonneg _)
      have h1 := hbs l hl
      have h2 : 0 ≤ |CB l| := abs_nonneg _
      linarith
    have hStepA := norm_expSeq_sub_le c (fun β => I.innerInfinite β q w) s α B hM1 hM2
    have hX1 : Real.exp (-(δ * ‖q‖)) ≤ Real.exp (-(decay * ‖q‖)) :=
      Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg q)))
    have hfield_l : ∀ l ∈ Finset.range (α + 1),
        ‖I.innerInfinite l q w - s l‖ ≤ Cinf * Real.exp (-(decay * ‖q‖)) := by
      intro l hl
      have hlα : l < α + 1 := Finset.mem_range.mp hl
      have h := hQ l hlα q w hq hw (M + 1) hJlo hJhi
      rw [hs l]
      exact h.trans (mul_le_mul_of_nonneg_left hX1 hCinf.le)
    have hsumI : ∑ l ∈ Finset.range (α + 1), ‖I.innerInfinite l q w - s l‖ ≤
        ((α : ℝ) + 1) * (Cinf * Real.exp (-(decay * ‖q‖))) := by
      calc ∑ l ∈ Finset.range (α + 1), ‖I.innerInfinite l q w - s l‖
          ≤ ∑ l ∈ Finset.range (α + 1), Cinf * Real.exp (-(decay * ‖q‖)) :=
            Finset.sum_le_sum hfield_l
        _ = ((α : ℝ) + 1) * (Cinf * Real.exp (-(decay * ‖q‖))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
    have hEs : ‖E - expSeq c s α‖ ≤ Cc * Real.exp (-(decay * ‖q‖)) := by
      calc ‖E - expSeq c s α‖ ≤ 2 * Real.exp B * ‖c‖ *
            ∑ l ∈ Finset.range (α + 1), ‖I.innerInfinite l q w - s l‖ := hStepA
        _ ≤ 2 * Real.exp B * ‖c‖ * (((α : ℝ) + 1) * (Cinf * Real.exp (-(decay * ‖q‖)))) :=
          mul_le_mul_of_nonneg_left hsumI (by positivity)
        _ = Cc * Real.exp (-(decay * ‖q‖)) := by rw [hCc_def]; ring
    have hX2 : (1 / 2 : ℝ) ^ (M + 1) ≤ Real.exp (-(decay * ‖q‖)) := by
      have hhalf : Real.exp (-Real.log 2) = 1 / 2 := by
        rw [Real.exp_neg, Real.exp_log two_pos, one_div]
      rw [← hhalf, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hd1 : decay * ‖q‖ ≤ (p * Real.log 2 / 2) * ‖q‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg q)
      have hd2 : (p * Real.log 2 / 2) * ‖q‖ ≤ ((M : ℝ) + 1) * Real.log 2 := by
        have e : (p * Real.log 2 / 2) * ‖q‖ = (p * ‖q‖ / 2) * Real.log 2 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg one_le_two)
      have e2 : ((M + 1 : ℕ) : ℝ) * (-Real.log 2) = -(((M : ℝ) + 1) * Real.log 2) := by
        push_cast
        ring
      rw [e2]
      linarith
    have hEsD' : ‖expSeq c s α - D‖ ≤ Cτ0 * Real.exp (-(decay * ‖q‖)) :=
      hEsD.trans (mul_le_mul_of_nonneg_left hX2 hCτ0_nonneg)
    have hsplit : E - D = (E - expSeq c s α) + (expSeq c s α - D) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hX0 : 0 ≤ Real.exp (-(decay * ‖q‖)) := (Real.exp_pos _).le
    have hfin : Cc * Real.exp (-(decay * ‖q‖)) + Cτ0 * Real.exp (-(decay * ‖q‖)) ≤
        Cons * Real.exp (-(decay * ‖q‖)) := by
      have h5 : 0 ≤ Real.exp (‖c‖ * Sabs) * Real.exp (-(decay * ‖q‖)) :=
        mul_nonneg (Real.exp_pos _).le hX0
      rw [hCons_def, add_mul, add_mul]
      linarith
    linarith [hEs, hEsD', hfin]

/-- The exponential of a multiple of an actual inner quantity with an inner factor has an inner factor.
Proof sketch: `inner' := exp (c · inner)` (bounded by `exp (|c| g)`, analytic by composition); `inner_anchor` from
`‖e^a - e^b‖ ≤ e^{‖a‖ + ‖b‖} ‖a - b‖` (`Complex.norm_exp_sub_exp_le` or the mean value bound); `innerFormal' k :=` the coefficient of
`s^k` of `exp (c ∑_{l ≤ k} s^l innerFormal l)` (`iteratedDeriv k · 0 / k!`; Gevrey bound by Cauchy on `|s| = 1/(2 g (k+1))`,
`(k+1)^k ≤ e^{k+1} k!`); `inner_formal`: `exp (c inner) - exp (c S_J)` by the Lipschitz bound and `exp (c S_J) - ∑_{k<J}` by the
Cauchy tail of `s ↦ exp (c ∑_{l<J} s^l innerFormal l)` at `s = q⁻¹` (ratio `≤ 1/2` for `p` small); `innerInfinite' α :=` the
coefficient of `z^α` of `exp (c ∑_{β ≤ α} z^β innerInfinite β)`, with `inner_infinite` from the Lipschitz bound and the
Taylor tail of `exp ∘` polynomial on `‖z‖ < r`; `infinite_formal` as `inner_formal` with the `z`-coefficients; the link from
the Lipschitz bound with `‖f‖ ≤ g + C` at the actual arguments (`hargs`, `inner_bound`). As `SlowChargeOuter.exists_exp_link`
(OuterExp.lean). Source: `06-additive.tex:1079–1089,1162–1196`. -/
theorem SlowChargeInner.exists_exp_link {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (hr : 0 < r) (hθ₀ : 1 ≤ θ₀)
    (hargs : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → ∀ R : ℝ,
      R ≤ 4 * 2 * ‖Q‖ → chargeArguments d q Q ∈ Metric.ball 0 (2 * r) ∧
        ‖chargeArguments d q Q 0‖ ^ d * R < 128 * ‖q‖)
    {I : SlowChargeInner d r θ₀ α₀ room upper} {f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (h : SlowChargeInnerLink s₀ I f) (c : ℂ) :
    ∃ I' : SlowChargeInner d r θ₀ α₀ room upper,
      SlowChargeInnerLink s₀ I' (fun R q Q w => Complex.exp (c * f R q Q w)) := by
  obtain ⟨T, decay, constant, hdecay, hconst, hlink⟩ := h
  have hRI : 0 < I.formalRadius := by linarith [I.formalRadius_gt]
  refine ⟨{ inner := fun R q z w => Complex.exp (c * I.inner R q z w)
            innerFormal := fun k z w => expSeq c (fun l => I.innerFormal l z w) k
            innerInfinite := fun α q w => expSeq c (fun β => I.innerInfinite β q w) α
            formalRadius := I.formalRadius
            formalRadius_gt := I.formalRadius_gt
            gevrey := expGevrey c I.gevrey
            one_le_gevrey := (expGevrey_ge c I.one_le_gevrey).2
            inner_analytic := fun R => expInner_inner_analytic I c R
            inner_bound := fun R q z w hq hR hz hw hzR =>
              (expInner_inner_bound I c R q z w hq hR hz hw hzR).trans
                (expGevrey_ge c I.one_le_gevrey).1
            inner_anchor := expInner_inner_anchor I c
            innerFormal_analytic := fun k =>
              expSeq_analyticOnNhd (U := Metric.ball 0 I.formalRadius ×ˢ room) (c := c)
                (b := fun l p => I.innerFormal l p.1 p.2) (fun l => I.innerFormal_analytic l) k
            innerFormal_bound := expInner_innerFormal_bound I c
            inner_formal := expInner_inner_formal I c
            innerInfinite_analytic := fun α =>
              expSeq_analyticOnNhd (U := additiveInnerRoom θ₀ α₀ upper ×ˢ room) (c := c)
                (b := fun β p => I.innerInfinite β p.1 p.2) (fun β => I.innerInfinite_analytic β) α
            innerInfinite_bound := expInner_innerInfinite_bound I c
            inner_infinite := expInner_inner_infinite I c
            infinite_formal := expInner_infinite_formal_pos I c hRI }, ?_⟩
  unfold SlowChargeInnerLink
  have hgpos : 0 < Real.exp (‖c‖ * (I.gevrey + constant)) := Real.exp_pos _
  refine ⟨T, decay, 2 * Real.exp (‖c‖ * (I.gevrey + constant)) * (‖c‖ + 1) * constant,
    hdecay, ?_, ?_⟩
  · exact mul_pos (mul_pos (mul_pos two_pos hgpos) (by positivity)) hconst
  intro q Q hQ hT w hw R hR1 hR2 hqR
  obtain ⟨hball, hzR⟩ := hargs q Q hQ R hR2
  have hz : ‖chargeArguments d q Q 0‖ < 2 * r := by
    have h0 := norm_le_pi_norm (chargeArguments d q Q) 0
    have h1 := mem_ball_zero_iff.mp hball
    linarith
  have hq : q ∈ additiveInnerRoom θ₀ α₀ upper := ⟨hQ.1, hQ.2.2.2.1⟩
  have hfb : ‖f R q Q w - I.inner R q (chargeArguments d q Q 0) w‖ ≤
      constant * Real.exp (-(decay * ‖Q‖)) := hlink q Q hQ hT w hw R hR1 hR2 hqR
  have hexp1 : Real.exp (-(decay * ‖Q‖)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := norm_nonneg Q; nlinarith)
  have hexp0 : 0 < Real.exp (-(decay * ‖Q‖)) := Real.exp_pos _
  have hdf : ‖f R q Q w - I.inner R q (chargeArguments d q Q 0) w‖ ≤ constant :=
    hfb.trans (by nlinarith)
  have hb := I.inner_bound R q (chargeArguments d q Q 0) w hq hqR hz hw hzR
  have hf : ‖f R q Q w‖ ≤ I.gevrey + constant := by
    calc ‖f R q Q w‖ = ‖(f R q Q w - I.inner R q (chargeArguments d q Q 0) w) +
          I.inner R q (chargeArguments d q Q 0) w‖ := by rw [sub_add_cancel]
      _ ≤ ‖f R q Q w - I.inner R q (chargeArguments d q Q 0) w‖ +
          ‖I.inner R q (chargeArguments d q Q 0) w‖ := norm_add_le _ _
      _ ≤ constant + I.gevrey := add_le_add hdf hb
      _ = I.gevrey + constant := by ring
  have hMa : ‖c * f R q Q w‖ ≤ ‖c‖ * (I.gevrey + constant) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hf (norm_nonneg _)
  have hMb : ‖c * I.inner R q (chargeArguments d q Q 0) w‖ ≤ ‖c‖ * (I.gevrey + constant) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb.trans (by linarith)) (norm_nonneg _)
  have hL := norm_exp_sub_exp_le' hMa hMb
  have hdiff : ‖c * f R q Q w - c * I.inner R q (chargeArguments d q Q 0) w‖ ≤
      ‖c‖ * (constant * Real.exp (-(decay * ‖Q‖))) := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left hfb (norm_nonneg _)
  show ‖Complex.exp (c * f R q Q w) -
      Complex.exp (c * I.inner R q (chargeArguments d q Q 0) w)‖ ≤
    2 * Real.exp (‖c‖ * (I.gevrey + constant)) * (‖c‖ + 1) * constant *
      Real.exp (-(decay * ‖Q‖))
  calc _ ≤ 2 * Real.exp (‖c‖ * (I.gevrey + constant)) *
        ‖c * f R q Q w - c * I.inner R q (chargeArguments d q Q 0) w‖ := hL
    _ ≤ 2 * Real.exp (‖c‖ * (I.gevrey + constant)) *
        (‖c‖ * (constant * Real.exp (-(decay * ‖Q‖)))) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ ≤ 2 * Real.exp (‖c‖ * (I.gevrey + constant)) *
        ((‖c‖ + 1) * (constant * Real.exp (-(decay * ‖Q‖)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg hconst.le hexp0.le)) (by positivity)
    _ = 2 * Real.exp (‖c‖ * (I.gevrey + constant)) * (‖c‖ + 1) * constant *
        Real.exp (-(decay * ‖Q‖)) := by ring

end Hilbert16.AdditiveA
