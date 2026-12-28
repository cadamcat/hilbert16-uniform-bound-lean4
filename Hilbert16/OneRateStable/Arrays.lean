import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Complex.Basic
/-!
# Two-index coefficient arrays

Formal series in the slow variable `h` and the fiber variable `u` are kept as
arrays `F j m` (coefficient of `h ^ j u ^ m`). Products are finite Cauchy
products over both antidiagonals. Majorants are arrays in `ℝ≥0∞`; summing the
fiber index against a fixed radius turns two-index Cauchy products into
one-index Cauchy products.
-/

noncomputable section

namespace Hilbert16.OneRateStable

open Finset
open scoped ENNReal

section Semiring

variable {R : Type*} [CommSemiring R]

/-- Cauchy product of two-index arrays. -/
def conv2 (F G : ℕ → ℕ → R) (j m : ℕ) : R :=
  ∑ p ∈ antidiagonal j, ∑ q ∈ antidiagonal m, F p.1 q.1 * G p.2 q.2

/-- The unit two-index array. -/
def unit2 (j m : ℕ) : R := if j = 0 ∧ m = 0 then 1 else 0

/-- Powers of a two-index array under the Cauchy product. -/
def pow2 (F : ℕ → ℕ → R) : ℕ → ℕ → ℕ → R
  | 0 => unit2
  | r + 1 => conv2 F (pow2 F r)

/-- Cauchy product of one-index sequences. -/
def conv1 (a b : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, a p.1 * b p.2

/-- The unit sequence. -/
def unit1 (n : ℕ) : R := if n = 0 then 1 else 0

/-- Powers of a sequence under the Cauchy product. -/
def pow1 (a : ℕ → R) : ℕ → ℕ → R
  | 0 => unit1
  | r + 1 => conv1 a (pow1 a r)

@[simp] theorem pow2_zero (F : ℕ → ℕ → R) : pow2 F 0 = unit2 := rfl

@[simp] theorem pow2_succ (F : ℕ → ℕ → R) (r : ℕ) : pow2 F (r + 1) = conv2 F (pow2 F r) := rfl

@[simp] theorem pow1_zero (a : ℕ → R) : pow1 a 0 = unit1 := rfl

@[simp] theorem pow1_succ (a : ℕ → R) (r : ℕ) : pow1 a (r + 1) = conv1 a (pow1 a r) := rfl

theorem le_of_mem_antidiagonal {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ antidiagonal n) :
    p.1 ≤ n ∧ p.2 ≤ n := by
  rw [mem_antidiagonal] at hp
  omega

/-- A power coefficient depends only on the coefficients below it. -/
theorem pow2_congr {F G : ℕ → ℕ → R} {j m : ℕ}
    (h : ∀ a p, a ≤ j → p ≤ m → F a p = G a p) (r : ℕ) :
    pow2 F r j m = pow2 G r j m := by
  induction r generalizing j m with
  | zero => rfl
  | succ r ih =>
    simp only [pow2_succ, conv2]
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    obtain ⟨hp1, hp2⟩ := le_of_mem_antidiagonal hp
    obtain ⟨hq1, hq2⟩ := le_of_mem_antidiagonal hq
    rw [h _ _ hp1 hq1, ih (fun a b ha hb => h a b (ha.trans hp2) (hb.trans hq2))]

theorem conv2_fiber_zero (F G : ℕ → ℕ → R) (j : ℕ) :
    conv2 F G j 0 = ∑ p ∈ antidiagonal j, F p.1 0 * G p.2 0 := by
  simp [conv2]

theorem conv2_fiber_one (F G : ℕ → ℕ → R) (j : ℕ) :
    conv2 F G j 1 = ∑ p ∈ antidiagonal j, (F p.1 0 * G p.2 1 + F p.1 1 * G p.2 0) := by
  simp only [conv2]
  refine sum_congr rfl fun p _ => ?_
  rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.Nat.sum_antidiagonal_succ]
  simp

/-- The fiber-degree-zero column of a power is the power of the column. -/
theorem pow2_fiber_zero (F : ℕ → ℕ → R) (r j : ℕ) :
    pow2 F r j 0 = pow1 (fun a => F a 0) r j := by
  induction r generalizing j with
  | zero => simp [unit2, unit1]
  | succ r ih =>
    rw [pow2_succ, conv2_fiber_zero, pow1_succ, conv1]
    exact sum_congr rfl fun p _ => by rw [ih]

theorem sum_antidiagonal_fst_eq_zero (g : ℕ → R) (j : ℕ) :
    ∑ p ∈ antidiagonal j, (if p.1 = 0 then (1 : R) else 0) * g p.2 = g j := by
  rw [Finset.sum_eq_single (0, j)]
  · simp
  · intro p _ hp
    have h1 : p.1 ≠ 0 := by
      intro h0
      apply hp
      rw [mem_antidiagonal] at *
      ext <;> simp_all
    simp [h1]
  · intro h
    exact (h (by simp)).elim

/-- If the linear fiber column is the unit, the linear fiber coefficient of the
`(r+1)`-st power is `r+1` times the constant fiber coefficient of the `r`-th. -/
theorem pow2_fiber_one {F : ℕ → ℕ → R} (hF : ∀ a, F a 1 = if a = 0 then 1 else 0)
    (r j : ℕ) : pow2 F (r + 1) j 1 = ((r + 1 : ℕ) : R) * pow2 F r j 0 := by
  induction r generalizing j with
  | zero =>
    rw [pow2_succ, conv2_fiber_one]
    have := sum_antidiagonal_fst_eq_zero (fun b => (unit2 b 0 : R)) j
    simpa [unit2, hF] using this
  | succ r ih =>
    rw [pow2_succ, conv2_fiber_one, sum_add_distrib]
    simp only [hF]
    rw [sum_antidiagonal_fst_eq_zero (fun b => pow2 F (r + 1) b 0) j]
    have h1 : ∑ p ∈ antidiagonal j, F p.1 0 * pow2 F (r + 1) p.2 1 =
        ((r + 1 : ℕ) : R) * pow2 F (r + 1) j 0 := by
      conv_rhs => rw [pow2_succ, conv2_fiber_zero, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [ih]
      ring
    rw [h1]
    push_cast
    ring

/-- Coefficients of powers of sequences depend only on lower coefficients. -/
theorem pow1_congr {a b : ℕ → R} {n : ℕ} (h : ∀ k ≤ n, a k = b k) (r : ℕ) :
    pow1 a r n = pow1 b r n := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    simp only [pow1_succ, conv1]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := le_of_mem_antidiagonal hp
    rw [h _ hp1, ih (fun k hk => h k (hk.trans hp2))]

end Semiring

section Majorant

/-- The norm of a double finite sum. -/
theorem norm_sum_sum_le {ι κ : Type*} (s : Finset ι) (t : ι → Finset κ) (f : ι → κ → ℂ) :
    ‖∑ i ∈ s, ∑ k ∈ t i, f i k‖ ≤ ∑ i ∈ s, ∑ k ∈ t i, ‖f i k‖ :=
  (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)

/-- Weighted majorants of arrays pass to their powers: the slow order carries
the weight `w ^ j`. -/
theorem ofReal_norm_pow2_le {F : ℕ → ℕ → ℂ} {G : ℕ → ℕ → ℝ≥0∞} {w : ℝ} (hw : 0 ≤ w)
    (hFG : ∀ a p, ENNReal.ofReal (‖F a p‖ * w ^ a) ≤ G a p) (r j m : ℕ) :
    ENNReal.ofReal (‖pow2 F r j m‖ * w ^ j) ≤ pow2 G r j m := by
  induction r generalizing j m with
  | zero =>
    simp only [pow2_zero, unit2]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp
  | succ r ih =>
    simp only [pow2_succ, conv2]
    have hreal : ‖∑ p ∈ antidiagonal j, ∑ q ∈ antidiagonal m, F p.1 q.1 * pow2 F r p.2 q.2‖ *
        w ^ j ≤ ∑ p ∈ antidiagonal j, ∑ q ∈ antidiagonal m,
          (‖F p.1 q.1‖ * w ^ p.1) * (‖pow2 F r p.2 q.2‖ * w ^ p.2) := by
      calc _ ≤ (∑ p ∈ antidiagonal j, ∑ q ∈ antidiagonal m,
              ‖F p.1 q.1 * pow2 F r p.2 q.2‖) * w ^ j :=
            mul_le_mul_of_nonneg_right (norm_sum_sum_le _ _ _) (pow_nonneg hw _)
        _ = _ := by
          rw [sum_mul]
          refine sum_congr rfl fun p hp => ?_
          rw [sum_mul]
          refine sum_congr rfl fun q _ => ?_
          rw [mem_antidiagonal] at hp
          rw [norm_mul, ← hp, pow_add]
          ring
    calc _ ≤ ENNReal.ofReal (∑ p ∈ antidiagonal j, ∑ q ∈ antidiagonal m,
          (‖F p.1 q.1‖ * w ^ p.1) * (‖pow2 F r p.2 q.2‖ * w ^ p.2)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ∑ p ∈ antidiagonal j, ∑ q ∈ antidiagonal m,
          ENNReal.ofReal (‖F p.1 q.1‖ * w ^ p.1) *
            ENNReal.ofReal (‖pow2 F r p.2 q.2‖ * w ^ p.2) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => by positivity)]
          refine sum_congr rfl fun p _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
          refine sum_congr rfl fun q _ => ?_
          rw [ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          gcongr with p _ q _
          · exact hFG _ _
          · exact ih _ _

/-- The Cauchy product formula in `ℝ≥0∞`. -/
theorem ennreal_tsum_mul_tsum_antidiagonal (f g : ℕ → ℝ≥0∞) :
    (∑' n, f n) * (∑' n, g n) = ∑' n, ∑ kl ∈ antidiagonal n, f kl.1 * g kl.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod (f := fun a b => f a * g b)]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq]
  rw [ENNReal.tsum_sigma']
  congr 1
  funext n
  exact Finset.tsum_subtype (antidiagonal n) (fun kl => f kl.1 * g kl.2)

/-- Evaluation of the fiber index of a majorant array at a radius. -/
def fiberEval (t : ℝ≥0∞) (G : ℕ → ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := ∑' m, G n m * t ^ m

/-- Fiber evaluation turns two-index Cauchy products into one-index ones. -/
theorem fiberEval_conv2 (t : ℝ≥0∞) (F G : ℕ → ℕ → ℝ≥0∞) (n : ℕ) :
    fiberEval t (conv2 F G) n = conv1 (fiberEval t F) (fiberEval t G) n := by
  simp only [fiberEval, conv2, conv1]
  have hsplit : (fun m => (∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal m,
      F p.1 q.1 * G p.2 q.2) * t ^ m) = fun m => ∑ p ∈ antidiagonal n,
        ∑ q ∈ antidiagonal m, (F p.1 q.1 * t ^ q.1) * (G p.2 q.2 * t ^ q.2) := by
    funext m
    rw [sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_antidiagonal] at hq
    rw [← hq, pow_add]
    ring
  rw [hsplit, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine sum_congr rfl fun p _ => ?_
  rw [ennreal_tsum_mul_tsum_antidiagonal]

theorem fiberEval_unit2 (t : ℝ≥0∞) (n : ℕ) :
    fiberEval t (unit2 : ℕ → ℕ → ℝ≥0∞) n = unit1 n := by
  simp only [fiberEval, unit2, unit1]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm
    simp [hm]

/-- Fiber evaluation of a power is the power of the fiber evaluation. -/
theorem fiberEval_pow2 (t : ℝ≥0∞) (F : ℕ → ℕ → ℝ≥0∞) (r n : ℕ) :
    fiberEval t (pow2 F r) n = pow1 (fiberEval t F) r n := by
  induction r generalizing n with
  | zero => exact fiberEval_unit2 t n
  | succ r ih =>
    rw [pow2_succ, fiberEval_conv2, pow1_succ]
    have : fiberEval t (pow2 F r) = pow1 (fiberEval t F) r := funext ih
    rw [this]

/-- Powers are monotone in the coefficients below the requested index. -/
theorem pow1_mono {a b : ℕ → ℝ≥0∞} {n : ℕ} (h : ∀ k ≤ n, a k ≤ b k) (r : ℕ) :
    pow1 a r n ≤ pow1 b r n := by
  induction r generalizing n with
  | zero => exact le_rfl
  | succ r ih =>
    simp only [pow1_succ, conv1]
    gcongr with p hp
    · exact h _ (le_of_mem_antidiagonal hp).1
    · exact ih (fun k hk => h k (hk.trans (le_of_mem_antidiagonal hp).2))

theorem pow1_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (r n : ℕ) : 0 ≤ pow1 a r n := by
  induction r generalizing n with
  | zero =>
    simp only [pow1_zero, unit1]
    split_ifs <;> norm_num
  | succ r ih =>
    simp only [pow1_succ, conv1]
    exact sum_nonneg fun p _ => mul_nonneg (ha _) (ih _)

/-- Powers commute with `ENNReal.ofReal` on nonnegative sequences. -/
theorem pow1_ofReal {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (r n : ℕ) :
    pow1 (fun k => ENNReal.ofReal (a k)) r n = ENNReal.ofReal (pow1 a r n) := by
  induction r generalizing n with
  | zero =>
    simp only [pow1_zero, unit1]
    split_ifs <;> simp
  | succ r ih =>
    simp only [pow1_succ, conv1]
    rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (ha _) (pow1_nonneg ha _ _))]
    refine sum_congr rfl fun p _ => ?_
    rw [ih, ENNReal.ofReal_mul (ha _)]

end Majorant

end Hilbert16.OneRateStable
