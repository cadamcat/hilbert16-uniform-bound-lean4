import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
/-!
# Pointwise bounds for iterated derivatives

Leibniz-type bounds for iterated derivatives of `exp ∘ H` and `H⁻¹` at one
point, in terms of the derivatives of `H` at that point; the transfer of
derivatives of holomorphic functions to horizontal and vertical real lines;
a second-order Taylor bound along a real segment; and connectedness of the
vertical regions `{s < Re z, |Im z| < w (Re z)}`.
-/

noncomputable section

namespace Hilbert16.FlagPaths

open Set Filter
open Hilbert16.Blueprint
open scoped Topology

section Leibniz

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- Leibniz bound for the exponential: if the derivatives of orders `1..n`
of `H` at `x` are bounded by `M`, then the `n`-th derivative of `exp ∘ H` at
`x` is bounded by `|exp (H x)| n! 4^n (1 + M)^n`. -/
theorem norm_iteratedDeriv_cexp_le {H : 𝕜 → ℂ} {U : Set 𝕜} (hU : IsOpen U)
    (hH : ∀ n : ℕ, ContDiffOn 𝕜 n H U) {x : 𝕜} (hx : x ∈ U) (n : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t, 1 ≤ t → t ≤ n → ‖iteratedDeriv t H x‖ ≤ M) :
    ‖iteratedDeriv n (fun y => Complex.exp (H y)) x‖ ≤
      ‖Complex.exp (H x)‖ * ((n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n) := by
  let E : 𝕜 → ℂ := fun y => Complex.exp (H y)
  have hmain : ∀ k : ℕ,
      (∀ t, 1 ≤ t → t ≤ k → ‖iteratedDeriv t H x‖ ≤ M) →
      ‖iteratedDeriv k E x‖ ≤
        ‖Complex.exp (H x)‖ * ((k.factorial : ℝ) * 4 ^ k * (1 + M) ^ k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hkM
        cases k with
        | zero =>
            simp [E, iteratedDeriv_zero]
        | succ n =>
            have hEon : ContDiffOn 𝕜 n E U := (hH n).cexp
            have hDon : ContDiffOn 𝕜 n (deriv H) U :=
              (hH (n + 1)).deriv_of_isOpen (m := n) hU (by simp)
            have hEAt : ContDiffAt 𝕜 n E x :=
              (hEon x hx).contDiffAt (hU.mem_nhds hx)
            have hDAt : ContDiffAt 𝕜 n (deriv H) x :=
              (hDon x hx).contDiffAt (hU.mem_nhds hx)
            have hderivE : deriv E =ᶠ[𝓝 x] (fun y => E y * deriv H y) := by
              filter_upwards [hU.mem_nhds hx] with y hy
              have hHy : DifferentiableAt 𝕜 H y :=
                ((hH 1 y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
              simpa [E] using hHy.hasDerivAt.cexp.deriv
            have hrec : iteratedDeriv (n + 1) E x =
                ∑ i ∈ Finset.range (n + 1),
                  (n.choose i : ℂ) * iteratedDeriv i E x *
                    iteratedDeriv (n - i) (deriv H) x := by
              calc
                iteratedDeriv (n + 1) E x = iteratedDeriv n (deriv E) x := by
                  rw [iteratedDeriv_succ']
                _ = iteratedDeriv n (fun y => E y * deriv H y) x :=
                  hderivE.iteratedDeriv_eq n
                _ = ∑ i ∈ Finset.range (n + 1),
                    (n.choose i : ℂ) * iteratedDeriv i E x *
                      iteratedDeriv (n - i) (deriv H) x := by
                  change iteratedDeriv n (E * deriv H) x = _
                  rw [iteratedDeriv_mul hEAt hDAt]
            have hcoeff (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
                (n.choose i : ℝ) * (i.factorial : ℝ) ≤ (n.factorial : ℝ) := by
              have hi_le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
              have hnat : n.choose i * i.factorial ≤ n.factorial := by
                have hfac : 1 ≤ (n - i).factorial :=
                  Nat.succ_le_iff.mpr (Nat.factorial_pos _)
                calc
                  n.choose i * i.factorial = (n.choose i * i.factorial) * 1 := by simp
                  _ ≤ (n.choose i * i.factorial) * (n - i).factorial :=
                    Nat.mul_le_mul_left _ hfac
                  _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hi_le
              exact_mod_cast hnat
            have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
                (n.choose i : ℝ) * ‖iteratedDeriv i E x‖ *
                    ‖iteratedDeriv (n - i) (deriv H) x‖ ≤
                  (‖Complex.exp (H x)‖ * M) *
                    ((n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n) := by
              have hi_le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
              have hEi := ih i (by omega) (by
                intro t ht1 hti
                exact hkM t ht1 (by omega))
              have hDi : ‖iteratedDeriv (n - i) (deriv H) x‖ ≤ M := by
                calc
                  ‖iteratedDeriv (n - i) (deriv H) x‖ =
                      ‖iteratedDeriv (n - i + 1) H x‖ := by
                        rw [← iteratedDeriv_succ']
                  _ ≤ M := hkM (n - i + 1) (by omega) (by omega)
              have hcoeffPow :
                  (n.choose i : ℝ) * (i.factorial : ℝ) * 4 ^ i * (1 + M) ^ i ≤
                    (n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n := by
                have hi4 : (4 : ℝ) ^ i ≤ 4 ^ n :=
                  pow_le_pow_right₀ (by norm_num) hi_le
                have hiM : (1 + M) ^ i ≤ (1 + M) ^ n := by
                  have hbase : 1 ≤ (1 + M : ℝ) := by linarith
                  exact pow_le_pow_right₀ hbase hi_le
                calc
                  (n.choose i : ℝ) * (i.factorial : ℝ) * 4 ^ i * (1 + M) ^ i =
                      ((n.choose i : ℝ) * (i.factorial : ℝ) * 4 ^ i) * (1 + M) ^ i := by ring
                  _ ≤ ((n.factorial : ℝ) * 4 ^ i) * (1 + M) ^ i := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    exact mul_le_mul_of_nonneg_right (hcoeff i hi) (by positivity)
                  _ ≤ ((n.factorial : ℝ) * 4 ^ n) * (1 + M) ^ n := by
                    have hA : (n.factorial : ℝ) * 4 ^ i ≤
                        (n.factorial : ℝ) * 4 ^ n :=
                      mul_le_mul_of_nonneg_left hi4 (by positivity)
                    exact mul_le_mul hA hiM (by positivity) (by positivity)
              calc
                (n.choose i : ℝ) * ‖iteratedDeriv i E x‖ *
                    ‖iteratedDeriv (n - i) (deriv H) x‖ ≤
                    (n.choose i : ℝ) * ‖iteratedDeriv i E x‖ * M := by
                      exact mul_le_mul_of_nonneg_left hDi
                        (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
                _ ≤ (n.choose i : ℝ) *
                    (‖Complex.exp (H x)‖ *
                      ((i.factorial : ℝ) * 4 ^ i * (1 + M) ^ i)) * M := by
                      apply mul_le_mul_of_nonneg_right _ hM0
                      exact mul_le_mul_of_nonneg_left hEi (Nat.cast_nonneg _)
                _ = (‖Complex.exp (H x)‖ * M) *
                    ((n.choose i : ℝ) * (i.factorial : ℝ) * 4 ^ i * (1 + M) ^ i) := by ring
                _ ≤ (‖Complex.exp (H x)‖ * M) *
                    ((n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n) :=
                      mul_le_mul_of_nonneg_left hcoeffPow
                        (mul_nonneg (norm_nonneg _) hM0)
            have hsum : ‖iteratedDeriv (n + 1) E x‖ ≤
                ((n + 1 : ℝ) * (‖Complex.exp (H x)‖ * M)) *
                  ((n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n) := by
              rw [hrec]
              calc
                ‖∑ i ∈ Finset.range (n + 1),
                    (n.choose i : ℂ) * iteratedDeriv i E x *
                      iteratedDeriv (n - i) (deriv H) x‖ ≤
                    ∑ i ∈ Finset.range (n + 1),
                      (n.choose i : ℝ) * ‖iteratedDeriv i E x‖ *
                        ‖iteratedDeriv (n - i) (deriv H) x‖ := by
                  calc
                    ‖∑ i ∈ Finset.range (n + 1),
                        (n.choose i : ℂ) * iteratedDeriv i E x *
                          iteratedDeriv (n - i) (deriv H) x‖ ≤
                        ∑ i ∈ Finset.range (n + 1),
                          ‖(n.choose i : ℂ) * iteratedDeriv i E x *
                            iteratedDeriv (n - i) (deriv H) x‖ := norm_sum_le _ _
                    _ ≤ ∑ i ∈ Finset.range (n + 1),
                          (n.choose i : ℝ) * ‖iteratedDeriv i E x‖ *
                            ‖iteratedDeriv (n - i) (deriv H) x‖ := by
                      apply Finset.sum_le_sum
                      intro i hi
                      simp only [norm_mul, Complex.norm_natCast]
                      exact le_rfl
                _ ≤ ∑ i ∈ Finset.range (n + 1),
                      (‖Complex.exp (H x)‖ * M) *
                        ((n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n) := by
                  apply Finset.sum_le_sum
                  intro i hi
                  exact hterm i hi
                _ = ((n + 1 : ℝ) * (‖Complex.exp (H x)‖ * M)) *
                      ((n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n) := by
                  simp [Finset.card_range]
                  ring
            have hMfac : M ≤ 4 * (1 + M) := by nlinarith [hM0]
            have hconst : 0 ≤ (n + 1 : ℝ) * (n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n := by
              positivity
            have hfinal :
                ((n + 1 : ℝ) * (‖Complex.exp (H x)‖ * M)) *
                    ((n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n) ≤
                  ‖Complex.exp (H x)‖ *
                    (((n + 1).factorial : ℝ) * 4 ^ (n + 1) * (1 + M) ^ (n + 1)) := by
              calc
                ((n + 1 : ℝ) * (‖Complex.exp (H x)‖ * M)) *
                    ((n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n) =
                    (‖Complex.exp (H x)‖ * M) *
                      ((n + 1 : ℝ) * (n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n) := by ring
                _ ≤ (‖Complex.exp (H x)‖ * (4 * (1 + M))) *
                      ((n + 1 : ℝ) * (n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hMfac (norm_nonneg _)) hconst
                _ = ‖Complex.exp (H x)‖ *
                      (((n + 1).factorial : ℝ) * 4 ^ (n + 1) * (1 + M) ^ (n + 1)) := by
                    rw [Nat.factorial_succ, pow_succ, pow_succ]
                    push_cast
                    ring
            exact le_trans hsum hfinal
  simpa [E] using hmain n hM

/-- Leibniz bound for the inverse: if `|H^{(t)}(x)| ≤ M |H x|` for `1 ≤ t ≤ n`
and `H` does not vanish on `U`, then
`|(H⁻¹)^{(n)}(x)| ≤ |H x|⁻¹ n! 4^n (1 + M)^n`. -/
theorem norm_iteratedDeriv_inv_le {H : 𝕜 → ℂ} {U : Set 𝕜} (hU : IsOpen U)
    (hH : ∀ n : ℕ, ContDiffOn 𝕜 n H U) (hne : ∀ y ∈ U, H y ≠ 0) {x : 𝕜} (hx : x ∈ U)
    (n : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t, 1 ≤ t → t ≤ n → ‖iteratedDeriv t H x‖ ≤ M * ‖H x‖) :
    ‖iteratedDeriv n (fun y => (H y)⁻¹) x‖ ≤
      ‖H x‖⁻¹ * ((n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n) := by
  let J : 𝕜 → ℂ := fun y => (H y)⁻¹
  have hJ : ∀ k : ℕ, ContDiffOn 𝕜 k J U := by
    intro k
    exact (hH k).inv hne
  have hmain : ∀ k : ℕ, k ≤ n →
      ‖iteratedDeriv k J x‖ ≤
        ‖H x‖⁻¹ * ((k.factorial : ℝ) * 4 ^ k * (1 + M) ^ k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        cases k with
        | zero =>
            simp [J, iteratedDeriv_zero, norm_inv]
        | succ m =>
            have hq : 0 < ‖H x‖ := norm_pos_iff.mpr (hne x hx)
            have hqinv : ‖H x‖ * ‖H x‖⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hq)
            have hHm : ContDiffAt 𝕜 (m + 1) H x :=
              (hH (m + 1) x hx).contDiffAt (hU.mem_nhds hx)
            have hJm : ContDiffAt 𝕜 (m + 1) J x :=
              (hJ (m + 1) x hx).contDiffAt (hU.mem_nhds hx)
            have hprodEq : (fun y => H y * J y) =ᶠ[𝓝 x] (fun _ : 𝕜 => (1 : ℂ)) := by
              filter_upwards [hU.mem_nhds hx] with y hy
              simp [J, hne y hy]
            have hprod : iteratedDeriv (m + 1) (fun y => H y * J y) x = 0 := by
              calc
                iteratedDeriv (m + 1) (fun y => H y * J y) x =
                    iteratedDeriv (m + 1) (fun _ : 𝕜 => (1 : ℂ)) x :=
                      hprodEq.iteratedDeriv_eq (m + 1)
                _ = 0 := by simp [iteratedDeriv_const]
            have hprodLeibniz : iteratedDeriv (m + 1) (fun y => H y * J y) x =
                ∑ i ∈ Finset.range (m + 2),
                  ((m + 1).choose i : ℂ) * iteratedDeriv i H x *
                    iteratedDeriv (m + 1 - i) J x := by
              change iteratedDeriv (m + 1) (H * J) x = _
              exact iteratedDeriv_mul hHm hJm
            have htailEq : iteratedDeriv (m + 1) J x =
                -(H x)⁻¹ * ∑ i ∈ Finset.range (m + 1),
                  ((m + 1).choose (i + 1) : ℂ) * iteratedDeriv (i + 1) H x *
                    iteratedDeriv (m + 1 - (i + 1)) J x := by
              rw [hprodLeibniz] at hprod
              rw [Finset.sum_range_succ'] at hprod
              simp only [Nat.choose_zero_right, Nat.cast_one, one_mul,
                Nat.sub_zero, iteratedDeriv_zero] at hprod
              have hsum : H x * iteratedDeriv (m + 1) J x =
                  -∑ i ∈ Finset.range (m + 1),
                    ((m + 1).choose (i + 1) : ℂ) * iteratedDeriv (i + 1) H x *
                      iteratedDeriv (m + 1 - (i + 1)) J x := by
                linear_combination hprod
              calc
                iteratedDeriv (m + 1) J x =
                    (H x)⁻¹ * (H x * iteratedDeriv (m + 1) J x) := by
                      rw [← mul_assoc, inv_mul_cancel₀ (hne x hx), one_mul]
                _ = (H x)⁻¹ *
                    (-∑ i ∈ Finset.range (m + 1),
                      ((m + 1).choose (i + 1) : ℂ) * iteratedDeriv (i + 1) H x *
                        iteratedDeriv (m + 1 - (i + 1)) J x) := by rw [hsum]
                _ = -(H x)⁻¹ * ∑ i ∈ Finset.range (m + 1),
                    ((m + 1).choose (i + 1) : ℂ) * iteratedDeriv (i + 1) H x *
                      iteratedDeriv (m + 1 - (i + 1)) J x := by ring
            have hterm (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
                ((m + 1).choose (i + 1) : ℝ) *
                    ‖iteratedDeriv (i + 1) H x‖ *
                    ‖iteratedDeriv (m + 1 - (i + 1)) J x‖ ≤
                  M * (((m + 1).factorial : ℝ) * 4 ^ (m + 1 - (i + 1)) *
                    (1 + M) ^ m) := by
              have hi_lt : i < m + 1 := Finset.mem_range.mp hi
              have hi_le : i + 1 ≤ m + 1 := by omega
              let j : ℕ := m + 1 - (i + 1)
              have hj_le : j ≤ m := by dsimp [j]; omega
              have hJi := ih j (by dsimp [j]; omega) (by dsimp [j]; omega)
              have hHi := hM (i + 1) (by omega) (by omega)
              have hcoeffNat : (m + 1).choose (i + 1) * j.factorial ≤ (m + 1).factorial := by
                have hjfac : 1 ≤ (i + 1).factorial := Nat.succ_le_iff.mpr (Nat.factorial_pos _)
                calc
                  (m + 1).choose (i + 1) * j.factorial =
                      ((m + 1).choose (i + 1) * 1) * j.factorial := by simp
                  _ ≤ ((m + 1).choose (i + 1) * (i + 1).factorial) * j.factorial := by
                    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hjfac)
                  _ = (m + 1).factorial := by
                    dsimp [j]
                    rw [Nat.choose_mul_factorial_mul_factorial hi_le]
              have hcoeff : ((m + 1).choose (i + 1) : ℝ) * (j.factorial : ℝ) ≤
                  ((m + 1).factorial : ℝ) := by exact_mod_cast hcoeffNat
              have hpowM : (1 + M : ℝ) ^ j ≤ (1 + M) ^ m := by
                apply pow_le_pow_right₀
                · linarith
                · exact hj_le
              have hfactor :
                  ((m + 1).choose (i + 1) : ℝ) *
                    ((j.factorial : ℝ) * 4 ^ j * (1 + M) ^ j) ≤
                  ((m + 1).factorial : ℝ) * 4 ^ j * (1 + M) ^ m := by
                calc
                  ((m + 1).choose (i + 1) : ℝ) *
                      ((j.factorial : ℝ) * 4 ^ j * (1 + M) ^ j) =
                      (((m + 1).choose (i + 1) : ℝ) * (j.factorial : ℝ)) *
                        4 ^ j * (1 + M) ^ j := by ring
                  _ ≤ ((m + 1).factorial : ℝ) * 4 ^ j * (1 + M) ^ j := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
                  _ ≤ ((m + 1).factorial : ℝ) * 4 ^ j * (1 + M) ^ m := by
                    exact mul_le_mul_of_nonneg_left hpowM (by positivity)
              calc
                ((m + 1).choose (i + 1) : ℝ) *
                    ‖iteratedDeriv (i + 1) H x‖ *
                    ‖iteratedDeriv (m + 1 - (i + 1)) J x‖ ≤
                  ((m + 1).choose (i + 1) : ℝ) * (M * ‖H x‖) *
                    ‖iteratedDeriv j J x‖ := by
                      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                      exact mul_le_mul_of_nonneg_left hHi (by positivity)
                _ ≤ ((m + 1).choose (i + 1) : ℝ) * (M * ‖H x‖) *
                    (‖H x‖⁻¹ * ((j.factorial : ℝ) * 4 ^ j * (1 + M) ^ j)) := by
                      apply mul_le_mul_of_nonneg_left hJi
                      positivity
                _ = M * (((m + 1).choose (i + 1) : ℝ) *
                    ((j.factorial : ℝ) * 4 ^ j * (1 + M) ^ j)) := by
                      calc
                        _ = M * (((m + 1).choose (i + 1) : ℝ) *
                            ((j.factorial : ℝ) * 4 ^ j * (1 + M) ^ j)) *
                              (‖H x‖ * ‖H x‖⁻¹) := by ring
                        _ = _ := by rw [hqinv, mul_one]
                _ ≤ M * (((m + 1).factorial : ℝ) * 4 ^ j * (1 + M) ^ m) :=
                      mul_le_mul_of_nonneg_left hfactor hM0
            have hnormTail :
                ‖∑ i ∈ Finset.range (m + 1),
                    ((m + 1).choose (i + 1) : ℂ) * iteratedDeriv (i + 1) H x *
                      iteratedDeriv (m + 1 - (i + 1)) J x‖ ≤
                  ∑ i ∈ Finset.range (m + 1),
                    ((m + 1).choose (i + 1) : ℝ) *
                      ‖iteratedDeriv (i + 1) H x‖ *
                        ‖iteratedDeriv (m + 1 - (i + 1)) J x‖ := by
              calc
                _ ≤ ∑ i ∈ Finset.range (m + 1),
                    ‖((m + 1).choose (i + 1) : ℂ) * iteratedDeriv (i + 1) H x *
                      iteratedDeriv (m + 1 - (i + 1)) J x‖ := norm_sum_le _ _
                _ ≤ _ := by
                  apply Finset.sum_le_sum
                  intro i hi
                  simp only [norm_mul, Complex.norm_natCast]
                  exact le_rfl
            have hsumBound :
                (∑ i ∈ Finset.range (m + 1),
                    ((m + 1).choose (i + 1) : ℝ) *
                      ‖iteratedDeriv (i + 1) H x‖ *
                        ‖iteratedDeriv (m + 1 - (i + 1)) J x‖) ≤
                  (M * (((m + 1).factorial : ℝ) * (1 + M) ^ m)) *
                    ∑ i ∈ Finset.range (m + 1), (4 : ℝ) ^ (m - i) := by
              calc
                _ ≤ ∑ i ∈ Finset.range (m + 1),
                    M * (((m + 1).factorial : ℝ) * 4 ^ (m + 1 - (i + 1)) *
                      (1 + M) ^ m) := by
                      apply Finset.sum_le_sum
                      intro i hi
                      exact hterm i hi
                _ = (M * (((m + 1).factorial : ℝ) * (1 + M) ^ m)) *
                    ∑ i ∈ Finset.range (m + 1), (4 : ℝ) ^ (m - i) := by
                  calc
                    (∑ i ∈ Finset.range (m + 1),
                        M * (((m + 1).factorial : ℝ) * 4 ^ (m + 1 - (i + 1)) *
                          (1 + M) ^ m)) =
                      ∑ i ∈ Finset.range (m + 1),
                        (M * (((m + 1).factorial : ℝ) * (1 + M) ^ m)) *
                          4 ^ (m - i) := by
                        apply Finset.sum_congr rfl
                        intro i hi
                        have hij : m + 1 - (i + 1) = m - i := by
                          omega
                        rw [hij]
                        ring
                    _ = _ := by rw [Finset.mul_sum]
            have hgeomEq :
                (∑ i ∈ Finset.range (m + 1), (4 : ℝ) ^ (m - i)) =
                  ∑ i ∈ Finset.range (m + 1), (4 : ℝ) ^ i := by
              simpa [Nat.add_sub_cancel_right] using
                (Finset.sum_range_reflect (fun i : ℕ => (4 : ℝ) ^ i) (m + 1))
            have hgeomPow : ∀ k : ℕ,
                (∑ i ∈ Finset.range k, (4 : ℝ) ^ i) ≤ 4 ^ k := by
              intro k
              induction k with
              | zero => simp
              | succ k ih =>
                  rw [Finset.sum_range_succ]
                  calc
                    (∑ i ∈ Finset.range k, (4 : ℝ) ^ i) + 4 ^ k ≤ 4 ^ k + 4 ^ k :=
                      add_le_add ih le_rfl
                    _ ≤ 4 ^ (k + 1) := by
                      rw [pow_succ]
                      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 4 by norm_num) k]
            have hgeom :
                (∑ i ∈ Finset.range (m + 1), (4 : ℝ) ^ (m - i)) ≤ 4 ^ (m + 1) := by
              rw [hgeomEq]
              exact hgeomPow (m + 1)
            have hsumFinal :
                (M * (((m + 1).factorial : ℝ) * (1 + M) ^ m)) *
                    ∑ i ∈ Finset.range (m + 1), (4 : ℝ) ^ (m - i) ≤
                  ((m + 1).factorial : ℝ) * 4 ^ (m + 1) * (1 + M) ^ (m + 1) := by
              have hbase : 0 ≤ (m + 1).factorial * (1 + M : ℝ) ^ m := by positivity
              have hMle : M ≤ 1 + M := by linarith
              calc
                (M * (((m + 1).factorial : ℝ) * (1 + M) ^ m)) *
                    ∑ i ∈ Finset.range (m + 1), (4 : ℝ) ^ (m - i) ≤
                  (M * (((m + 1).factorial : ℝ) * (1 + M) ^ m)) * 4 ^ (m + 1) :=
                    mul_le_mul_of_nonneg_left hgeom (by positivity)
                _ ≤ ((1 + M) * (((m + 1).factorial : ℝ) * (1 + M) ^ m)) *
                    4 ^ (m + 1) := by
                      apply mul_le_mul_of_nonneg_right
                      · exact mul_le_mul_of_nonneg_right hMle hbase
                      · positivity
                _ = _ := by rw [pow_succ]; ring
            have hnorm : ‖iteratedDeriv (m + 1) J x‖ ≤
                ‖H x‖⁻¹ * ((m + 1).factorial * 4 ^ (m + 1) * (1 + M) ^ (m + 1)) := by
              rw [htailEq, norm_mul, norm_neg, norm_inv]
              calc
                ‖H x‖⁻¹ *
                    ‖∑ i ∈ Finset.range (m + 1),
                      ((m + 1).choose (i + 1) : ℂ) * iteratedDeriv (i + 1) H x *
                        iteratedDeriv (m + 1 - (i + 1)) J x‖ ≤
                  ‖H x‖⁻¹ *
                    ∑ i ∈ Finset.range (m + 1),
                      ((m + 1).choose (i + 1) : ℝ) *
                        ‖iteratedDeriv (i + 1) H x‖ *
                          ‖iteratedDeriv (m + 1 - (i + 1)) J x‖ :=
                    mul_le_mul_of_nonneg_left hnormTail (by positivity)
                _ ≤ ‖H x‖⁻¹ *
                    ((M * (((m + 1).factorial : ℝ) * (1 + M) ^ m)) *
                      ∑ i ∈ Finset.range (m + 1), (4 : ℝ) ^ (m - i)) :=
                    mul_le_mul_of_nonneg_left hsumBound (by positivity)
                _ ≤ ‖H x‖⁻¹ *
                    (((m + 1).factorial : ℝ) * 4 ^ (m + 1) * (1 + M) ^ (m + 1)) :=
                    mul_le_mul_of_nonneg_left hsumFinal (by positivity)
            simpa using hnorm
  simpa [J] using hmain n le_rfl

/-- Leibniz bound for a product of two functions smooth on an open set. -/
theorem norm_iteratedDeriv_mul_le {f g : 𝕜 → ℂ} {U : Set 𝕜} (hU : IsOpen U)
    (hf : ∀ n : ℕ, ContDiffOn 𝕜 n f U) (hg : ∀ n : ℕ, ContDiffOn 𝕜 n g U) {x : 𝕜}
    (hx : x ∈ U) (n : ℕ) :
    ‖iteratedDeriv n (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedDeriv i f x‖ * ‖iteratedDeriv (n - i) g x‖ := by
  have hfc : ContDiffAt 𝕜 n f x := (hf n x hx).contDiffAt (hU.mem_nhds hx)
  have hgc : ContDiffAt 𝕜 n g x := (hg n x hx).contDiffAt (hU.mem_nhds hx)
  change ‖iteratedDeriv n (f * g) x‖ ≤ _
  rw [iteratedDeriv_mul hfc hgc]
  calc
    ‖∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x‖ ≤
        ∑ i ∈ Finset.range (n + 1),
          ‖(n.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedDeriv i f x‖ * ‖iteratedDeriv (n - i) g x‖ := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [norm_mul, Complex.norm_natCast]
      exact le_rfl

end Leibniz

section Lines

private theorem iteratedDeriv_ofReal_restrict {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) {u : ℝ} (hu : (u : ℂ) ∈ U)
    (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => F (t : ℂ)) u = iteratedDeriv n F (u : ℂ) := by
  induction n generalizing F U hU hF u hu with
  | zero => rfl
  | succ n ih =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hlineOpen : IsOpen ((fun t : ℝ => (t : ℂ)) ⁻¹' U) :=
        hU.preimage Complex.continuous_ofReal
      have hlineNhds : (fun t : ℝ => (t : ℂ)) ⁻¹' U ∈ 𝓝 u := hlineOpen.mem_nhds hu
      have hEq : (fun t : ℝ => deriv (fun y : ℝ => F (y : ℂ)) t) =ᶠ[𝓝 u]
          (fun t : ℝ => deriv F (t : ℂ)) := by
        filter_upwards [hlineNhds] with t ht
        exact ((hF (t : ℂ) ht).differentiableAt (hU.mem_nhds ht)).hasDerivAt.comp_ofReal.deriv
      calc
        iteratedDeriv n (deriv (fun t : ℝ => F (t : ℂ))) u =
            iteratedDeriv n (fun t : ℝ => deriv F (t : ℂ)) u := hEq.iteratedDeriv_eq n
        _ = iteratedDeriv n (deriv F) (u : ℂ) :=
          ih (F := deriv F) (U := U) hU (hF.deriv hU) hu

/-- Real derivatives along a horizontal line of a function holomorphic on an
open set are its complex derivatives. -/
theorem iteratedDeriv_horizontal {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (v : ℝ) {u : ℝ} (hu : (u : ℂ) + Complex.I * v ∈ U)
    (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => F ((t : ℂ) + Complex.I * v)) u =
      iteratedDeriv n F ((u : ℂ) + Complex.I * v) := by
  let c : ℂ := Complex.I * (v : ℂ)
  let G : ℂ → ℂ := fun z => F (z + c)
  let V : Set ℂ := {z | z + c ∈ U}
  have hV : IsOpen V := by
    change IsOpen ((fun z : ℂ => z + c) ⁻¹' U)
    exact hU.preimage (continuous_id.add continuous_const)
  have hG : DifferentiableOn ℂ G V := by
    intro z hz
    have hFz : DifferentiableAt ℂ F (z + c) :=
      (hF (z + c) hz).differentiableAt (hU.mem_nhds hz)
    exact (hFz.comp z (differentiableAt_id.add_const c)).differentiableWithinAt
  have huV : (u : ℂ) ∈ V := by
    simpa [V, c] using hu
  have hrestr := iteratedDeriv_ofReal_restrict hV hG huV n
  have hrestr' : iteratedDeriv n (fun t : ℝ => F ((t : ℂ) + Complex.I * v)) u =
      iteratedDeriv n G (u : ℂ) := by
    simpa [G, c] using hrestr
  have hshift : iteratedDeriv n G (u : ℂ) = iteratedDeriv n F ((u : ℂ) + c) := by
    simpa [G] using congrFun (iteratedDeriv_comp_add_const n F c) (u : ℂ)
  simpa [c] using hrestr'.trans hshift

private theorem iteratedDeriv_complex_affine {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (u : ℝ) {z : ℂ}
    (hz : (u : ℂ) + Complex.I * z ∈ U) (n : ℕ) :
    iteratedDeriv n (fun y : ℂ => F ((u : ℂ) + Complex.I * y)) z =
      Complex.I ^ n * iteratedDeriv n F ((u : ℂ) + Complex.I * z) := by
  induction n generalizing F U hU hF u z hz with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hlineOpen : IsOpen ((fun y : ℂ => (u : ℂ) + Complex.I * y) ⁻¹' U) :=
        hU.preimage (continuous_const.add (continuous_const.mul continuous_id))
      have hlineNhds : (fun y : ℂ => (u : ℂ) + Complex.I * y) ⁻¹' U ∈ 𝓝 z :=
        hlineOpen.mem_nhds hz
      have hEq : (fun y : ℂ => deriv (fun x : ℂ => F ((u : ℂ) + Complex.I * x)) y) =ᶠ[𝓝 z]
          (fun y : ℂ => Complex.I * deriv F ((u : ℂ) + Complex.I * y)) := by
        filter_upwards [hlineNhds] with y hy
        have hFderiv : HasDerivAt F (deriv F ((u : ℂ) + Complex.I * y))
            ((u : ℂ) + Complex.I * y) :=
          ((hF ((u : ℂ) + Complex.I * y) hy).differentiableAt (hU.mem_nhds hy)).hasDerivAt
        have hline : HasDerivAt (fun x : ℂ => (u : ℂ) + Complex.I * x) Complex.I y := by
          have hmul : HasDerivAt (fun x : ℂ => Complex.I * x) Complex.I y := by
            simpa using (hasDerivAt_id' y).const_mul Complex.I
          simpa using hmul.const_add (u : ℂ)
        calc
          deriv (fun x : ℂ => F ((u : ℂ) + Complex.I * x)) y =
              deriv F ((u : ℂ) + Complex.I * y) * Complex.I := by
            change deriv (F ∘ (fun x : ℂ => (u : ℂ) + Complex.I * x)) y = _
            exact (hFderiv.comp y hline).deriv
          _ = Complex.I * deriv F ((u : ℂ) + Complex.I * y) := mul_comm _ _
      calc
        iteratedDeriv n (deriv (fun x : ℂ => F ((u : ℂ) + Complex.I * x))) z =
            iteratedDeriv n (fun y : ℂ => Complex.I * deriv F ((u : ℂ) + Complex.I * y)) z :=
          hEq.iteratedDeriv_eq n
        _ = Complex.I * iteratedDeriv n (fun y : ℂ => deriv F ((u : ℂ) + Complex.I * y)) z := by
          rw [iteratedDeriv_const_mul_field]
        _ = Complex.I * (Complex.I ^ n * iteratedDeriv n (deriv F)
              ((u : ℂ) + Complex.I * z)) := by
          rw [ih (F := deriv F) (U := U) hU (hF.deriv hU) u hz]
        _ = Complex.I ^ (n + 1) * iteratedDeriv n (deriv F)
              ((u : ℂ) + Complex.I * z) := by
          rw [pow_succ]
          ring

/-- Real derivatives along a vertical line of a function holomorphic on an
open set are `I ^ n` times its complex derivatives. -/
theorem iteratedDeriv_vertical {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (u : ℝ) {v : ℝ} (hv : (u : ℂ) + Complex.I * v ∈ U)
    (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => F ((u : ℂ) + Complex.I * t)) v =
      Complex.I ^ n * iteratedDeriv n F ((u : ℂ) + Complex.I * v) := by
  let φ : ℂ → ℂ := fun z => (u : ℂ) + Complex.I * z
  let G : ℂ → ℂ := fun z => F (φ z)
  let V : Set ℂ := {z | φ z ∈ U}
  have hV : IsOpen V := by
    change IsOpen ((fun z : ℂ => (u : ℂ) + Complex.I * z) ⁻¹' U)
    exact hU.preimage (continuous_const.add (continuous_const.mul continuous_id))
  have hG : DifferentiableOn ℂ G V := by
    intro z hz
    have hFz : DifferentiableAt ℂ F (φ z) :=
      (hF (φ z) hz).differentiableAt (hU.mem_nhds hz)
    have hφz : DifferentiableAt ℂ φ z := by
      change DifferentiableAt ℂ (fun y : ℂ => (u : ℂ) + Complex.I * y) z
      fun_prop
    exact (hFz.comp z hφz).differentiableWithinAt
  have hvV : (v : ℂ) ∈ V := by
    simpa [V, φ] using hv
  calc
    iteratedDeriv n (fun t : ℝ => F ((u : ℂ) + Complex.I * t)) v =
        iteratedDeriv n G (v : ℂ) := by
      simpa [G, φ] using iteratedDeriv_ofReal_restrict hV hG hvV n
    _ = Complex.I ^ n * iteratedDeriv n F ((u : ℂ) + Complex.I * v) := by
      simpa [G, φ] using iteratedDeriv_complex_affine hU hF u (z := (v : ℂ)) hv n

/-- The real jets of a real function, viewed as complex valued. -/
theorem realJet_ofReal {f : ℝ → ℝ} (hf : ∀ n : ℕ, ContDiff ℝ n f) (r : ℕ) (u : ℝ) :
    realJet r (fun t => (f t : ℂ)) u = ((iteratedDeriv r f u : ℝ) : ℂ) := by
  have hiter : ∀ m : ℕ,
      iteratedDeriv m (fun t : ℝ => (f t : ℂ)) =
        (fun t => (((iteratedDeriv m f : ℝ → ℝ) t : ℝ) : ℂ)) := by
    intro m
    induction m with
    | zero =>
        funext t
        simp
    | succ m ih =>
        rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
        funext t
        exact ((hf (m + 1)).differentiable_iteratedDeriv' m t).hasDerivAt.ofReal_comp.deriv
  change deriv^[r] (fun t : ℝ => (f t : ℂ)) u = _
  rw [← iteratedDeriv_eq_iterate]
  exact congrFun (hiter r) u

theorem realJet_eq_iteratedDeriv (r : ℕ) (f : ℝ → ℂ) : realJet r f = iteratedDeriv r f := by
  unfold realJet
  rw [iteratedDeriv_eq_iterate]

end Lines

section Taylor

/-- Second-order Taylor bounds along the real segment between `0` and `a`
for a function smooth on an open set containing it. -/
theorem taylor_two_bounds {g : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U) {a : ℝ}
    (hseg : Set.uIcc 0 a ⊆ U) (hg : ContDiffOn ℝ 2 g U) {K : ℝ}
    (hK : ∀ t ∈ Set.uIcc 0 a, ‖iteratedDeriv 2 g t‖ ≤ K) :
    ‖g a - g 0 - (a : ℂ) * deriv g 0‖ ≤ K * a ^ 2 ∧ ‖deriv g a - deriv g 0‖ ≤ K * |a| := by
  have hg1 : ContDiffOn ℝ 1 g U := hg.of_le (by norm_num)
  have hgd : DifferentiableOn ℝ g U := hg1.differentiableOn_one
  have hgderiv1 : ContDiffOn ℝ 1 (deriv g) U :=
    hg.deriv_of_isOpen hU (by norm_num)
  have hgderivDiff : DifferentiableOn ℝ (deriv g) U := hgderiv1.differentiableOn_one
  have hHasDeriv2 (x : ℝ) (hxU : x ∈ U) (T : Set ℝ) :
      HasDerivWithinAt (deriv g) (iteratedDeriv 2 g x) T x := by
    have hx : DifferentiableAt ℝ (deriv g) x :=
      (hgderivDiff x hxU).differentiableAt (hU.mem_nhds hxU)
    simpa [iteratedDeriv_succ] using hx.hasDerivAt.hasDerivWithinAt
  have hMVT {f f' : ℝ → ℂ} {lo hi C : ℝ} (hle : lo ≤ hi)
      (hderiv : ∀ x ∈ Set.Icc lo hi, HasDerivWithinAt f (f' x) (Set.Icc lo hi) x)
      (hbound : ∀ x ∈ Set.Ico lo hi, ‖f' x‖ ≤ C) :
      ‖f hi - f lo‖ ≤ C * (hi - lo) := by
    exact norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound hi
      (right_mem_Icc.2 hle)
  have hFirstOrder {b : ℝ} (hbU : Set.uIcc 0 b ⊆ U)
      (hbK : ∀ x ∈ Set.uIcc 0 b, ‖iteratedDeriv 2 g x‖ ≤ K) :
      ‖deriv g b - deriv g 0‖ ≤ K * |b| := by
    by_cases hb : 0 ≤ b
    · have hIccU : Set.Icc 0 b ⊆ U := by
        simpa only [Set.uIcc_of_le hb] using hbU
      have hIccK : ∀ x ∈ Set.Icc 0 b, ‖iteratedDeriv 2 g x‖ ≤ K := by
        intro x hx
        exact hbK x ((Set.uIcc_of_le hb).symm ▸ hx)
      have hres := hMVT (f := deriv g) (f' := iteratedDeriv 2 g) (lo := 0)
        (hi := b) (C := K) hb
        (fun x hx => hHasDeriv2 x (hIccU hx) (Set.Icc 0 b))
        (fun x hx => hIccK x (Ico_subset_Icc_self hx))
      simpa [abs_of_nonneg hb] using hres
    · have hb0 : b ≤ 0 := le_of_not_ge hb
      have hIccU : Set.Icc b 0 ⊆ U := by
        simpa only [Set.uIcc_of_ge hb0] using hbU
      have hIccK : ∀ x ∈ Set.Icc b 0, ‖iteratedDeriv 2 g x‖ ≤ K := by
        intro x hx
        exact hbK x ((Set.uIcc_of_ge hb0).symm ▸ hx)
      have hres := hMVT (f := deriv g) (f' := iteratedDeriv 2 g) (lo := b)
        (hi := 0) (C := K) hb0
        (fun x hx => hHasDeriv2 x (hIccU hx) (Set.Icc b 0))
        (fun x hx => hIccK x (Ico_subset_Icc_self hx))
      simpa [norm_sub_rev, abs_of_nonpos hb0] using hres
  have hK0 : 0 ≤ K := le_trans (norm_nonneg (iteratedDeriv 2 g 0)) (hK 0 (by simp))
  have hfirstDiff : ∀ t ∈ Set.uIcc 0 a, ‖deriv g t - deriv g 0‖ ≤ K * |t| := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 a := by
      by_cases ha : 0 ≤ a
      · rw [Set.uIcc_of_le ha] at ht
        have ht0 := ht.1
        rw [Set.uIcc_of_le ht0, Set.uIcc_of_le ha]
        exact Icc_subset_Icc (by simp) ht.2
      · have ha0 : a ≤ 0 := le_of_not_ge ha
        rw [Set.uIcc_of_ge ha0] at ht
        have ht0 := ht.2
        rw [Set.uIcc_of_ge ht0, Set.uIcc_of_ge ha0]
        exact Icc_subset_Icc ht.1 (by simp)
    have hboundT : ∀ x ∈ Set.uIcc 0 t, ‖iteratedDeriv 2 g x‖ ≤ K :=
      fun x hx => hK x (hsub hx)
    have hdiff := hFirstOrder (Set.Subset.trans hsub hseg) hboundT
    exact hdiff
  have hfirstDiffA : ∀ t ∈ Set.uIcc 0 a, ‖deriv g t - deriv g 0‖ ≤ K * |a| := by
    intro t ht
    have hdiff := hfirstDiff t ht
    have htAbs : |t| ≤ |a| := by
      by_cases ha : 0 ≤ a
      · rw [Set.uIcc_of_le ha] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg ha]
        exact ht.2
      · have ha0 : a ≤ 0 := le_of_not_ge ha
        rw [Set.uIcc_of_ge ha0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos ha0]
        exact neg_le_neg ht.1
    exact le_trans hdiff (mul_le_mul_of_nonneg_left htAbs hK0)
  let q : ℝ → ℂ := fun t => g t - g 0 - (t : ℂ) * deriv g 0
  have hqAt {t : ℝ} (htU : t ∈ U) :
      HasDerivAt q (deriv g t - deriv g 0) t := by
    have hgt : HasDerivAt g (deriv g t) t :=
      (hgd t htU).differentiableAt (hU.mem_nhds htU) |>.hasDerivAt
    have hlinear : HasDerivAt (fun y : ℝ => (y : ℂ) * deriv g 0) (deriv g 0) t := by
      simpa using (HasDerivAt.ofReal_comp (hasDerivAt_id t)).mul_const (deriv g 0)
    convert (hgt.sub (hasDerivAt_const t (g 0))).sub hlinear using 1
    · simp
  have hTaylor : ‖q a‖ ≤ K * a ^ 2 := by
    by_cases ha : 0 ≤ a
    · have hIccU : Set.Icc 0 a ⊆ U := by
        simpa only [Set.uIcc_of_le ha] using hseg
      have hres := hMVT (f := q) (f' := fun t => deriv g t - deriv g 0)
        (lo := 0) (hi := a) (C := K * |a|) ha
        (fun x hx => (hqAt (hIccU hx)).hasDerivWithinAt)
        (fun x hx => hfirstDiffA x ((Set.uIcc_of_le ha).symm ▸ Ico_subset_Icc_self hx))
      simpa [q, abs_of_nonneg ha, pow_two, mul_assoc] using hres
    · have ha0 : a ≤ 0 := le_of_not_ge ha
      have hIccU : Set.Icc a 0 ⊆ U := by
        simpa only [Set.uIcc_of_ge ha0] using hseg
      have hres := hMVT (f := q) (f' := fun t => deriv g t - deriv g 0)
        (lo := a) (hi := 0) (C := K * |a|) ha0
        (fun x hx => (hqAt (hIccU hx)).hasDerivWithinAt)
        (fun x hx => hfirstDiffA x ((Set.uIcc_of_ge ha0).symm ▸ Ico_subset_Icc_self hx))
      simpa [q, abs_of_nonpos ha0, norm_sub_rev, pow_two, mul_assoc] using hres
  refine ⟨?_, hFirstOrder hseg hK⟩
  simpa [q] using hTaylor

end Taylor

section Regions

/-- The vertical region below a positive continuous width. -/
def verticalRegion (s : ℝ) (w : ℝ → ℝ) : Set ℂ := {z | s < z.re ∧ |z.im| < w z.re}

theorem isOpen_verticalRegion {s : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi s)) :
    IsOpen (verticalRegion s w) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rcases hz with ⟨hzRe, hzIm⟩
  have hRe : ∀ᶠ y : ℂ in 𝓝 z, s < y.re :=
    continuousAt_const.eventually_lt Complex.continuous_re.continuousAt hzRe
  have hAbs : ContinuousAt (fun y : ℂ => |y.im|) z :=
    (continuous_abs.continuousAt.comp Complex.continuous_im.continuousAt)
  have hWidth : ContinuousAt (fun y : ℂ => w y.re) z :=
    (hw.continuousAt ((isOpen_Ioi : IsOpen (Ioi s)).mem_nhds hzRe)).comp
      Complex.continuous_re.continuousAt
  filter_upwards [hRe, hAbs.eventually_lt hWidth hzIm] with y hyRe hyIm
  exact ⟨hyRe, hyIm⟩

theorem isPreconnected_verticalRegion {s : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi s))
    (hpos : ∀ u, s < u → 0 < w u) : IsPreconnected (verticalRegion s w) := by
  let S : Set (ℝ × ℝ) := Ioi s ×ˢ Ioo (-1) 1
  let φ : ℝ × ℝ → ℂ := fun p =>
    (p.1 : ℂ) + Complex.I * (p.2 : ℂ) * (w p.1 : ℂ)
  have hw' : ContinuousOn (fun p : ℝ × ℝ => w p.1) S :=
    hw.comp' continuous_fst.continuousOn (by intro p hp; exact hp.1)
  have hfst : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) S :=
    Complex.continuous_ofReal.continuousOn.comp' continuous_fst.continuousOn
      (by intro p hp; exact Set.mem_univ _)
  have hsnd : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ)) S :=
    Complex.continuous_ofReal.continuousOn.comp' continuous_snd.continuousOn
      (by intro p hp; exact Set.mem_univ _)
  have hwc : ContinuousOn (fun p : ℝ × ℝ => (w p.1 : ℂ)) S :=
    Complex.continuous_ofReal.continuousOn.comp' hw' (by intro p hp; exact Set.mem_univ _)
  have hφ : ContinuousOn φ S := by
    exact hfst.add ((continuousOn_const.mul hsnd).mul hwc)
  have himage : φ '' S = verticalRegion s w := by
    ext z
    constructor
    · rintro ⟨⟨u, t⟩, hp, rfl⟩
      change u ∈ Ioi s ∧ t ∈ Ioo (-1) 1 at hp
      rcases hp with ⟨hu, ht⟩
      have hwpos := hpos u hu
      have hre : (φ (u, t)).re = u := by simp [φ]
      have him : (φ (u, t)).im = t * w u := by simp [φ]
      refine ⟨?_, ?_⟩
      · simpa [hre] using hu
      · rw [him, hre]
        rw [abs_mul, abs_of_pos hwpos]
        calc
          |t| * w u < 1 * w u := mul_lt_mul_of_pos_right (abs_lt.mpr ht) hwpos
          _ = w u := one_mul _
    · intro hz
      rcases hz with ⟨hzRe, hzIm⟩
      have hwpos := hpos z.re hzRe
      let t : ℝ := z.im / w z.re
      have ht : t ∈ Ioo (-1) 1 := by
        constructor
        · dsimp [t]
          apply (lt_div_iff₀ hwpos).2
          have hlow : -w z.re < z.im := (abs_lt.mp hzIm).1
          nlinarith
        · dsimp [t]
          apply (div_lt_iff₀ hwpos).2
          have hupp : z.im < w z.re := (abs_lt.mp hzIm).2
          nlinarith
      refine ⟨(z.re, t), ?_, ?_⟩
      · exact ⟨hzRe, ht⟩
      · apply Complex.ext <;> simp [φ, t, ne_of_gt hwpos]
  rw [← himage]
  exact (isPreconnected_Ioi.prod isPreconnected_Ioo).image φ hφ

/-- Identity theorem on a vertical region: two functions analytic on the
region that agree on a neighbourhood of one real point of it agree on all
of it. -/
theorem eqOn_verticalRegion {s : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi s))
    (hpos : ∀ u, s < u → 0 < w u) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (verticalRegion s w)) (hg : AnalyticOnNhd ℂ g (verticalRegion s w))
    {O : Set ℂ} (hO : IsOpen O) {u₀ : ℝ} (hu₀ : s < u₀) (hu₀O : (u₀ : ℂ) ∈ O)
    (hfg : EqOn f g O) : EqOn f g (verticalRegion s w) := by
  have huRegion : (u₀ : ℂ) ∈ verticalRegion s w := by
    simp [verticalRegion, hu₀, hpos u₀ hu₀]
  have hfgN : f =ᶠ[𝓝 (u₀ : ℂ)] g := by
    filter_upwards [hO.mem_nhds hu₀O] with z hz
    exact hfg hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg
    (isPreconnected_verticalRegion hw hpos) huRegion hfgN

end Regions

end Hilbert16.FlagPaths

#print axioms Hilbert16.FlagPaths.norm_iteratedDeriv_cexp_le
#print axioms Hilbert16.FlagPaths.norm_iteratedDeriv_inv_le
