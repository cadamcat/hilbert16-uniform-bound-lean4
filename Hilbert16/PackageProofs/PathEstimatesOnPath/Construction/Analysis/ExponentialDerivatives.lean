import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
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

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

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


end Leibniz

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
