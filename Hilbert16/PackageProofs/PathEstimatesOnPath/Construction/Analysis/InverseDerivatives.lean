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


end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
