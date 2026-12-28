import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.NatAntidiagonal
/-!
# Convolution of factorials

The factorial sequence is closed under Cauchy products up to the constant
three. This is the combinatorial input for Gevrey-1 majorants.
-/

namespace Hilbert16.OneRateStable

private lemma choose_self_le_of_le_half {n r : ℕ} (hr : 1 ≤ r) (hhalf : r ≤ n / 2) :
    n ≤ n.choose r := by
  have hmono : ∀ j, 1 ≤ j → j ≤ r → n.choose 1 ≤ n.choose j := by
    intro j
    induction j with
    | zero => intro hj; omega
    | succ j ih =>
      intro hj hjr
      by_cases hj0 : j = 0
      · simp [hj0]
      · have hjpos : 1 ≤ j := by omega
        have hjhalf : j < n / 2 := Nat.lt_of_succ_le (le_trans hjr hhalf)
        calc
          n.choose 1 ≤ n.choose j := ih hjpos (by omega)
          _ ≤ n.choose (j + 1) := Nat.choose_le_succ_of_lt_half_left hjhalf
  calc
    n = n.choose 1 := (Nat.choose_one_right n).symm
    _ ≤ n.choose r := hmono r hr le_rfl

private lemma choose_self_le_of_between {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    n ≤ n.choose k := by
  have hnk : 1 ≤ n - k := by omega
  by_cases hhalf : k ≤ n - k
  · have hdiv : k ≤ n / 2 := by
      apply (Nat.le_div_iff_mul_le Nat.zero_lt_two).2
      omega
    exact choose_self_le_of_le_half hk hdiv
  · have hdiv : n - k ≤ n / 2 := by
      apply (Nat.le_div_iff_mul_le Nat.zero_lt_two).2
      omega
    have h := choose_self_le_of_le_half hnk hdiv
    rw [Nat.choose_symm (by omega : k ≤ n)] at h
    exact h

private lemma factorial_mul_sub_factorial_le_pred {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    k.factorial * (n - k).factorial ≤ (n - 1).factorial := by
  have hnpos : 0 < n := by omega
  have hc : n ≤ n.choose k := choose_self_le_of_between hk hkn
  have hchoose : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
    simpa [Nat.mul_assoc] using
      (Nat.choose_mul_factorial_mul_factorial (le_of_lt hkn))
  have hfac : n.factorial = n * (n - 1).factorial := by
    calc
      n.factorial = ((n - 1) + 1).factorial := by
        rw [Nat.sub_add_cancel (show 1 ≤ n by omega)]
      _ = ((n - 1) + 1) * (n - 1).factorial := by rw [Nat.factorial_succ]
      _ = n * (n - 1).factorial := by
        rw [Nat.sub_add_cancel (show 1 ≤ n by omega)]
  apply Nat.le_of_mul_le_mul_left ?_ hnpos
  calc
    n * (k.factorial * (n - k).factorial) ≤
        n.choose k * (k.factorial * (n - k).factorial) :=
      Nat.mul_le_mul_right _ hc
    _ = n * (n - 1).factorial := by rw [hchoose, hfac]

/- Proof sketch. Rewrite with `Finset.Nat.sum_antidiagonal_eq_sum_range_succ` as
`∑ k ∈ range (n+1), k! (n-k)!`. For `n ≤ 3` compute (`decide`). For `n ≥ 4`:
the terms `k = 0, n` give `2 n!`; the terms `k = 1, n-1` give `2 (n-1)!`;
for `2 ≤ k ≤ n-2` use `k! (n-k)! ≤ 2 (n-2)!` (e.g. `Nat.choose n k ≥ Nat.choose n 2`,
or induct with `k! (n-k)! ≤ (k-1)! (n-k+1)!` for `2k ≤ n`), giving at most
`2 (n-3) (n-2)! ≤ 2 (n-1)!`. Hence the sum is `≤ 2 n! + 4 (n-1)! ≤ 3 n!`. -/
/-- The Cauchy square of the factorial sequence is at most three times the
factorial sequence. -/
theorem sum_antidiagonal_factorial_mul_le (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, p.1.factorial * p.2.factorial ≤ 3 * n.factorial := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => k.factorial * l.factorial) n]
  by_cases hn : n ≤ 3
  · cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        cases n with
        | zero => decide
        | succ n =>
          cases n with
          | zero => decide
          | succ n => omega
  · have hn4 : 4 ≤ n := by omega
    have hnpos : 1 ≤ n := by omega
    have hinner :
        (∑ k ∈ Finset.range n, (k + 1).factorial * (n - (k + 1)).factorial) =
          (∑ k ∈ Finset.range (n - 1),
            (k + 1).factorial * (n - (k + 1)).factorial) + n.factorial := by
      simpa [Nat.sub_add_cancel hnpos] using
        (Finset.sum_range_succ
          (fun k => (k + 1).factorial * (n - (k + 1)).factorial) (n - 1))
    have hdecomp :
        (∑ k ∈ Finset.range (n + 1), k.factorial * (n - k).factorial) =
          (∑ k ∈ Finset.range (n - 1),
            (k + 1).factorial * (n - (k + 1)).factorial) + n.factorial + n.factorial := by
      rw [Finset.sum_range_succ' (fun k => k.factorial * (n - k).factorial) n, hinner]
      simp [Nat.factorial_zero]
    have hinterior :
        (∑ k ∈ Finset.range (n - 1),
          (k + 1).factorial * (n - (k + 1)).factorial) ≤
            (n - 1) * (n - 1).factorial := by
      calc
        _ ≤ (Finset.range (n - 1)).card • (n - 1).factorial :=
          Finset.sum_le_card_nsmul _ _ _ (by
            intro k hk
            apply factorial_mul_sub_factorial_le_pred
            · omega
            · have := Finset.mem_range.mp hk
              omega)
        _ = (n - 1) * (n - 1).factorial := by simp
    have hsmall : (n - 1) * (n - 1).factorial ≤ n.factorial := by
      calc
        (n - 1) * (n - 1).factorial ≤ n * (n - 1).factorial :=
          Nat.mul_le_mul_right _ (by omega)
        _ = n.factorial := by
          have hfac : n.factorial = n * (n - 1).factorial := by
            calc
              n.factorial = ((n - 1) + 1).factorial := by
                rw [Nat.sub_add_cancel hnpos]
              _ = ((n - 1) + 1) * (n - 1).factorial := by rw [Nat.factorial_succ]
              _ = n * (n - 1).factorial := by rw [Nat.sub_add_cancel hnpos]
          exact hfac.symm
    rw [hdecomp]
    omega

end Hilbert16.OneRateStable
