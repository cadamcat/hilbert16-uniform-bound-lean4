import Hilbert16.ExponentialMonomial.Pending.MixedExponentialRemainderWord
/-! # One Taylor order for every requested derivative length -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

/-- Choose N above N0 and r plus a natural ceiling of a sufficient real
quotient by sigma. For s ≤ r, (N-s)*sigma-s*rho is bounded below by the
same expression at r. Establish s ≤ N before casting NATURAL subtraction.
Source: 04-calculus.tex:299–313,325–346,356–367. -/
theorem exponentialRemainderOrder_exists (sigma rho M : ℝ)
    (hsigma : 0 < sigma) (hrho : 0 ≤ rho) (r N0 : ℕ) :
    ∃ N : ℕ, N0 ≤ N ∧ r ≤ N ∧
      ∀ s : ℕ, s ≤ r →
        M ≤ ((N - s : ℕ) : ℝ) * sigma - (s : ℝ) * rho := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((M + (r : ℝ) * rho) / sigma)
  let K := max N0 r
  let N := K + k + r
  have hKN : K ≤ N := by
    dsimp [N]
    omega
  have hN0 : N0 ≤ N := (le_max_left _ _).trans hKN
  have hrN : r ≤ N := (le_max_right _ _).trans hKN
  have hNr : N - r = K + k := by
    dsimp [N]
    exact Nat.add_sub_cancel_right (K + k) r
  have hcastNr : ((N - r : ℕ) : ℝ) = (K : ℝ) + (k : ℝ) := by
    rw [hNr, Nat.cast_add]
  have hdiv : M + (r : ℝ) * rho < (k : ℝ) * sigma :=
    (div_lt_iff₀ hsigma).mp hk
  have hbase : M ≤ ((N - r : ℕ) : ℝ) * sigma - (r : ℝ) * rho := by
    rw [hcastNr]
    have hKsigma : 0 ≤ (K : ℝ) * sigma :=
      mul_nonneg (Nat.cast_nonneg K) hsigma.le
    nlinarith
  refine ⟨N, hN0, hrN, ?_⟩
  intro s hs
  have hsN : s ≤ N := hs.trans hrN
  have hsubNat : N - r ≤ N - s := Nat.sub_le_sub_left hs N
  have hsub : ((N - r : ℕ) : ℝ) ≤ ((N - s : ℕ) : ℝ) := by
    exact_mod_cast hsubNat
  have hsr : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hs
  have hdecay := mul_le_mul_of_nonneg_right hsub hsigma.le
  have hcost := mul_le_mul_of_nonneg_right hsr hrho
  nlinarith [hbase]

end Hilbert16.ExponentialMonomial
