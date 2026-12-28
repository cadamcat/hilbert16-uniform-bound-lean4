import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveSeedOccurrence
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Retained power counts force positive coefficient decay -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.TaylorSeries

variable {m d : ℕ}

/-- One retained power count and one extra seed bound pay every original
multiplication boundary, including the reserved parent factor count. -/
theorem power_boundary_factor_count_of_prefix
    (X : TaylorSeries m d) (M : ℝ) (Nparent N0 : ℕ)
    (hprefix : ∀ (N : ℕ) (p : ℝ × TaylorTerm m d), p ∈ powTrunc M X N →
      p.2.coeff ≠ 0 → Nparent + p.2.factors.length ≤ N0)
    (hseed : ∀ p ∈ X, p.2.coeff ≠ 0 → Nparent + p.2.factors.length ≤ N0 + 1)
    (N : ℕ) (p : ℝ × TaylorTerm m d) (hp : p ∈ mul (powTrunc M X N) X)
    (hc : p.2.coeff ≠ 0) : Nparent + p.2.factors.length ≤ 2 * N0 + 1 := by
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
  have hqbound := hprefix N q hq (mul_ne_zero_iff.mp hc).1
  have hsbound := hseed s hs (mul_ne_zero_iff.mp hc).2
  simp only [TaylorTerm.mul, List.length_append]
  omega

/-- Beyond the paid loss, any seed whose factor cost exhausted its
positive exponent could be repeated into a forbidden retained power. -/
theorem factor_cost_lt_of_retained_powers
    (X : TaylorSeries m d) (hX : Positive X) (M : ℝ) (Nparent N0 : ℕ)
    (hparent : Nparent ≤ N0)
    (hprefix : ∀ (N : ℕ) (p : ℝ × TaylorTerm m d), p ∈ powTrunc M X N →
      p.2.coeff ≠ 0 → Nparent + p.2.factors.length ≤ N0)
    (hseed : ∀ p ∈ X, p.2.coeff ≠ 0 → Nparent + p.2.factors.length ≤ N0 + 1)
    (eta : ℝ) (heta : 0 < eta)
    (hM : (2 * (N0 : ℝ) + 1 - (Nparent : ℝ)) * eta < M)
    (p : ℝ × TaylorTerm m d) (hp : p ∈ X) (hc : p.2.coeff ≠ 0) :
    (p.2.factors.length : ℝ) * eta < p.1 := by
  have ha := hX p hp
  by_cases hzero : p.2.factors.length = 0
  · simpa only [hzero, Nat.cast_zero, zero_mul] using ha
  let nf := p.2.factors.length
  let T := N0 - Nparent
  let r := T / nf + 1
  have hnf : 0 < nf := by dsimp [nf]; omega
  have hmod : T % nf < nf := Nat.mod_lt T hnf
  have hdiv : T / nf * nf + T % nf = T := by
    simpa only [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div T nf
  have hlow : T < r * nf := by dsimp only [r]; rw [add_mul, one_mul]; omega
  have hupp : r * nf ≤ T + nf := by dsimp only [r]; rw [add_mul, one_mul]; omega
  have hseedcount := hseed p hp hc
  have htotal : Nparent + r * nf ≤ 2 * N0 + 1 := by dsimp [T, nf] at hupp ⊢; omega
  by_contra hnot
  have haCost : p.1 ≤ (nf : ℝ) * eta := le_of_not_gt hnot
  have hrCount : (r : ℝ) * (nf : ℝ) ≤ 2 * (N0 : ℝ) + 1 - (Nparent : ℝ) := by
    have hh : (Nparent : ℝ) + (r : ℝ) * (nf : ℝ) ≤ 2 * (N0 : ℝ) + 1 := by exact_mod_cast htotal
    linarith
  have hrM : (r : ℝ) * p.1 < M := by
    calc
      _ ≤ ((r : ℝ) * (nf : ℝ)) * eta := by
        have hh := mul_le_mul_of_nonneg_left haCost (Nat.cast_nonneg r)
        simpa only [mul_assoc] using hh
      _ ≤ (2 * (N0 : ℝ) + 1 - (Nparent : ℝ)) * eta := mul_le_mul_of_nonneg_right hrCount heta.le
      _ < M := hM
  obtain ⟨ρ, hρ, hρc, hρn⟩ := powTrunc_repeated_seed X M p.1 p.2 ha hp hc r hrM
  have hpaid := hprefix r ((r : ℝ) * p.1, ρ) hρ hρc
  rw [hρn] at hpaid
  dsimp [T, nf] at hlow
  omega

end Hilbert16.ExponentialMonomial.TaylorSeries
