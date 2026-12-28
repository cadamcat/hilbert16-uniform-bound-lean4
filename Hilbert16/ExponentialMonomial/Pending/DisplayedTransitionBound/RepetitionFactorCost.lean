import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SeriesRepetition
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Direct factor costs from original retained repetition counts -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.TaylorSeries

variable {m d : ℕ}

/-- A retained term whose copies remain below the cutoff cannot exhaust
the same source factor count. This bounds its full weighted growth in
the small-cutoff regime, with the parent allowance reserved. -/
theorem factor_cost_le_of_repeated_occurrences
    (P : TaylorSeries m d) (M : ℝ) (hP : LowerBound 0 P) (hrep : RepeatsBelow M P)
    (Nparent N0 : ℕ) (hparent : Nparent ≤ N0)
    (hcount : ∀ p ∈ P, p.2.coeff ≠ 0 → Nparent + p.2.factors.length ≤ N0)
    (eta : ℝ) (heta : 0 < eta)
    (hM : M ≤ (2 * (N0 : ℝ) + 1 - (Nparent : ℝ)) * eta)
    (p : ℝ × TaylorTerm m d) (hp : p ∈ P) (hc : p.2.coeff ≠ 0) :
    (p.2.factors.length : ℝ) * eta ≤
      p.1 - M + (2 * (N0 : ℝ) + 1 - (Nparent : ℝ)) * eta := by
  have ha : 0 ≤ p.1 := hP p hp
  by_cases hzero : p.2.factors.length = 0
  · simp only [hzero, Nat.cast_zero, zero_mul]
    linarith
  let nf := p.2.factors.length
  let T := N0 - Nparent
  let r := T / nf + 1
  have hnf : 0 < nf := by dsimp [nf]; omega
  have hmod : T % nf < nf := Nat.mod_lt T hnf
  have hdiv : T / nf * nf + T % nf = T := by
    simpa only [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div T nf
  have hlow : T < r * nf := by dsimp only [r]; rw [add_mul, one_mul]; omega
  have hupp : r * nf ≤ T + nf := by dsimp only [r]; rw [add_mul, one_mul]; omega
  have hpaid := hcount p hp hc
  have htotal : Nparent + r * nf ≤ 2 * N0 + 1 := by dsimp [T, nf] at hupp ⊢; omega
  have hrCount : (r : ℝ) * (nf : ℝ) ≤ 2 * (N0 : ℝ) + 1 - (Nparent : ℝ) := by
    have hh : (Nparent : ℝ) + (r : ℝ) * (nf : ℝ) ≤ 2 * (N0 : ℝ) + 1 := by exact_mod_cast htotal
    linarith
  have hMra : M ≤ (r : ℝ) * p.1 := by
    by_contra hnot
    obtain ⟨ρ, hρ, hρc, hρn⟩ := hrep p hp hc r (lt_of_not_ge hnot)
    have hforbid := hcount ((r : ℝ) * p.1, ρ) hρ hρc
    rw [hρn] at hforbid
    dsimp [T, nf] at hlow
    omega
  change (nf : ℝ) * eta ≤ _
  by_cases hcost : (nf : ℝ) * eta ≤ p.1
  · linarith
  · have haCost : p.1 ≤ (nf : ℝ) * eta := (lt_of_not_ge hcost).le
    have hrNat : (1 : ℕ) ≤ r := Nat.succ_le_succ (Nat.zero_le (T / nf))
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hrNat
    have hm := mul_le_mul_of_nonneg_left haCost (sub_nonneg.mpr hr1)
    have hmup := mul_le_mul_of_nonneg_right hrCount heta.le
    nlinarith

end Hilbert16.ExponentialMonomial.TaylorSeries
