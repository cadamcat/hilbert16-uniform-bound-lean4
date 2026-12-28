import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveSeedOccurrence
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Concatenation and repetition of original truncated power occurrences -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.TaylorSeries

variable {m d : ℕ}

/-- Two original power paths concatenate whenever their final exponent
is retained. Nonnegative seed exponents retain every intermediate step. -/
theorem powTrunc_concat_occurrences (X : TaylorSeries m d) (hX : LowerBound 0 X)
    (M : ℝ) (r s : ℕ) (a : ℝ) (σ : TaylorTerm m d)
    (hp : (a, σ) ∈ powTrunc M X r) (hpc : σ.coeff ≠ 0)
    (b : ℝ) (τ : TaylorTerm m d) (hq : (b, τ) ∈ powTrunc M X s) (hqc : τ.coeff ≠ 0)
    (hM : a + b < M) :
    ∃ ρ : TaylorTerm m d, (a + b, ρ) ∈ powTrunc M X (r + s) ∧
      ρ.coeff ≠ 0 ∧ ρ.factors.length = σ.factors.length + τ.factors.length := by
  induction s generalizing b τ with
  | zero =>
      have hpair : (b, τ) = (0, TaylorTerm.one) := List.mem_singleton.mp hq
      have hb : b = 0 := congrArg Prod.fst hpair
      have ht : τ = TaylorTerm.one := congrArg Prod.snd hpair
      subst b
      subst τ
      refine ⟨σ, ?_, hpc, ?_⟩
      · simpa only [add_zero, Nat.add_zero] using hp
      · simp [TaylorTerm.one]
  | succ s ih =>
      obtain ⟨hmul, _⟩ := List.mem_filter.mp hq
      obtain ⟨q, hq0, hmem⟩ := List.mem_flatMap.mp hmul
      obtain ⟨v, hv, heq⟩ := List.mem_map.mp hmem
      have hb : b = q.1 + v.1 := (congrArg Prod.fst heq).symm
      have ht : τ = q.2.mul v.2 := (congrArg Prod.snd heq).symm
      subst b
      subst τ
      have hvc : v.2.coeff ≠ 0 := (mul_ne_zero_iff.mp hqc).2
      have hq0c : q.2.coeff ≠ 0 := (mul_ne_zero_iff.mp hqc).1
      have hv0 : 0 ≤ v.1 := hX v hv
      have hprev : a + q.1 < M := by linarith
      obtain ⟨ρ, hρ, hρc, hρn⟩ := ih q.1 q.2 hq0 hq0c hprev
      refine ⟨ρ.mul v.2, ?_, mul_ne_zero hρc hvc, ?_⟩
      · apply List.mem_filter.mpr
        refine ⟨?_, by simpa using hM⟩
        change (a + (q.1 + v.1), ρ.mul v.2) ∈ mul (powTrunc M X (r + s)) X
        simpa only [add_assoc] using mul_occurrence hρ hv
      · simp only [TaylorTerm.mul, List.length_append, hρn]
        omega

/-- Any nonzero original power occurrence can be repeated inside an
original power of the multiplied degree, with its exact raw factor count. -/
theorem powTrunc_repeat_occurrence (X : TaylorSeries m d) (hX : LowerBound 0 X)
    (M : ℝ) (r : ℕ) (a : ℝ) (σ : TaylorTerm m d)
    (hp : (a, σ) ∈ powTrunc M X r) (hc : σ.coeff ≠ 0)
    (N : ℕ) (hN : (N : ℝ) * a < M) :
    ∃ ρ : TaylorTerm m d, ((N : ℝ) * a, ρ) ∈ powTrunc M X (N * r) ∧
      ρ.coeff ≠ 0 ∧ ρ.factors.length = N * σ.factors.length := by
  have ha : 0 ≤ a := lowerBound_powTrunc hX r (a, σ) hp
  induction N with
  | zero =>
      refine ⟨TaylorTerm.one, ?_, ?_, ?_⟩
      · simp [powTrunc, one]
      · simp [TaylorTerm.one]
      · simp [TaylorTerm.one]
  | succ N ih =>
      have hprev : (N : ℝ) * a < M := by
        push_cast at hN
        nlinarith
      obtain ⟨ρ, hρ, hρc, hρn⟩ := ih hprev
      have he : (N : ℝ) * a + a = ((N + 1 : ℕ) : ℝ) * a := by push_cast; ring
      obtain ⟨π, hπ, hπc, hπn⟩ := powTrunc_concat_occurrences X hX M (N * r) r
        ((N : ℝ) * a) ρ hρ hρc a σ hp hc (by simpa only [he] using hN)
      refine ⟨π, ?_, hπc, ?_⟩
      · simpa only [he, Nat.succ_mul] using hπ
      · rw [hπn, hρn, Nat.succ_mul]

end Hilbert16.ExponentialMonomial.TaylorSeries
