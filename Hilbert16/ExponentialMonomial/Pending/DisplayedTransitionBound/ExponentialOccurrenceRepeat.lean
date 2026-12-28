import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExponentialPowerOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerOccurrenceConcat
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Repetition within the original finite exponential -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.TaylorSeries

variable {m d : ℕ}

/-- Repeating any nonzero retained exponential occurrence below its
original cutoff preserves the multiplied raw factor count. The witness
uses the original factorial coefficient at its new power degree. -/
theorem expTrunc_repeat_occurrence (X : TaylorSeries m d) (hX : Positive X)
    (M a : ℝ) (σ : TaylorTerm m d) (hp : (a, σ) ∈ expTrunc M X) (hc : σ.coeff ≠ 0)
    (N : ℕ) (hN : (N : ℝ) * a < M) :
    ∃ ρ : TaylorTerm m d, ((N : ℝ) * a, ρ) ∈ expTrunc M X ∧
      ρ.coeff ≠ 0 ∧ ρ.factors.length = N * σ.factors.length := by
  cases N with
  | zero =>
      refine ⟨TaylorTerm.one, ?_, ?_, ?_⟩
      · simpa only [Nat.cast_zero, zero_mul] using one_mem_expTrunc X M
      · simp [TaylorTerm.one]
      · simp [TaylorTerm.one]
  | succ N =>
      rcases List.mem_append.mp hp with hp | hp
      · have he : (a, σ) = (0, TaylorTerm.one) := List.mem_singleton.mp hp
        have ha : a = 0 := congrArg Prod.fst he
        have hs : σ = TaylorTerm.one := congrArg Prod.snd he
        subst a
        subst σ
        refine ⟨TaylorTerm.one, ?_, ?_, ?_⟩
        · simpa only [mul_zero] using one_mem_expTrunc X M
        · simp [TaylorTerm.one]
        · simp [TaylorTerm.one]
      · obtain ⟨r, _, hp0⟩ := List.mem_flatMap.mp hp
        obtain ⟨q, hq, he⟩ := List.mem_map.mp hp0
        have ha : a = q.1 := (congrArg Prod.fst he).symm
        have hs : σ = q.2.smul ((Nat.factorial (r + 1) : ℂ)⁻¹) := (congrArg Prod.snd he).symm
        subst a
        subst σ
        have hqc : q.2.coeff ≠ 0 := (mul_ne_zero_iff.mp hc).2
        have hX0 : LowerBound 0 X := fun p hp => (hX p hp).le
        obtain ⟨ρ, hρ, hρc, hρn⟩ := powTrunc_repeat_occurrence X hX0 M (r + 1)
          q.1 q.2 hq hqc (N + 1) hN
        obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero
          (show (N + 1) * (r + 1) ≠ 0 from Nat.mul_ne_zero (Nat.succ_ne_zero N) (Nat.succ_ne_zero r))
        rw [hs] at hρ
        refine ⟨ρ.smul ((Nat.factorial (s + 1) : ℂ)⁻¹), ?_, ?_, hρn⟩
        · exact List.mem_append_right _ (powTrunc_occurs_expSubOne X hX M s _ ρ hρ)
        · exact mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (s + 1))) hρc

end Hilbert16.ExponentialMonomial.TaylorSeries
