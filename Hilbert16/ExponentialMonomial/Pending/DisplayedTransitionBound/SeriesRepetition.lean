import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExponentialOccurrenceRepeat
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Repetition through original nonnegative truncated products -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.TaylorSeries

variable {m d : ℕ}

/-- Every nonzero occurrence can be repeated inside the same original
series while its multiplied exponent stays below the cutoff. -/
def RepeatsBelow (M : ℝ) (P : TaylorSeries m d) : Prop :=
  ∀ p ∈ P, p.2.coeff ≠ 0 → ∀ N : ℕ, (N : ℝ) * p.1 < M →
    ∃ ρ : TaylorTerm m d, ((N : ℝ) * p.1, ρ) ∈ P ∧
      ρ.coeff ≠ 0 ∧ ρ.factors.length = N * p.2.factors.length

namespace RepeatsBelow

theorem one (M : ℝ) : RepeatsBelow M (TaylorSeries.one : TaylorSeries m d) := by
  intro p hp hc N hN
  have he : p = (0, TaylorTerm.one) := List.mem_singleton.mp hp
  subst p
  refine ⟨TaylorTerm.one, ?_, ?_, ?_⟩
  · simp [TaylorSeries.one]
  · simp [TaylorTerm.one]
  · simp [TaylorTerm.one]

theorem expTrunc (X : TaylorSeries m d) (hX : Positive X) (M : ℝ) :
    RepeatsBelow M (TaylorSeries.expTrunc M X) := by
  intro p hp hc N hN
  exact expTrunc_repeat_occurrence X hX M p.1 p.2 hp hc N hN

/-- Original truncation is compatible with repetition because both
component exponents are nonnegative. -/
theorem mulTrunc {X Y : TaylorSeries m d} {M : ℝ}
    (hX0 : LowerBound 0 X) (hY0 : LowerBound 0 Y)
    (hX : RepeatsBelow M X) (hY : RepeatsBelow M Y) :
    RepeatsBelow M (TaylorSeries.mulTrunc M X Y) := by
  intro p hp hc N hN
  obtain ⟨hmul, _⟩ := List.mem_filter.mp hp
  obtain ⟨q, hq, hmem⟩ := List.mem_flatMap.mp hmul
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
  have hq0 : 0 ≤ q.1 := hX0 q hq
  have hv0 : 0 ≤ v.1 := hY0 v hv
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hqM : (N : ℝ) * q.1 < M := by
    change (N : ℝ) * (q.1 + v.1) < M at hN
    nlinarith [mul_nonneg hN0 hv0]
  have hvM : (N : ℝ) * v.1 < M := by
    change (N : ℝ) * (q.1 + v.1) < M at hN
    nlinarith [mul_nonneg hN0 hq0]
  obtain ⟨ρ, hρ, hρc, hρn⟩ := hX q hq (mul_ne_zero_iff.mp hc).1 N hqM
  obtain ⟨σ, hσ, hσc, hσn⟩ := hY v hv (mul_ne_zero_iff.mp hc).2 N hvM
  refine ⟨ρ.mul σ, ?_, mul_ne_zero hρc hσc, ?_⟩
  · apply List.mem_filter.mpr
    refine ⟨?_, by simpa using hN⟩
    change ((N : ℝ) * (q.1 + v.1), ρ.mul σ) ∈ TaylorSeries.mul X Y
    simpa only [mul_add] using mul_occurrence hρ hσ
  · simp only [TaylorTerm.mul, List.length_append, hρn, hσn, Nat.mul_add]

end RepeatsBelow

end Hilbert16.ExponentialMonomial.TaylorSeries
