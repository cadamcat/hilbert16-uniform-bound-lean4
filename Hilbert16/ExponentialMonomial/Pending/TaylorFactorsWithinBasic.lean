import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # The original finite Taylor operations preserve an allowed factor set -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Unfold the ORIGINAL lists and TaylorTerm field operations. Membership
in append/filter/map/flatMap reduces to the original term occurrences; mul
only concatenates factor lists, and shift changes no term. A singleton is
allowed exactly when each of its original factors is allowed. No exponent,
cutoff, coefficient, positivity or growth condition is needed.
Source: 04-calculus.tex:291–313,315–346. -/
theorem TaylorSeries.factorsWithin_basic {m d : ℕ}
    (D : Finset (Fin m × Space d)) :
    TaylorSeries.FactorsWithin D (TaylorSeries.one : TaylorSeries m d) ∧
    (∀ (x y : TaylorSeries m d), TaylorSeries.FactorsWithin D x →
      TaylorSeries.FactorsWithin D y → TaylorSeries.FactorsWithin D (x ++ y)) ∧
    (∀ (c : ℂ) (x : TaylorSeries m d), TaylorSeries.FactorsWithin D x →
      TaylorSeries.FactorsWithin D (TaylorSeries.smul c x)) ∧
    (∀ (x y : TaylorSeries m d), TaylorSeries.FactorsWithin D x →
      TaylorSeries.FactorsWithin D y → TaylorSeries.FactorsWithin D (TaylorSeries.mul x y)) ∧
    (∀ (M : ℝ) (x : TaylorSeries m d), TaylorSeries.FactorsWithin D x →
      TaylorSeries.FactorsWithin D (TaylorSeries.truncate M x)) ∧
    (∀ (e : ℝ) (x : TaylorSeries m d), TaylorSeries.FactorsWithin D x →
      TaylorSeries.FactorsWithin D (TaylorSeries.shift e x)) ∧
    (∀ (e : ℝ) (τ : TaylorTerm m d), (∀ f ∈ τ.factors, f ∈ D) →
      TaylorSeries.FactorsWithin D [(e, τ)]) := by
  constructor
  · intro p hp f hf
    simp [TaylorSeries.one] at hp
    subst p
    simp [TaylorTerm.one] at hf
  constructor
  · intro x y hx hy p hp f hf
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · exact hx p hp f hf
    · exact hy p hp f hf
  constructor
  · intro c x hx p hp f hf
    simp only [TaylorSeries.smul, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    simpa [TaylorTerm.smul] using hx q hq f hf
  constructor
  · intro x y hx hy p hp f hf
    simp only [TaylorSeries.mul, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨q, hq, r, hr, rfl⟩
    simp only [TaylorTerm.mul, List.mem_append] at hf
    rcases hf with hf | hf
    · exact hx q hq f hf
    · exact hy r hr f hf
  constructor
  · intro M x hx p hp f hf
    exact hx p (List.mem_filter.mp hp).1 f hf
  constructor
  · intro e x hx p hp f hf
    simp only [TaylorSeries.shift, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact hx q hq f hf
  · intro e τ hτ p hp f hf
    simp only [List.mem_singleton] at hp
    subst p
    exact hτ f hf

end Hilbert16.ExponentialMonomial
