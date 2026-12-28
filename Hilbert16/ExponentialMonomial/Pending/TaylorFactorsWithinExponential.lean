import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Finite Taylor powers and exponentials keep the original factor set -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Use factorsWithin_basic for existing mulTrunc and induct on the
ORIGINAL powTrunc recursion. Each original expSubOne summand is a scalar
multiple of one such power; unfold its finite flatMap. expTrunc appends one.
The numerical degree and arbitrary real cutoff do not create atlas factors.
Source: 04-calculus.tex:299–313,315–346. -/
theorem TaylorSeries.factorsWithin_exponential {m d : ℕ}
    (D : Finset (Fin m × Space d)) (x : TaylorSeries m d)
    (hx : TaylorSeries.FactorsWithin D x) :
    (∀ (M : ℝ) (N : ℕ), TaylorSeries.FactorsWithin D (TaylorSeries.powTrunc M x N)) ∧
    (∀ M : ℝ, TaylorSeries.FactorsWithin D (TaylorSeries.expSubOne M x)) ∧
    (∀ M : ℝ, TaylorSeries.FactorsWithin D (TaylorSeries.expTrunc M x)) := by
  have hone : TaylorSeries.FactorsWithin D (TaylorSeries.one : TaylorSeries m d) := by
    simp [TaylorSeries.FactorsWithin, TaylorSeries.one, TaylorTerm.one]
  have happend : ∀ (y z : TaylorSeries m d),
      TaylorSeries.FactorsWithin D y → TaylorSeries.FactorsWithin D z →
        TaylorSeries.FactorsWithin D (y ++ z) := by
    intro y z hy hz p hp f hf
    rcases List.mem_append.mp hp with hp | hp
    · exact hy p hp f hf
    · exact hz p hp f hf
  have hsmul : ∀ (c : ℂ) (y : TaylorSeries m d),
      TaylorSeries.FactorsWithin D y →
        TaylorSeries.FactorsWithin D (TaylorSeries.smul c y) := by
    intro c y hy p hp f hf
    unfold TaylorSeries.smul at hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have hf' : f ∈ q.2.factors := by
      simpa [TaylorTerm.smul] using hf
    exact hy q hq f hf'
  have hmul : ∀ (y z : TaylorSeries m d),
      TaylorSeries.FactorsWithin D y → TaylorSeries.FactorsWithin D z →
        TaylorSeries.FactorsWithin D (TaylorSeries.mul y z) := by
    intro y z hy hz p hp f hf
    unfold TaylorSeries.mul at hp
    rcases List.mem_flatMap.mp hp with ⟨q, hq, hp⟩
    rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
    simp [TaylorTerm.mul] at hf
    rcases hf with hf | hf
    · exact hy q hq f hf
    · exact hz r hr f hf
  have htruncate : ∀ (M : ℝ) (y : TaylorSeries m d),
      TaylorSeries.FactorsWithin D y →
        TaylorSeries.FactorsWithin D (TaylorSeries.truncate M y) := by
    intro M y hy p hp f hf
    unfold TaylorSeries.truncate at hp
    rcases List.mem_filter.mp hp with ⟨hp, _⟩
    exact hy p hp f hf
  have hpow : ∀ (M : ℝ) (N : ℕ),
      TaylorSeries.FactorsWithin D (TaylorSeries.powTrunc M x N) := by
    intro M N
    induction N with
    | zero =>
        simpa [TaylorSeries.powTrunc] using hone
    | succ N ih =>
        simpa [TaylorSeries.powTrunc, TaylorSeries.mulTrunc] using
          htruncate M (TaylorSeries.mul (TaylorSeries.powTrunc M x N) x)
            (hmul (TaylorSeries.powTrunc M x N) x ih hx)
  have hexpSubOne : ∀ M : ℝ,
      TaylorSeries.FactorsWithin D (TaylorSeries.expSubOne M x) := by
    intro M
    unfold TaylorSeries.expSubOne
    intro p hp f hf
    rcases List.mem_flatMap.mp hp with ⟨n, hn, hp⟩
    exact hsmul ((Nat.factorial (n + 1) : ℂ)⁻¹)
      (TaylorSeries.powTrunc M x (n + 1)) (hpow M (n + 1)) p hp f hf
  have hexpTrunc : ∀ M : ℝ,
      TaylorSeries.FactorsWithin D (TaylorSeries.expTrunc M x) := by
    intro M
    simpa [TaylorSeries.expTrunc] using
      happend TaylorSeries.one (TaylorSeries.expSubOne M x) hone (hexpSubOne M)
  exact ⟨hpow, hexpSubOne, hexpTrunc⟩

end Hilbert16.ExponentialMonomial
