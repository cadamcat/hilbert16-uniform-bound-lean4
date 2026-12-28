import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.Retest.FlagInsertion
/-!
# Retests keep the leading node of a primary clock
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

/- Proof sketch. By `retest_primary_clock R j hr hr'` the new coefficient vector is
`exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c))`, so by
`R.exponent_coordinates` its value at `R.oldNode i` is `c i` and by
`R.exponent_zero_elsewhere` it vanishes off the range of `R.oldNode`. Let
`i₀ = primaryLead (A.primary r)` (`Classical.choose_spec`: `0 < c i₀` and `c i = 0` for
`i < i₀`). Then `R.oldNode i₀` has positive new coefficient, and every `j' < R.oldNode i₀`
has new coefficient zero (either `j' = R.oldNode i` with `i < i₀` since `R.oldNode` is an
order embedding, or `j'` is outside the range). The leading node is unique (two candidates
`i < i'` would give `0 < c i = 0`), so it equals the chosen `primaryLead (A'.primary r')`. -/
/-- A retest maps the leading node of a primary clock to the leading node of the new
clock, with the same leading coefficient. -/
theorem retest_primaryLead {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A')
    (j : Fin 2) {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (hr : A.clockExpression j = .primary r) (hr' : A'.clockExpression j = .primary r') :
    primaryLead (A'.primary r') = R.oldNode (primaryLead (A.primary r)) ∧
      (A'.primary r').coefficient (primaryLead (A'.primary r')) =
        (A.primary r).coefficient (primaryLead (A.primary r)) := by
  obtain ⟨hcoeff, _⟩ :=
    Hilbert16.OneRateLayers.retest_primary_clock R j hr hr'
  let i₀ := primaryLead (A.primary r)
  let i₁ := primaryLead (A'.primary r')
  have hpos₀ : 0 < (A.primary r).coefficient i₀ := by
    exact (Classical.choose_spec (A.primary r).positive_leading).1
  have hzero₀ : ∀ i, i < i₀ → (A.primary r).coefficient i = 0 := by
    intro i hi
    exact (Classical.choose_spec (A.primary r).positive_leading).2 i hi
  have hpos₁ : 0 < (A'.primary r').coefficient i₁ := by
    exact (Classical.choose_spec (A'.primary r').positive_leading).1
  have hzero₁ : ∀ i, i < i₁ → (A'.primary r').coefficient i = 0 := by
    intro i hi
    exact (Classical.choose_spec (A'.primary r').positive_leading).2 i hi
  have hnew_pos : 0 < (A'.primary r').coefficient (R.oldNode i₀) := by
    rw [hcoeff, R.exponent_coordinates]
    exact hpos₀
  have hnew_zero : ∀ i', i' < R.oldNode i₀ →
      (A'.primary r').coefficient i' = 0 := by
    intro i' hi'
    rw [hcoeff]
    by_cases hrange : i' ∈ Set.range R.oldNode
    · obtain ⟨i, rfl⟩ := hrange
      rw [R.exponent_coordinates]
      apply hzero₀
      exact R.oldNode.lt_iff_lt.mp hi'
    · rw [R.exponent_zero_elsewhere (A.primary r).coefficient i' hrange]
  have hlead_eq : i₁ = R.oldNode i₀ := by
    apply Fin.le_antisymm
    · by_contra hnot
      have hlt : R.oldNode i₀ < i₁ := lt_of_not_ge hnot
      rw [hzero₁ (R.oldNode i₀) hlt] at hnew_pos
      exact (lt_irrefl 0) hnew_pos
    · by_contra hnot
      have hlt : i₁ < R.oldNode i₀ := lt_of_not_ge hnot
      rw [hnew_zero i₁ hlt] at hpos₁
      exact (lt_irrefl 0) hpos₁
  constructor
  · change i₁ = R.oldNode i₀
    exact hlead_eq
  · change (A'.primary r').coefficient i₁ = (A.primary r).coefficient i₀
    rw [hlead_eq, hcoeff, R.exponent_coordinates]

end Hilbert16.AdditiveA
