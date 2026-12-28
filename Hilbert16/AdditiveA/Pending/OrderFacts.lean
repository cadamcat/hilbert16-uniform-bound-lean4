import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditivePrimitives.RadialComparison
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.FormalRadialWordJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteResidualOrder
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-! # The reference order and formal jets of empty words -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives
open scoped Topology BigOperators

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} {C : RadialSlowCoefficients A B D}

private theorem complexProfileJet_const_one {m : ℕ} :
    ∀ word : List (Fin m),
      Elimination.complexProfileJet word (fun _ : ComplexSpace m => (1 : ℂ)) =
        fun _ => if word = [] then 1 else 0
  | [] => by
      funext z
      simp [Elimination.complexProfileJet]
  | i :: word => by
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons, complexProfileJet_const_one]
      cases word with
      | nil =>
          funext z
          simp [Hilbert16.AdditivePrimitives.coordDeriv]
      | cons j word =>
          funext z
          simp [Hilbert16.AdditivePrimitives.coordDeriv]

/- Proof sketch. (1) `order_large` (`RadialComparison.lean:76`) with
`comparisonOrder ≤ J` gives `length/2 + 1 ≤ J - β`; since `J ≥ comparisonOrder + 1`, apply it
to `J - 1` (or redo the ceiling estimate) to get `1 + β < J` strictly. (2) `radialWordPartial_self`
(`RadialSlow.lean:399`) holds at every point, so the jet is that of the constant `1`:
`complexProfileJet [] = 1`, and for a nonempty word the `fderiv` of a constant is zero
(`complexProfileJet_zero_fun` after one step, `ResonanceInverse.lean:508`). -/
/-- Every order beyond the reference order is admissible for the residual
integration, and formal jets of empty words are those of the constant one.
Source: `06-additive.tex:986–994`. -/
theorem infiniteOrder_facts :
    (∀ J : ℕ, infiniteOrder A D ≤ J → InfiniteResidualOrder A D J) ∧
    ∀ (k J : ℕ) (word : List (Fin (S.count + 1 + p))) (q t : ℝ) (z : ComplexSpace (S.count + 1 + p)),
      k ≤ length → 1 ≤ J →
      formalRadialWordJet B k k J word q t z = if word = [] then 1 else 0 := by
  constructor
  · intro J hJ
    change comparisonOrder (A := A) (D := D) + 1 ≤ J at hJ
    have hcomp : comparisonOrder (A := A) (D := D) ≤ J - 1 := by omega
    have hJpos : 1 ≤ J := by
      have hcompPos := one_le_comparisonOrder (A := A) (D := D)
      omega
    have hcast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ J)]
      norm_num
    intro i k hik hk word hword
    have hlarge := order_large (A := A) (D := D) hcomp i k hword
    have hlen : 0 ≤ (length : ℝ) / 2 := by positivity
    rw [hcast] at hlarge
    linarith
  · intro k J word q t z hk hJ
    have hpartial : radialWordPartial B k k J q t = fun _ => (1 : ℂ) := by
      funext y
      exact radialWordPartial_self hk hJ q t y
    rw [formalRadialWordJet, hpartial, complexProfileJet_const_one]

end Hilbert16.AdditiveA
