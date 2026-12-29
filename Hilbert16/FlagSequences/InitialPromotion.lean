import Hilbert16.FlagSequences.FreeNodeCounts
import Hilbert16.FlagSequences.OrdinaryRemoval
import Hilbert16.FlagSequences.PromotionLog
/-!
# Initial insertion of a vanishing ordinary coordinate

Linear elimination inserts its negative logarithm, and analytic exponential
substitution consumes the original ordinary slot. The insertion retains all
old free scales and creates no new dependent scale.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Actual promotion data before saturation of the newly inserted free
residual. Source: 02-flags.tex:159–188. -/
structure InitialOrdinaryPromotion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (coordinate : Fin n) extends FlagExtension A where
  old_free : ∀ i, i ∈ Set.range F.freeNode → oldNode i ∈ Set.range signature.freeNode
  dependent_origin : ∀ i, i ∉ Set.range signature.freeNode →
    ∃ a, a ∉ Set.range F.freeNode ∧ oldNode a = i
  dimension_balance : ordinaryCount + freeCount = n + k
  retainedOrdinary : {i : Fin n // i ≠ coordinate} ↪ Fin ordinaryCount
  retained_values : ∀ q i, flag.ordinary q (retainedOrdinary i) =
    A.ordinary (subsequence q) i.val
  exponent : Space scaleCount
  first : Fin scaleCount
  first_positive : 0 < exponent first
  before_first : ∀ i, i < first → exponent i = 0
  residualLinear : Space ordinaryCount →L[ℝ] ℝ
  residualConstant : ℝ
  logarithm : ∀ q, -Real.log |A.ordinary (subsequence q) coordinate| =
    (∑ i, exponent i * flag.sequence.scale q i) +
      (residualLinear (flag.ordinary q) + residualConstant)

/-- The logarithmic identity gives the exact signed exponential recovery. -/
theorem InitialOrdinaryPromotion.recovery {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {coordinate : Fin n}
    (E : InitialOrdinaryPromotion A coordinate) (sign : Bool)
    (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate) (q : ℕ) :
    A.ordinary (E.subsequence q) coordinate = lateralSign sign * Real.exp
      (-(∑ i, E.exponent i * E.flag.sequence.scale q i) -
        (E.residualLinear (E.flag.ordinary q) + E.residualConstant)) := by
  rw [sub_eq_add_neg, ← neg_add, ← E.logarithm]
  exact (signed_exponential_recovery sign _ (hsign _)).symm

/-- The retained old ordinary slots embed after adding a residual slot and
removing the consumed slot. -/
def promotedRetainedOrdinary {n : ℕ} (coordinate : Fin (n + 1)) :
    {i : Fin (n + 1) // i ≠ coordinate} ↪ Fin (n + 1) where
  toFun i := otherOrdinaryEquiv coordinate.castSucc ⟨i.val.castSucc, by
    intro h
    exact i.property (Fin.ext (congrArg (fun j : Fin ((n + 1) + 1) => j.val) h))⟩
  inj' := by
    intro a b h
    have hab := (otherOrdinaryEquiv coordinate.castSucc).injective h
    exact Subtype.ext (Fin.ext (congrArg (fun i => i.val.val) hab))

@[simp] theorem promotedRetainedOrdinary_values {n : ℕ} (coordinate : Fin (n + 1))
    (i : {i : Fin (n + 1) // i ≠ coordinate}) :
    coordinate.castSucc.succAbove (promotedRetainedOrdinary coordinate i) = i.val.castSucc :=
  otherOrdinaryEquiv_values _ _

end Hilbert16.FlagSequences
