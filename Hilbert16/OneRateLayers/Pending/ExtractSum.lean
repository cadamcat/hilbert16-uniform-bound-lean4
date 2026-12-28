import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# The extraction as a finite sum
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/- Proof sketch. Unfold `FlagPresentation.extract`; the summand vanishes off `{β | P.Matches j hj α β}` (`if_neg`), so `finsum_eq_sum_of_support_subset` with `hfin.toFinset` (`Set.Finite.mem_toFinset`) and `Finset.sum_congr` with `if_pos` on members. -/
/-- The extracted label function is the finite sum over the matching multi-indices. -/
theorem FlagPresentation.extract_eq_sum (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hfin : {β | P.Matches j hj α β}.Finite) (x : ComplexSpace (n + k)) :
    P.extract j hj α x = ∑ β ∈ hfin.toFinset,
      smallTaylorCoeff P.value (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t := by
  classical
  rw [FlagPresentation.extract]
  rw [finsum_eq_sum_of_support_subset _
    (s := hfin.toFinset) (f := fun β => if P.Matches j hj α β then
      smallTaylorCoeff P.value (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t else 0)]
  · apply Finset.sum_congr rfl
    intro β hβ
    have hmem : P.Matches j hj α β := (Set.Finite.mem_toFinset hfin).mp hβ
    simp only [hmem, ite_true]
  · intro β hβ
    simp only [Function.mem_support] at hβ
    by_contra hmem
    have hnot : ¬ P.Matches j hj α β := fun h => hmem ((Set.Finite.mem_toFinset hfin).mpr h)
    simp only [hnot, ite_false] at hβ
    exact hβ rfl

end Hilbert16.OneRateLayers
