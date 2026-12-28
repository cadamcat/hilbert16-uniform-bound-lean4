import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : MixedSpec}

/- Proof sketch. `T.fast_event p` gives a fast coordinate with positive index, so `1 ≤ additiveFastDegree (T.index p)`
(`Finset.single_le_sum`); sum over the `eventCount` events (`Finset.card_fin`, `Finset.sum_le_sum`). -/
/-- Every event carries a fast factor, so the total fast degree is at least the event count. -/
theorem mixedTree_eventCount_le_fastDegree (T : OrderedMixedTree S) :
    T.eventCount ≤ ∑ p, additiveFastDegree (T.index p) := by
  calc
    T.eventCount = ∑ _p : Fin T.eventCount, 1 := by simp
    _ ≤ ∑ p : Fin T.eventCount, additiveFastDegree (T.index p) := by
      apply Finset.sum_le_sum
      intro p hp
      rcases T.fast_event p with ⟨j, hj, hpos⟩ | ⟨j, hj, hpos⟩
      · have hle : T.index p (Fin.castAdd S.right.count j) ≤
            additiveFastDegree (T.index p) := by
          unfold additiveFastDegree
          exact Finset.single_le_sum (fun i hi => Nat.zero_le _) (Finset.mem_univ _)
        omega
      · have hle : T.index p (Fin.natAdd S.left.count j) ≤
            additiveFastDegree (T.index p) := by
          unfold additiveFastDegree
          exact Finset.single_le_sum (fun i hi => Nat.zero_le _) (Finset.mem_univ _)
        omega

end Hilbert16.MixedLayers
