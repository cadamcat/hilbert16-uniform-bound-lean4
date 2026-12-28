import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
/-!
# Free entries of the triangular logarithm system
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m k : ℕ}

/- Proof sketch. `flagLogStep F B lam L (F.freeNode l) = lam l` for every `L` (the `dite` is positive at `⟨l, rfl⟩`; `Classical.choose` returns `l` by injectivity of `F.freeNode`, `OrderEmbedding.injective`). Since `m ≥ 1` when `Fin k` is nonempty (`F.freeNode l : Fin m`), write `m = m' + 1` and use `Function.iterate_succ_apply'`. -/
/-- Free nodes of the triangular logarithm system take the given free logarithms. -/
theorem flagLogVector_free (F : FlagSignature m k) (B : ComplexSpace m) (lam : ComplexSpace k)
    (l : Fin k) : flagLogVector F B lam (F.freeNode l) = lam l := by
  classical
  have hstep (L : Fin m → ℂ) :
      flagLogStep F B lam L (F.freeNode l) = lam l := by
    have hmem : F.freeNode l ∈ Set.range F.freeNode := ⟨l, rfl⟩
    rw [flagLogStep, dif_pos hmem]
    congr 1
    apply F.freeNode.injective
    exact Classical.choose_spec hmem
  have hm : 0 < m := by
    exact Nat.lt_of_le_of_lt (Nat.zero_le (F.freeNode l).val) (F.freeNode l).isLt
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  change (flagLogStep F B lam)^[m' + 1] 0 (F.freeNode l) = lam l
  rw [Function.iterate_succ_apply']
  exact hstep ((flagLogStep F B lam)^[m'] 0)

end Hilbert16.OneRateLayers
