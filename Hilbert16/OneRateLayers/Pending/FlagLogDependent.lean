import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
/-!
# Dependent entries of the triangular logarithm system
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m k : ℕ}

private theorem flagLogStep_iterate_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (lam : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagLogStep F B lam)^[d + 1] 0 i = (flagLogStep F B lam)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      omega
  | succ d ih =>
      intro i hi
      let T := flagLogStep F B lam
      have hleft : (T^[d + 1 + 1] 0) i = T (T^[d + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = T (T^[d] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      change flagLogStep F B lam (T^[d + 1] 0) i =
        flagLogStep F B lam (T^[d] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagLogStep, hfree]
      · simp only [flagLogStep, dif_neg hfree]
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · have hzero := F.triangular i j hji
          simp [hzero]
        · have hij : i < j := lt_of_not_ge hji
          have hdj : m - d ≤ j.val := by
            have hval : i.val < j.val := by
              simpa only [Fin.lt_def] using hij
            omega
          rw [ih j hdj]

/- Proof sketch. Let `T := flagLogStep F B lam`. Claim by induction on `d`: for every `i` with `m - d ≤ i.val`, `T^[d+1] 0 i = T^[d] 0 i` (a dependent node uses only `j` with `i < j` since `F.triangular i j : j ≤ i → coefficient i j = 0`; free nodes are constant after one step). Hence `T^[m+1] 0 = T^[m] 0`, i.e. `T (flagLogVector) = flagLogVector`; evaluate at the dependent `i` (negative branch of the `dite`). -/
/-- Dependent nodes satisfy the exact triangular formula in the later nodes. -/
theorem flagLogVector_dependent (F : FlagSignature m k) (B : ComplexSpace m) (lam : ComplexSpace k)
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagLogVector F B lam i =
      ∑ j, (F.coefficient i j : ℂ) * Complex.exp (flagLogVector F B lam j) + B i := by
  have hstable : ∀ j : Fin m,
      (flagLogStep F B lam)^[m + 1] 0 j = (flagLogStep F B lam)^[m] 0 j := by
    intro j
    exact flagLogStep_iterate_stable F B lam m j (by simp)
  have hfixed : flagLogStep F B lam (flagLogVector F B lam) = flagLogVector F B lam := by
    funext j
    simpa only [flagLogVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagLogVector, flagLogStep, dif_neg hi] using hcoord.symm

end Hilbert16.OneRateLayers
