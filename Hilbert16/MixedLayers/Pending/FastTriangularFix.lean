import Hilbert16.MixedLayers.FastChartDefs
/-!
# Stable values of triangular recursions
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. Write `F k = step^[k] init`. First show, by strong induction on `rank i`,
that `F k i = F k' i` whenever `rank i < k` and `rank i < k'`: for `k = k₀ + 1`,
`F k i = step (F k₀) i` (`Function.iterate_succ_apply'`), and `F k₀`, `F k₀'` agree on all
`j` with `rank j < rank i` by the induction hypothesis, so `hloc` applies. Then
`triangularFix rank step init i = F (rank i + 1) i = step (F (rank i)) i`, and
`F (rank i)` agrees with `triangularFix rank step init` at every `j` with `rank j < rank i`
(both are stable values: `rank j < rank j + 1` and `rank j < rank i`); conclude by `hloc`. -/
/-- The value of a triangular recursion is a fixed point of its step. -/
theorem triangularFix_eq {I α : Type*} (rank : I → ℕ) (step : (I → α) → I → α)
    (init : I → α)
    (hloc : ∀ (f f' : I → α) (i : I), (∀ j, rank j < rank i → f j = f' j) → step f i = step f' i)
    (i : I) : triangularFix rank step init i = step (triangularFix rank step init) i := by
  let F : ℕ → I → α := fun k => (step^[k] init)
  have hstable : ∀ r, ∀ i, rank i = r → ∀ k k', r < k → r < k' → F k i = F k' i := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hir k k' hk hk'
      cases k with
      | zero => omega
      | succ k =>
        cases k' with
        | zero => omega
        | succ k' =>
          change (step^[Nat.succ k] init) i = (step^[Nat.succ k'] init) i
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          apply hloc
          intro j hj
          exact ih (rank j) (by omega) j rfl k k' (by omega) (by omega)
  change (step^[rank i + 1] init) i = step (triangularFix rank step init) i
  rw [Function.iterate_succ_apply']
  change step (F (rank i)) i = step (triangularFix rank step init) i
  apply hloc
  intro j hj
  have h := hstable (rank j) j rfl (rank i) (rank j + 1) hj (by omega)
  simpa [F, triangularFix] using h

end Hilbert16.MixedLayers
