import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

/- Proof sketch. As `chartLogIterate_analyticAt` (PathSupply/Pending/ChartLogSmooth.lean) with
`ContDiff ℝ (⊤ : ℕ∞)` in place of analyticity: induction on `d` shows that
`u ↦ (flagLogStep F (B u) (lam u))^[d] 0 i` is `ContDiff ℝ (⊤ : ℕ∞)` for every `i`. Base: constant.
Step (`Function.iterate_succ_apply'`, split the `dite`): a free entry is `u ↦ lam u l`
(`contDiff_pi.1 hlam l`); a dependent entry is `∑ j, c * exp (prev j) + B u i`
(`ContDiff.sum`, `contDiff_const.mul`, `Complex.contDiff_exp.comp`, `contDiff_pi.1 hB i`).
Conclude at `d = m`. -/
/-- Triangular logarithms of smooth real-parameter backgrounds and free logarithms
are smooth in the parameter. -/
theorem flagLogVector_contDiff {m k : ℕ} (F : FlagSignature m k) {B : ℝ → ComplexSpace m}
    {lam : ℝ → ComplexSpace k} (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hlam : ContDiff ℝ (⊤ : ℕ∞) lam) (i : Fin m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u => flagLogVector F (B u) (lam u) i) := by
  have hiterate (d : ℕ) (i : Fin m) :
      ContDiff ℝ (⊤ : ℕ∞) (fun u => (flagLogStep F (B u) (lam u))^[d] 0 i) := by
    induction d generalizing i with
    | zero =>
        simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0 : ℂ)))
    | succ d ih =>
        have hstep :
            (fun u : ℝ => (flagLogStep F (B u) (lam u))^[d + 1] 0 i) =
              fun u => flagLogStep F (B u) (lam u)
                ((flagLogStep F (B u) (lam u))^[d] 0) i := by
          funext u
          simp only [Function.iterate_succ_apply']
        rw [hstep]
        by_cases hfree : i ∈ Set.range F.freeNode
        · have hfreeSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => lam u (Classical.choose hfree)) :=
            (contDiff_pi.1 hlam) (Classical.choose hfree)
          simpa [flagLogStep, hfree] using hfreeSmooth
        · have hprev (j : Fin m) :
              ContDiff ℝ (⊤ : ℕ∞)
                (fun u : ℝ => (flagLogStep F (B u) (lam u))^[d] 0 j) := ih j
          have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ =>
              ∑ j : Fin m, (F.coefficient i j : ℂ) *
                Complex.exp (((flagLogStep F (B u) (lam u))^[d] 0) j)) := by
            exact ContDiff.sum fun j _ =>
              contDiff_const.mul (Complex.contDiff_exp.comp (hprev j))
          have hbackground : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => B u i) :=
            (contDiff_pi.1 hB) i
          simpa [flagLogStep, hfree] using hsum.add hbackground
  change ContDiff ℝ (⊤ : ℕ∞) (fun u => (flagLogStep F (B u) (lam u))^[m] 0 i)
  exact hiterate m i

end Hilbert16.OneRateLayers.PathSupply
