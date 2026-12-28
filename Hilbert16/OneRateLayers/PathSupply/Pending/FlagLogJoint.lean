import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

/- Proof sketch. As `flagLogVector_contDiff` (PathSupply/Pending/FlagLogSmoothReal.lean) with the
parameter space `ComplexSpace m × ComplexSpace k` in place of `ℝ`, `B := Prod.fst`,
`lam := Prod.snd` (`contDiff_fst`, `contDiff_snd`): induction on `d` shows that
`p ↦ (flagLogStep F p.1 p.2)^[d] 0 i` is `ContDiff ℝ ⊤` for every `i`; the free entry is a
coordinate of `p.2`, the dependent entry `∑ j, c * exp (prev j) + p.1 i`. Conclude at `d = m`. -/
/-- The triangular logarithms are jointly smooth in the backgrounds and free logarithms. -/
theorem contDiff_flagLogVector {m k : ℕ} (F : FlagSignature m k) (i : Fin m) :
    ContDiff ℝ ⊤ (fun p : ComplexSpace m × ComplexSpace k => flagLogVector F p.1 p.2 i) := by
  have hiterate (d : ℕ) (i : Fin m) :
      ContDiff ℝ ⊤ (fun p : ComplexSpace m × ComplexSpace k =>
        (flagLogStep F p.1 p.2)^[d] 0 i) := by
    induction d generalizing i with
    | zero =>
        simpa using (contDiff_const :
          ContDiff ℝ ⊤ (fun _ : ComplexSpace m × ComplexSpace k => (0 : ℂ)))
    | succ d ih =>
        have hstep :
            (fun p : ComplexSpace m × ComplexSpace k =>
              (flagLogStep F p.1 p.2)^[d + 1] 0 i) =
              fun p => flagLogStep F p.1 p.2 ((flagLogStep F p.1 p.2)^[d] 0) i := by
          funext p
          simp only [Function.iterate_succ_apply']
        rw [hstep]
        by_cases hfree : i ∈ Set.range F.freeNode
        · have hfreeSmooth : ContDiff ℝ ⊤
              (fun p : ComplexSpace m × ComplexSpace k => p.2 (Classical.choose hfree)) :=
            (contDiff_pi.1 contDiff_snd) (Classical.choose hfree)
          simpa [flagLogStep, hfree] using hfreeSmooth
        · have hprev (j : Fin m) :
              ContDiff ℝ ⊤ (fun p : ComplexSpace m × ComplexSpace k =>
                (flagLogStep F p.1 p.2)^[d] 0 j) := ih j
          have hsum : ContDiff ℝ ⊤ (fun p : ComplexSpace m × ComplexSpace k =>
              ∑ j : Fin m, (F.coefficient i j : ℂ) *
                Complex.exp (((flagLogStep F p.1 p.2)^[d] 0) j)) := by
            exact ContDiff.sum fun j _ =>
              contDiff_const.mul (Complex.contDiff_exp.comp (hprev j))
          have hbackground : ContDiff ℝ ⊤
              (fun p : ComplexSpace m × ComplexSpace k => p.1 i) :=
            (contDiff_pi.1 contDiff_fst) i
          simpa [flagLogStep, hfree] using hsum.add hbackground
  change ContDiff ℝ ⊤
    (fun p : ComplexSpace m × ComplexSpace k => (flagLogStep F p.1 p.2)^[m] 0 i)
  exact hiterate m i

end Hilbert16.OneRateLayers.PathSupply
