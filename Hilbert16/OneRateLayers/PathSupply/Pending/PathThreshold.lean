import Hilbert16.PackageProofs.PathEstimates.Construction.CxBoundary
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Uniform
import Hilbert16.PackageProofs.PathEstimates.HorizontalPhase
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Shift
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
import Hilbert16.PackageProofs.RetainedContours.Construction.StartRestrictedGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodUnique
import Mathlib.Data.NNReal.Basic
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/- Proof sketch. Take the list `L₁ ++ L₂ ++ L₃ ++ L₄` (all thresholds `0`): `L₁ = (List.finRange m).map
fun j => (.logarithm j, 0)`, `L₂` the speeds, `L₃ = ((List.finRange m ×ˢ List.finRange m).filter
fun p => p.1 < p.2).map fun p => (.add (.logarithm p.1) (.mul (.constant (-1)) (.logarithm p.2)), 0)`,
`L₄` the same with `.speed` (use `List.product`/`List.flatMap`, `List.mem_finRange`). Divergence along `P`:
`.logarithm j` is `H.diverges j`, `.speed j` is `H.rate_diverges j`; a log gap evaluates to
`L_i u + -1 * L_j u`, use `H.gap_diverges i j` (`simp [RateExpression.eval]`, `ring_nf`); a speed gap is
`≥ (L_i - L_j)/2` for `start < u` by `(H.gaps i j u hij hu).1`, so it diverges by
`tendsto_atTop_mono'` with `(H.gap_diverges i j hij).atTop_div_const two_pos` and
`eventually_gt_atTop start`. -/
/-- The standard comparisons of one path with estimates: logarithms, speeds and
their gaps, all diverging along the path. -/
theorem exists_pathThreshold {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimates P D N width start) :
    ∃ T : RateThreshold m,
      (∀ j : Fin m, ∃ e ∈ T.comparisons, e.1 = .logarithm j) ∧
      (∀ j : Fin m, ∃ e ∈ T.comparisons, e.1 = .speed j) ∧
      (∀ i j : Fin m, i < j → ∃ e ∈ T.comparisons,
        e.1 = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))) ∧
      (∀ i j : Fin m, i < j → ∃ e ∈ T.comparisons,
        e.1 = .add (.speed i) (.mul (.constant (-1)) (.speed j))) ∧
      ∀ e ∈ T.comparisons, Tendsto (e.1.eval P) atTop atTop := by
  let L : List (RateExpression m × ℝ) :=
    (List.finRange m).map (fun j => (RateExpression.logarithm j, (0 : ℝ))) ++
    (List.finRange m).map (fun j => (RateExpression.speed j, (0 : ℝ))) ++
    (List.finRange m).flatMap (fun i => ((List.finRange m).filter (fun j => decide (i < j))).map
      fun j => (RateExpression.add (RateExpression.logarithm i)
        (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.logarithm j)), (0 : ℝ))) ++
    (List.finRange m).flatMap (fun i => ((List.finRange m).filter (fun j => decide (i < j))).map
      fun j => (RateExpression.add (RateExpression.speed i)
        (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.speed j)), (0 : ℝ)))
  refine ⟨⟨L⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(RateExpression.logarithm j, 0), by simp [L], rfl⟩
  · intro j
    exact ⟨(RateExpression.speed j, 0), by simp [L], rfl⟩
  · intro i j hij
    exact ⟨(RateExpression.add (RateExpression.logarithm i)
      (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.logarithm j)), 0),
      by simp [L, hij], rfl⟩
  · intro i j hij
    exact ⟨(RateExpression.add (RateExpression.speed i)
      (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.speed j)), 0),
      by simp [L, hij], rfl⟩
  · intro e he
    rcases List.mem_append.1 he with he | hD
    · rcases List.mem_append.1 he with he | hC
      · rcases List.mem_append.1 he with hA | hB
        · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA
          exact H.diverges j
        · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hB
          exact H.rate_diverges j
      · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hC
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
        have hij : i < j := of_decide_eq_true (List.mem_filter.1 hj).2
        refine Tendsto.congr (fun u => ?_) (H.gap_diverges i j hij)
        simp only [RateExpression.eval]
        ring
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hD
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      have hij : i < j := of_decide_eq_true (List.mem_filter.1 hj).2
      refine tendsto_atTop_mono' atTop ?_ ((H.gap_diverges i j hij).atTop_div_const two_pos)
      filter_upwards [eventually_gt_atTop start] with u hu
      simp only [RateExpression.eval]
      linarith [(H.gaps i j u hij hu).1]

end Hilbert16.OneRateLayers.PathSupply
