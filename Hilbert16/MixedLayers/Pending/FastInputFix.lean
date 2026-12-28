import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.FastTriangularFix
import Hilbert16.MixedLayers.Pending.ProductCongrStrict
/-!
# The input coefficients solve their triangular equation
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma fastTaylor_zero (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension) (j : ℕ) :
    fastTaylor S η 0 j = 0 := by
  simp [fastTaylor, fastField]

private lemma jointFront_jointIndex_sub (S : MixedSpec) (μ : MixedFastIndex S) (m : ℕ)
    (ν : Fin (S.left.count + S.right.count + 1) → ℕ) :
    jointFront S (jointIndex S μ m - ν) = μ - jointFront S ν := by
  funext i
  dsimp [jointIndex, jointFront]
  rw [Fin.append_left]

private lemma jointFront_le_of_le_jointIndex (S : MixedSpec) (μ : MixedFastIndex S) (m : ℕ)
    {ν : Fin (S.left.count + S.right.count + 1) → ℕ} (hν : ν ≤ jointIndex S μ m) :
    jointFront S ν ≤ μ := by
  intro i
  have h := hν (Fin.castAdd 1 i)
  dsimp [jointFront, jointIndex] at h ⊢
  rw [Fin.append_left] at h
  exact h

private lemma additiveFastDegree_lt_of_le_and_sub_ne_zero {n : ℕ}
    {μ ν : Fin n → ℕ} (hle : ν ≤ μ) (hne : μ - ν ≠ 0) :
    additiveFastDegree ν < additiveFastDegree μ := by
  have hcoord : ∃ i, ν i < μ i := by
    by_contra hn
    apply hne
    funext i
    have hle_i := hle i
    have : ¬ (ν i < μ i) := fun hlt => hn ⟨i, hlt⟩
    have : (μ - ν) i = 0 := by
      rw [Pi.sub_apply]
      omega
    exact this
  obtain ⟨i, hi⟩ := hcoord
  unfold additiveFastDegree
  apply Finset.sum_lt_sum
  · intro j _
    exact hle j
  · exact ⟨i, Finset.mem_univ i, hi⟩

/- Proof sketch. Unfold `fastInputCoeff` and apply `triangularFix_eq` with rank
`p ↦ additiveFastDegree p.1`. Locality of `fastInputStep S c η` at `(μ, m)`: the guarded
cases are constant; otherwise only `fastInputRhs` reads `h`, through the product at
`jointIndex S μ m`. Apply `mixedCoefficientProduct_congr_right`: if
`fastTaylor S η (jointFront S ρ) (jointLast S ρ) ≠ 0` for `ρ = jointIndex S μ m - ν`, then
`jointFront S ρ ≠ 0` (row `0` of `fastField` is the zero function, so `fastTaylor S η 0 j = 0`),
hence `jointFront S ν ≤ μ`, `jointFront S ν ≠ μ`, and
`additiveFastDegree (jointFront S ν) < additiveFastDegree μ`. (`jointFront S (jointIndex S μ m)
= μ`: `Fin.append_left`.) -/
/-- The input coefficients are a fixed point of the input step. -/
theorem fastInputCoeff_fix (S : MixedSpec) (c : ℂ) (η : ComplexSpace S.ordinaryDimension)
    (μ : MixedFastIndex S) (m : ℕ) :
    fastInputCoeff S c η μ m =
      fastInputStep S c η (fun p => fastInputCoeff S c η p.1 p.2) (μ, m) := by
  change triangularFix (fun p => additiveFastDegree p.1) (fastInputStep S c η) 0 (μ, m) =
    fastInputStep S c η (triangularFix (fun p => additiveFastDegree p.1) (fastInputStep S c η) 0) (μ, m)
  apply triangularFix_eq
  intro f f' ⟨μ, m⟩ hloc
  by_cases hzero : μ = 0 ∨ (m = 0 ∧ mixedChartImbalance S μ = 0)
  · simp [fastInputStep, hzero]
  · have hstep : fastInputStep S c η f (μ, m) =
        fastInputRhs S η (fun μ m => f (μ, m)) μ m /
          ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * c) := by
      simp [fastInputStep, hzero]
    have hstep' : fastInputStep S c η f' (μ, m) =
        fastInputRhs S η (fun μ m => f' (μ, m)) μ m /
          ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * c) := by
      simp [fastInputStep, hzero]
    rw [hstep, hstep']
    congr 1
    unfold fastInputRhs
    congr 1
    apply mixedCoefficientProduct_congr_right
    intro ν hν ha
    have hfront_sub : jointFront S (jointIndex S μ m - ν) ≠ 0 := by
      intro hz
      apply ha
      rw [hz]
      exact fastTaylor_zero S η (jointLast S (jointIndex S μ m - ν))
    rw [jointFront_jointIndex_sub] at hfront_sub
    have hle : jointFront S ν ≤ μ := jointFront_le_of_le_jointIndex S μ m hν
    have hlt : additiveFastDegree (jointFront S ν) < additiveFastDegree μ :=
      additiveFastDegree_lt_of_le_and_sub_ne_zero hle hfront_sub
    have hf : f (jointFront S ν, jointLast S ν + 1) = f' (jointFront S ν, jointLast S ν + 1) :=
      hloc (jointFront S ν, jointLast S ν + 1) hlt
    dsimp only
    rw [hf]

end Hilbert16.MixedLayers
