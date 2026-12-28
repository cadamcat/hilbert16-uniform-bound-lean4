import Hilbert16.AdditiveB.ResidualRecursion
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.PrimitiveModels
/-! # The stages of the residual recursion -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Induction on `N`. `N = 0`: both stage entries are `0` and no degree is `< 0`.
Step: `residualStage … (N + 1) = residualStep … N (residualStage … N)`; unfold `residualStep`.
If `additiveFastDegree μ = N`, the entry is by definition `residualTransform … μ`
(resp. `residualDrift … μ`), since `additiveFastDegree μ + 1 = N + 1` (rewrite, `rfl`).
Otherwise the entry is the stage-`N` entry, and the induction hypothesis gives the claim
(`μ < N + 1 ∧ μ ≠ N ↔ μ < N`). -/
/-- After `N` steps the stage contains exactly the actual coefficients of total degree below
`N`, and zeros above. Source: `06-additive.tex:268–272`. -/
theorem residualStage_spec (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ) (N : ℕ)
    (μ : AdditiveFastIndex S) :
    (residualStage S G profileRadius parameterRadius stateRadius upper q R N).1 μ =
        (if additiveFastDegree μ < N then
          residualTransform S G profileRadius parameterRadius stateRadius upper q R μ else 0) ∧
      (residualStage S G profileRadius parameterRadius stateRadius upper q R N).2 μ =
        (if additiveFastDegree μ < N then
          residualDrift S G profileRadius parameterRadius stateRadius upper q R μ else 0) := by
  induction N with
  | zero =>
    have : ¬ additiveFastDegree μ < 0 := Nat.not_lt_zero _
    simp [residualStage, this]
  | succ N ih =>
    obtain ⟨ih1, ih2⟩ := ih
    by_cases h : additiveFastDegree μ = N
    · have h_lt : additiveFastDegree μ < N + 1 := by
        rw [h]
        exact Nat.lt_succ_self N
      have h_tr : (residualStage S G profileRadius parameterRadius stateRadius upper q R (N + 1)).1 μ =
          residualTransform S G profileRadius parameterRadius stateRadius upper q R μ := by
        unfold residualTransform
        rw [h]
      have h_dr : (residualStage S G profileRadius parameterRadius stateRadius upper q R (N + 1)).2 μ =
          residualDrift S G profileRadius parameterRadius stateRadius upper q R μ := by
        unfold residualDrift
        rw [h]
      simp only [h_lt, ↓reduceIte]
      exact ⟨h_tr, h_dr⟩
    · have h_iff : additiveFastDegree μ < N + 1 ↔ additiveFastDegree μ < N := by
        rw [Nat.lt_succ_iff, le_iff_lt_or_eq]
        tauto
      have h1 : (residualStage S G profileRadius parameterRadius stateRadius upper q R (N + 1)).1 μ =
          (residualStage S G profileRadius parameterRadius stateRadius upper q R N).1 μ := by
        dsimp only [residualStage, residualStep]
        split_ifs
        rfl
      have h2 : (residualStage S G profileRadius parameterRadius stateRadius upper q R (N + 1)).2 μ =
          (residualStage S G profileRadius parameterRadius stateRadius upper q R N).2 μ := by
        dsimp only [residualStage, residualStep]
        split_ifs
        rfl
      rw [h1, h2, ih1, ih2]
      rw [if_congr h_iff rfl rfl, if_congr h_iff rfl rfl]
      exact ⟨rfl, rfl⟩

end Hilbert16.AdditiveB
