import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.TreeMajorant
/-!
# Scaling the amplitude room of an ordered-tree majorant
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- Proof sketch. Unfold `mixedTreeMajorant`; `λ ^ T.eventCount = ∏ e, λ`
(`Finset.prod_const`, `Fintype.card_fin`) and `Finset.prod_mul_distrib` reduce to one
event. There `(8 * (λ * a) / R) ^ d = λ ^ d * (8 * a / R) ^ d` (`mul_pow`) and
`λ ≤ λ ^ d` because `1 ≤ λ` and `1 ≤ d`; `d = additiveFastDegree (T.index e) ≥ 1`
because `T.fast_event e` gives a positive coordinate (`Finset.single_le_sum`).
All other factors are nonnegative (`S.field.bound_positive`, `S.stateRadius_positive`,
`S.fastLower_positive`, `S.profileRadius_positive`); use `Finset.prod_le_prod`. -/
/-- Enlarging the amplitude room by a factor `λ ≥ 1` gains at least `λ` per event,
since every event carries a fast factor. -/
theorem mixedTreeMajorant_mul_pow_le (S : MixedSpec) {amplitude inputRadius l : ℝ}
    (ha : 0 ≤ amplitude) (hi : 0 ≤ inputRadius) (hl : 1 ≤ l) (T : OrderedMixedTree S) :
    mixedTreeMajorant S amplitude inputRadius T * l ^ T.eventCount ≤
      mixedTreeMajorant S (l * amplitude) inputRadius T := by
  have hdegree (e : Fin T.eventCount) :
      1 ≤ additiveFastDegree (T.index e) := by
    rcases T.fast_event e with ⟨j, _, hpos⟩ | ⟨j, _, hpos⟩
    · have hle : T.index e (Fin.castAdd S.right.count j) ≤
          additiveFastDegree (T.index e) := by
        unfold additiveFastDegree
        exact Finset.single_le_sum (f := T.index e)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    · have hle : T.index e (Fin.natAdd S.left.count j) ≤
          additiveFastDegree (T.index e) := by
        unfold additiveFastDegree
        exact Finset.single_le_sum (f := T.index e)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
  have hlpow (d : ℕ) (hd : 1 ≤ d) : l ≤ l ^ d := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [hk, pow_succ]
    calc
      l = 1 * l := by ring
      _ ≤ l ^ k * l :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ hl) (by linarith)
      _ = l ^ Nat.succ k := by rw [pow_succ]
  have hx : 0 ≤ 8 * amplitude / S.profileRadius :=
    div_nonneg (by positivity) S.profileRadius_positive.le
  have hscale : 8 * (l * amplitude) / S.profileRadius =
      l * (8 * amplitude / S.profileRadius) := by ring
  have hmon (e : Fin T.eventCount) :
      l * (8 * amplitude / S.profileRadius) ^
          additiveFastDegree (T.index e) ≤
        (8 * (l * amplitude) / S.profileRadius) ^
          additiveFastDegree (T.index e) := by
    rw [hscale]
    calc
      l * (8 * amplitude / S.profileRadius) ^ additiveFastDegree (T.index e)
          ≤ l ^ additiveFastDegree (T.index e) *
              (8 * amplitude / S.profileRadius) ^ additiveFastDegree (T.index e) :=
            mul_le_mul_of_nonneg_right (hlpow _ (hdegree e))
              (pow_nonneg hx _)
      _ = (l * (8 * amplitude / S.profileRadius)) ^
            additiveFastDegree (T.index e) := by rw [mul_pow]
  let A : ℝ := (4 * inputRadius) ^ T.inputCount *
    (1 + 4 / S.fastLower) ^ T.eventCount
  let K : Fin T.eventCount → ℝ := fun e =>
    S.field.bound * (8 * amplitude / S.profileRadius) ^
      additiveFastDegree (T.index e) *
      (2 / S.stateRadius) ^ (T.children e).length
  let K' : Fin T.eventCount → ℝ := fun e =>
    S.field.bound * (8 * (l * amplitude) / S.profileRadius) ^
      additiveFastDegree (T.index e) *
      (2 / S.stateRadius) ^ (T.children e).length
  have hinput : 0 ≤ 4 * inputRadius := by positivity
  have hrate : 0 ≤ 1 + 4 / S.fastLower := by
    have hdiv : 0 ≤ 4 / S.fastLower :=
      div_nonneg (by norm_num) S.fastLower_positive.le
    linarith
  have hstate : 0 ≤ 2 / S.stateRadius :=
    div_nonneg (by norm_num) S.stateRadius_positive.le
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (pow_nonneg hinput _) (pow_nonneg hrate _)
  have hKnonneg (e : Fin T.eventCount) : 0 ≤ K e := by
    dsimp [K]
    exact mul_nonneg
      (mul_nonneg S.field.bound_positive.le (pow_nonneg hx _))
      (pow_nonneg hstate _)
  have hK (e : Fin T.eventCount) : l * K e ≤ K' e := by
    have hc : 0 ≤ (2 / S.stateRadius) ^ (T.children e).length := by
      exact pow_nonneg hstate _
    have hcoef : 0 ≤ S.field.bound *
        (2 / S.stateRadius) ^ (T.children e).length :=
      mul_nonneg S.field.bound_positive.le hc
    dsimp [K, K']
    calc
      l * (S.field.bound * (8 * amplitude / S.profileRadius) ^
          additiveFastDegree (T.index e) *
          (2 / S.stateRadius) ^ (T.children e).length) =
          (S.field.bound * (2 / S.stateRadius) ^ (T.children e).length) *
            (l * (8 * amplitude / S.profileRadius) ^
              additiveFastDegree (T.index e)) := by ring
      _ ≤ (S.field.bound * (2 / S.stateRadius) ^
            (T.children e).length) *
            (8 * (l * amplitude) / S.profileRadius) ^
              additiveFastDegree (T.index e) :=
        mul_le_mul_of_nonneg_left (hmon e) hcoef
      _ = S.field.bound * (8 * (l * amplitude) / S.profileRadius) ^
            additiveFastDegree (T.index e) *
          (2 / S.stateRadius) ^ (T.children e).length := by ring
  have hpowprod : l ^ T.eventCount = ∏ _e : Fin T.eventCount, l := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod : (∏ e : Fin T.eventCount, l * K e) =
      (∏ _e : Fin T.eventCount, l) * (∏ e, K e) := by
    rw [Finset.prod_mul_distrib]
  change A * (∏ e, K e) * l ^ T.eventCount ≤ A * (∏ e, K' e)
  calc
    A * (∏ e, K e) * l ^ T.eventCount =
        A * ∏ e : Fin T.eventCount, (l * K e) := by
      rw [hpowprod, hprod]
      ring
    _ ≤ A * (∏ e, K' e) := by
      apply mul_le_mul_of_nonneg_left _ hA
      refine Finset.prod_le_prod₀ (fun e _ => ?_) (fun e _ => hK e)
      exact mul_nonneg (by linarith) (hKnonneg e)

end Hilbert16.MixedLayers
