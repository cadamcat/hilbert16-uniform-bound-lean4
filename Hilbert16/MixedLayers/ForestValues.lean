import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ForestCosts
import Hilbert16.MixedLayers.ForestOps
import Hilbert16.MixedLayers.Forests
import Hilbert16.MixedLayers.Pending.ConvolutionAppend
import Hilbert16.MixedLayers.Pending.ConvolutionShift
import Hilbert16.MixedLayers.Pending.ForestCostInsert
import Hilbert16.MixedLayers.Pending.ForestCostLast
import Hilbert16.MixedLayers.Pending.ForestWeightInsert
/-!
# The latest-event recursion of forest values

Inserting a latest event at time `s` adds its left costs to every earlier gap
and appends the final gap `[s, t]`, which carries all right costs and the
`k + 1` root propagators. By the shift and last-gap identities of the
exponential convolution, the value of the new forest is the Duhamel integral of
the event rate times the value of the old forest.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

variable {S : MixedSpec}

theorem MixedForest.actions_insert {r k : ℕ} (slot : Fin (k + 1)) (e : MixedEventLabel S)
    (F : MixedForest S r (k + e.2)) (L W : ℝ) :
    (MixedForest.insert slot e F).actions L W =
      (F.actions L W).map (· + ((mixedLeftCost S false e.1.1 : ℂ) +
          (W : ℂ) / (L : ℂ) * (mixedLeftCost S true e.1.1 : ℂ))) ++
        [((((∑ p, mixedRightCost S false (F.index p)) + mixedRightCost S false e.1.1 : ℚ)) : ℂ) +
          (W : ℂ) / (L : ℂ) * ((((∑ p, mixedRightCost S true (F.index p)) +
            mixedRightCost S true e.1.1 + if S.damped then ((k : ℚ) + 1) else 0 : ℚ)) : ℂ)] := by
  unfold MixedForest.actions
  rw [List.ofFn_succ', List.concat_eq_append, List.map_ofFn]
  congr 1
  · congr 1
    funext g
    simp only [Function.comp, MixedForest.cost_insert_castSucc]
    push_cast
    ring
  · rw [MixedForest.cost_insert_last]

theorem MixedForest.rightAction_insert {r k : ℕ} (slot : Fin (k + 1)) (e : MixedEventLabel S)
    (F : MixedForest S r (k + e.2)) (L W : ℝ) :
    (∑ p, mixedRightAction S L W ((MixedForest.insert slot e F).index p)) =
      (∑ p, mixedRightAction S L W (F.index p)) + mixedRightAction S L W e.1.1 := by
  rw [Fin.sum_univ_castSucc]
  simp [MixedForest.insert, insertIndex]

theorem MixedForest.actions_ne_nil {r k : ℕ} (F : MixedForest S r k) (L W : ℝ) :
    F.actions L W ≠ [] := by
  unfold MixedForest.actions
  simp [List.ofFn_succ]

/-- The latest-event recursion of forest values.
Source: `08-mixed.tex:306–337`. -/
theorem MixedForest.value_insert {r k : ℕ} (slot : Fin (k + 1)) (e : MixedEventLabel S)
    (F : MixedForest S r (k + e.2)) {L W : ℝ} (hL : 0 < L) (x : MixedCoefficientPoint S)
    {t : ℝ} (ht : 0 ≤ t) :
    (MixedForest.insert slot e F).value L W x t =
      ∫ s in (0 : ℝ)..t, (Real.exp (-(((k : ℝ) + 1) * (if S.damped then W else 0) * (t - s))) : ℂ) *
        (mixedEventRate S L W x e s * F.value L W x s) := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hLt : 0 ≤ L * t := mul_nonneg hL.le ht
  unfold MixedForest.value
  rw [MixedForest.weight_insert, MixedForest.rightAction_insert, MixedForest.actions_insert,
    exponentialConvolution_append_singleton _ (by simpa using F.actions_ne_nil L W) _ hLt]
  set lc : ℂ := (mixedLeftCost S false e.1.1 : ℂ) + (W : ℂ) / (L : ℂ) * (mixedLeftCost S true e.1.1 : ℂ)
    with hlc
  set b : ℂ := ((((∑ p, mixedRightCost S false (F.index p)) + mixedRightCost S false e.1.1 : ℚ)) : ℂ) +
    (W : ℂ) / (L : ℂ) * ((((∑ p, mixedRightCost S true (F.index p)) +
      mixedRightCost S true e.1.1 + if S.damped then ((k : ℚ) + 1) else 0 : ℚ)) : ℂ) with hb
  have hsub : (∫ σ in (0 : ℝ)..L * t, exponentialConvolution ((F.actions L W).map (· + lc)) (σ : ℂ) *
      Complex.exp (-b * ((L * t - σ : ℝ) : ℂ))) =
      (L : ℂ) * ∫ s in (0 : ℝ)..t, exponentialConvolution ((F.actions L W).map (· + lc)) ((L * s : ℝ) : ℂ) *
        Complex.exp (-b * ((L * t - L * s : ℝ) : ℂ)) := by
    have := intervalIntegral.smul_integral_comp_mul_left
      (fun σ : ℝ => exponentialConvolution ((F.actions L W).map (· + lc)) (σ : ℂ) *
        Complex.exp (-b * ((L * t - σ : ℝ) : ℂ))) L (a := 0) (b := t)
    simp only [mul_zero] at this
    rw [← this, Complex.real_smul]
  rw [hsub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only
  rw [exponentialConvolution_map_add]
  set R := ∑ p, mixedRightAction S L W (F.index p) with hR
  set c := exponentialConvolution (F.actions L W) ((L * s : ℝ) : ℂ)
  set g := mixedEventCoefficient S e.1.1 e.2 x * fastMonomial (Fin.append x.1 x.2.1) e.1.1
  unfold mixedEventRate
  have hexp : ((Real.exp (-((R + mixedRightAction S L W e.1.1) * (1 - t))) : ℝ) : ℂ) *
      ((L : ℂ) * (Complex.exp (-lc * ((L * s : ℝ) : ℂ)) * c * Complex.exp (-b * ((L * t - L * s : ℝ) : ℂ)))) =
      ((Real.exp (-(((k : ℝ) + 1) * (if S.damped then W else 0) * (t - s))) : ℝ) : ℂ) *
        ((L : ℂ) * ((Real.exp (-(mixedLeftAction S L W e.1.1 * s +
          mixedRightAction S L W e.1.1 * (1 - s))) : ℝ) : ℂ) *
          (((Real.exp (-(R * (1 - s))) : ℝ) : ℂ) * c)) := by
    simp only [Complex.ofReal_exp]
    have key : -((((R + mixedRightAction S L W e.1.1) * (1 - t) : ℝ)) : ℂ) + -lc * ((L * s : ℝ) : ℂ) +
        -b * ((L * t - L * s : ℝ) : ℂ) =
        -(((((k : ℝ) + 1) * (if S.damped then W else 0) * (t - s)) : ℝ) : ℂ) +
          -(((mixedLeftAction S L W e.1.1 * s + mixedRightAction S L W e.1.1 * (1 - s)) : ℝ) : ℂ) +
            -(((R * (1 - s)) : ℝ) : ℂ) := by
      rw [hlc, hb, hR]
      unfold mixedLeftAction mixedRightAction
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
      split_ifs <;> push_cast <;> field_simp <;> ring
    have e1 := congrArg Complex.exp key
    simp only [Complex.exp_add] at e1
    calc _ = (L : ℂ) * c * (Complex.exp (-((((R + mixedRightAction S L W e.1.1) * (1 - t) : ℝ)) : ℂ)) *
          Complex.exp (-lc * ((L * s : ℝ) : ℂ)) * Complex.exp (-b * ((L * t - L * s : ℝ) : ℂ))) := by
          push_cast; ring
      _ = (L : ℂ) * c * (Complex.exp (-(((((k : ℝ) + 1) * (if S.damped then W else 0) * (t - s)) : ℝ) : ℂ)) *
          Complex.exp (-(((mixedLeftAction S L W e.1.1 * s + mixedRightAction S L W e.1.1 * (1 - s)) : ℝ) : ℂ)) *
            Complex.exp (-(((R * (1 - s)) : ℝ) : ℂ))) := by rw [e1]
      _ = _ := by push_cast; ring
  calc F.weight x * g * ((Real.exp (-((R + mixedRightAction S L W e.1.1) * (1 - t))) : ℝ) : ℂ) *
        ((L : ℂ) * (Complex.exp (-lc * ((L * s : ℝ) : ℂ)) * c * Complex.exp (-b * ((L * t - L * s : ℝ) : ℂ))))
      = F.weight x * g * (((Real.exp (-((R + mixedRightAction S L W e.1.1) * (1 - t))) : ℝ) : ℂ) *
        ((L : ℂ) * (Complex.exp (-lc * ((L * s : ℝ) : ℂ)) * c *
          Complex.exp (-b * ((L * t - L * s : ℝ) : ℂ))))) := by ring
    _ = _ := by rw [hexp]; ring

end Hilbert16.MixedLayers
