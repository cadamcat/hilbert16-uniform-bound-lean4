import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.BackgroundEnvelope
import Hilbert16.FlagSequences.HeightBounds
import Hilbert16.FlagSequences.UniformBackgrounds
/-!
# Uniform separation below a fixed higher free scale

Selected distinct height blocks are separated by every finite exponential
iterate. A finite envelope for a lower reevaluated scale therefore remains
negligible relative to an unchanged higher free scale.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Distinct selected height blocks separate even a fixed exponential
iterate of the lower original scale by a vanishing ratio. -/
theorem different_height_iterate_ratio {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (hA : HeightSeparated A) (i j : Fin m)
    (hij : i < j) (hdifferent : ¬ SameHeight A i j) (N : ℕ) :
    Tendsto (fun q => (Real.exp^[N]) (A.scale q j) / A.scale q i) atTop (𝓝 0) := by
  rcases hA i j hij with hsame | hfar
  · exact (hdifferent hsame).elim
  let X : ℕ → ℝ := fun q => (Real.exp^[N]) (A.scale q j)
  have hX : Tendsto X atTop atTop := tendsto_exp_iterate (A.diverges j) N
  have hexp : Tendsto (fun q => Real.exp (X q) / X q) atTop atTop := by
    simpa only [Function.comp_def, pow_one] using (Real.tendsto_exp_div_pow_atTop 1).comp hX
  have hsmall : Tendsto (fun q => X q / Real.exp (X q)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hexp
  have hdenom : ∀ᶠ q in atTop, Real.exp (X q) ≤ A.scale q i := by
    simpa only [X, Function.iterate_succ_apply'] using (hfar (N + 1)).mono (fun _ h => h.le)
  apply squeeze_zero' ?_ ?_ hsmall
  · filter_upwards [hX.eventually_ge_atTop 0] with q hq
    exact div_nonneg hq (A.positive q i).le
  · filter_upwards [hX.eventually_ge_atTop 0, hdenom] with q hq hd
    exact div_le_div_of_nonneg_left hq (Real.exp_pos _) hd

/-- A lower current scale is uniformly negligible compared with a fixed
higher original scale from a different selected height block.
Source: 02-flags.tex:223–230. -/
theorem different_height_variation_ratio {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (V : RealBackgroundVariation A) (hA : HeightSeparated A)
    (i j : Fin m) (hij : i < j) (hdifferent : ¬ SameHeight A i j)
    (M : ℝ) (hM : 0 ≤ M) :
    Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 j / A.scale t.1 i)
      (backgroundVariationFilter m M) (𝓝 0) := by
  have hsmall := (different_height_iterate_ratio A hA i j hij hdifferent
    (2 * (m - j.val))).comp (background_time_tendsto m M)
  apply squeeze_zero' ?_ ?_ hsmall
  · exact Eventually.of_forall fun t => div_nonneg (V.positive t.1 t.2 j).le (A.positive t.1 i).le
  · filter_upwards [background_exponential_envelope A V M hM j] with t ht
    exact div_le_div_of_nonneg_right ht (A.positive t.1 i).le

/-- Every later current scale remains uniformly negligible relative to an
old free scale in a saturated height-selected flag. This includes later
dependent nodes from distinct height blocks. Source: 02-flags.tex:223–231. -/
theorem variation_free_before {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (V : RealBackgroundVariation A) (hA : Saturated A)
    (i : Fin m) (hi : i ∈ Set.range F.freeNode) (j : Fin m) (hij : i < j)
    (M : ℝ) (hM : 0 ≤ M) :
    Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 j / V.scale t.1 t.2 i)
      (backgroundVariationFilter m M) (𝓝 0) := by
  by_cases hj : j ∈ Set.range F.freeNode
  · exact variation_free_separated V i j hi hj hij M
  · have hdifferent : ¬ SameHeight A i j := by
      intro hsame
      have hji := (hA.2 j i hj hi ⟨hsame.2, hsame.1⟩).1
      exact (lt_asymm hij hji)
    simp only [variation_free_value V i hi]
    exact different_height_variation_ratio A V hA.1 i j hij hdifferent M hM

#print axioms different_height_iterate_ratio
#print axioms different_height_variation_ratio
#print axioms variation_free_before

end Hilbert16.FlagSequences
