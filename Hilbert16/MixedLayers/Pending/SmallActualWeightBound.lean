import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

private theorem mixedSmall_actualTerm_norm_from_bounds {S : MixedSpec}
    (G : MixedTreeCoefficients S) (lamRoom : ℝ)
    (N : MixedSmallNormalCoefficients G lamRoom) (Z : MixedSmallCoefficientBounds S)
    (ν : ℝ) (m : ℕ) (T : OrderedMixedTree S) (x : MixedCoefficientPoint S)
    (z f : ℂ)
    (hweight : ‖T.weight x‖ ≤ G.majorant T /
      (lamRoom * (1 + 4 / S.fastLower)) ^ T.eventCount)
    (hregularized : ‖f‖ ≤ mixedSmallRegularizedBound S ν T)
    (hslow : ‖z‖ ≤ (1 / 2 : ℝ)) :
    ‖(T.weight x * f) * z ^ m‖ ≤ mixedSmallActualMajorant G ν (m, T) := by
  let r : ℝ := mixedSmallResidueBase S
  let k : ℝ := 1 + 4 / S.fastLower
  let a : ℝ := lamRoom * k
  let c : ℝ := mixedSmallClusterBound S ν
  let p : ℝ := mixedSmallComponentPrefactor S ν
  let F : ℝ := (T.eventCount.factorial : ℝ)
  let M : ℝ := G.majorant T
  change ‖(T.weight x * f) * z ^ m‖ ≤ (c * p * r) * (M / F) * (1 / 2 : ℝ) ^ m
  have hk : 0 < k := by
    dsimp [k]
    have hfast := S.fastLower_positive
    positivity
  have ha : 0 < a := by
    dsimp [a]
    exact mul_pos (by linarith [N.factor_large]) hk
  have hr : 0 ≤ r := by
    dsimp [r]
    unfold mixedSmallResidueBase mixedSmallProductBase pairProductBase
    positivity
  have hpaid : r ≤ a := by
    dsimp [a, k, r]
    calc
      mixedSmallResidueBase S ≤ 4 * (1 + 4 / S.fastLower) := Z.base_paid
      _ ≤ lamRoom * (1 + 4 / S.fastLower) := by
        exact mul_le_mul_of_nonneg_right (by linarith [N.factor_large] : 4 ≤ lamRoom) hk.le
  have hq0 : 0 ≤ r / a := div_nonneg hr ha.le
  have hq1 : r / a ≤ 1 := (div_le_one ha).2 hpaid
  have hM : 0 ≤ M := by
    dsimp [M]
    exact G.majorant_nonnegative T
  have hc : 0 ≤ c := by
    dsimp [c]
    exact Nat.cast_nonneg _
  have hp : 0 < p := by
    dsimp [p]
    exact Z.prefactor_positive ν
  have hF : 0 < F := by
    dsimp [F]
    exact_mod_cast Nat.factorial_pos T.eventCount
  have hweight' : ‖T.weight x‖ ≤ M / a ^ T.eventCount := by
    simpa [M, a, k] using hweight
  have hregularized' : ‖f‖ ≤ c * (p * (r ^ (T.eventCount + 1) / F)) := by
    simpa [mixedSmallRegularizedBound, c, p, r, F] using hregularized
  have hreg_nonneg : 0 ≤ c * (p * (r ^ (T.eventCount + 1) / F)) := by
    positivity
  have hfactor_eq :
      M / a ^ T.eventCount * (c * (p * (r ^ (T.eventCount + 1) / F))) =
        (c * p * r) * (M / F) * (r / a) ^ T.eventCount := by
    rw [div_pow]
    rw [pow_succ]
    field_simp [ne_of_gt ha, ne_of_gt hF]
    <;> ring
  have hfactor :
      M / a ^ T.eventCount * (c * (p * (r ^ (T.eventCount + 1) / F))) ≤
        (c * p * r) * (M / F) := by
    rw [hfactor_eq]
    calc
      (c * p * r) * (M / F) * (r / a) ^ T.eventCount ≤
          (c * p * r) * (M / F) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1)
          (mul_nonneg (mul_nonneg (mul_nonneg hc hp.le) hr) (div_nonneg hM hF.le))
      _ = (c * p * r) * (M / F) := by rw [mul_one]
  have hslowpow : ‖z‖ ^ m ≤ (1 / 2 : ℝ) ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) hslow m
  have hbound_nonneg : 0 ≤ M / a ^ T.eventCount * (c * (p * (r ^ (T.eventCount + 1) / F))) :=
    mul_nonneg (div_nonneg hM (pow_nonneg ha.le _)) hreg_nonneg
  calc
    ‖(T.weight x * f) * z ^ m‖ = (‖T.weight x‖ * ‖f‖) * ‖z‖ ^ m := by
      rw [norm_mul, norm_mul, norm_pow]
    _ ≤ (M / a ^ T.eventCount * (c * (p * (r ^ (T.eventCount + 1) / F)))) * ‖z‖ ^ m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hweight' hregularized'
          (norm_nonneg _) (div_nonneg hM (pow_nonneg ha.le _)))
        (pow_nonneg (norm_nonneg _) _)
    _ ≤ (M / a ^ T.eventCount * (c * (p * (r ^ (T.eventCount + 1) / F)))) * (1 / 2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left hslowpow hbound_nonneg
    _ ≤ ((c * p * r) * (M / F)) * (1 / 2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hfactor (pow_nonneg (by norm_num) _)

/-- Source: `08-mixed.tex:306–325,562–565,691–705,724–753`.

Use W.cone_bound or W.disk_bound, and hweight on the ordinary room. Z.base_paid and N.factor_large make residueBase/(lamRoom*(1+4/fastLower))<=1. Thus the event factor is paid, leaving c*pref*base*G.majorant/r!. The slow-exponential power contributes at most(1/2)^m. Split the static main-charge condition.
Constants: same majorant on sector and shrinking disk; hweight explicitly supplied, no change to original tree weights. -/
theorem mixedSmall_actualTerm_bound {S : MixedSpec} (G : MixedTreeCoefficients S) (lamRoom : ℝ)
    (N : MixedSmallNormalCoefficients G lamRoom) (Z : MixedSmallCoefficientBounds S)
    (W : MixedSmallRegularComponents S)
    (hweight : ∀ (T : OrderedMixedTree S) x, x ∈ mixedSmallCoefficientRoom G lamRoom →
      ‖T.weight x‖ ≤ G.majorant T / (lamRoom * (1 + 4 / S.fastLower)) ^ T.eventCount) :
    (∀ ν : ℝ, 0 ≤ ν → ∀ l i w, w ∈ mixedSmallActualRoom G lamRoom →
      ‖mixedSmallActualTerm S ν l i w‖ ≤ mixedSmallActualMajorant G ν i) ∧
    (∀ ν : ℝ, 0 ≤ ν → ∀ l i y, y ∈ mixedSmallDampingRoom G lamRoom → ∀ h,
      ‖h‖ ≤ mixedSmallRatioRadius S / (1 + (i.2.mass : ℝ)) →
      ‖mixedSmallActualTerm S ν l i (h, y)‖ ≤ mixedSmallActualMajorant G ν i) := by
  constructor
  · intro ν hν l i w hw
    rcases i with ⟨m, T⟩
    rcases hw with ⟨hh, hy⟩
    rcases hy with ⟨hz, hx⟩
    have hmajorant_nonneg : 0 ≤ mixedSmallActualMajorant G ν (m, T) := by
      unfold mixedSmallActualMajorant mixedSmallActualScale
      have hc : 0 ≤ (mixedSmallClusterBound S ν : ℝ) := Nat.cast_nonneg _
      have hp := (Z.prefactor_positive ν).le
      have hr : 0 ≤ mixedSmallResidueBase S := by
        unfold mixedSmallResidueBase mixedSmallProductBase pairProductBase
        positivity
      have hG := G.majorant_nonnegative T
      have hF : 0 < (T.eventCount.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      positivity
    by_cases hcharge : ν ∈ mixedMainCharges T.cost 0
    · let B := mixedSmallSlopeIndex S ν m
      by_cases hgroup : (mixedSlopeGroup T.cost 0 ν B).Nonempty
      · have hregularized := W.cone_bound ν hν T B l w.1 hh
        have hweight' := hweight T w.2.2 hx
        have hslow : ‖w.2.1‖ ≤ (1 / 2 : ℝ) := le_of_lt hz
        simpa [mixedSmallActualTerm, hcharge, B] using
          (mixedSmall_actualTerm_norm_from_bounds G lamRoom N Z ν m T w.2.2 w.2.1
            (mixedSmallRegularized S ν T B l w.1) hweight' hregularized hslow)
      · have hgroup_empty : mixedSlopeGroup T.cost 0 ν B = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hgroup
        simpa [mixedSmallActualTerm, hcharge, mixedSmallRegularized, hgroup_empty, B] using
          hmajorant_nonneg
    · simpa [mixedSmallActualTerm, hcharge] using hmajorant_nonneg
  · intro ν hν l i y hy h hdisk
    rcases i with ⟨m, T⟩
    rcases hy with ⟨hz, hx⟩
    have hmajorant_nonneg : 0 ≤ mixedSmallActualMajorant G ν (m, T) := by
      unfold mixedSmallActualMajorant mixedSmallActualScale
      have hc : 0 ≤ (mixedSmallClusterBound S ν : ℝ) := Nat.cast_nonneg _
      have hp := (Z.prefactor_positive ν).le
      have hr : 0 ≤ mixedSmallResidueBase S := by
        unfold mixedSmallResidueBase mixedSmallProductBase pairProductBase
        positivity
      have hG := G.majorant_nonnegative T
      have hF : 0 < (T.eventCount.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      positivity
    by_cases hcharge : ν ∈ mixedMainCharges T.cost 0
    · let B := mixedSmallSlopeIndex S ν m
      have hregularized := W.disk_bound ν hν T B l h hdisk
      have hweight' := hweight T y.2 hx
      have hslow : ‖y.1‖ ≤ (1 / 2 : ℝ) := le_of_lt hz
      simpa [mixedSmallActualTerm, hcharge, B] using
        (mixedSmall_actualTerm_norm_from_bounds G lamRoom N Z ν m T y.2 y.1
          (mixedSmallRegularized S ν T B l h) hweight' hregularized hslow)
    · simpa [mixedSmallActualTerm, hcharge] using hmajorant_nonneg

end Hilbert16.MixedLayers
