import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:306–325,529–565,742–753`.

For an active summand multiply hweight and hscalar. Split residueBase^(r+1) as one fixed residueBase times residueBase^r. Z.base_paid and lamRoom>=64 make residueBase/(lamRoom*fastComp)<=1/16<=1, so its r-th power can be dropped. Expand ((1+mass)/rho)^Q and the fixed constant definitions. The inactive summand is zero. Nonnegativity follows from Z.prefactor_positive, P.radius_positive and G.majorant_nonnegative. Constants: the displayed majorant is (c*componentPrefactor/rho^Q)*residueBase*(G.majorant/r!)*(1+mass)^Q; no amplitude/room change. -/
theorem mixedSmall_separated_normal_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (lamRoom : ℝ) (hlam : 64 ≤ lamRoom) (P : MixedSmallDiskControl S) (Z : MixedSmallCoefficientBounds S)
    (hweight : ∀ (T : OrderedMixedTree S) x, x ∈ mixedSmallCoefficientRoom G lamRoom →
      ‖T.weight x‖ ≤ G.majorant T / (lamRoom * (1 + 4 / S.fastLower)) ^ T.eventCount)
    (hscalar : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l e,
      ‖mixedSeparatedCoefficient T.cost 0 ν B l e‖ ≤
        (mixedSmallClusterBound S ν : ℝ) * mixedSmallComponentPrefactor S ν *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) *
            ((1 + (T.mass : ℝ)) / mixedSmallRatioRadius S) ^ mixedSmallLaurentOrder S ν e) :
    (∀ ν e (T : OrderedMixedTree S), 0 ≤ mixedSmallSeparatedMajorant G ν e T) ∧
    ∀ ν : ℝ, 0 ≤ ν → ∀ B l e (T : OrderedMixedTree S), ∀ x ∈ mixedSmallCoefficientRoom G lamRoom,
      ‖mixedSmallSeparatedTreeTerm ν B l e T x‖ ≤ mixedSmallSeparatedMajorant G ν e T := by
  have hmajorant0 : ∀ ν e (T : OrderedMixedTree S),
      0 ≤ mixedSmallSeparatedMajorant G ν e T := by
    intro ν e T
    have hG : 0 ≤ G.majorant T := G.majorant_nonnegative T
    have hp : 0 < mixedSmallComponentPrefactor S ν := Z.prefactor_positive ν
    have hrho : 0 < mixedSmallRatioRadius S := P.radius_positive
    have hr : 0 ≤ mixedSmallResidueBase S := by
      unfold mixedSmallResidueBase mixedSmallProductBase pairProductBase
      positivity
    have hF : 0 < (T.eventCount.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos T.eventCount
    unfold mixedSmallSeparatedMajorant mixedSmallSeparatedConstant mixedMassMomentMajorant
    positivity
  refine ⟨hmajorant0, ?_⟩
  intro ν hν B l e T x hx
  by_cases hactive : ν ∈ mixedMainCharges T.cost 0
  · let n : ℕ := T.eventCount
    let m : ℝ := (T.mass : ℝ)
    let q : ℕ := mixedSmallLaurentOrder S ν e
    let r : ℝ := mixedSmallResidueBase S
    let k : ℝ := 1 + 4 / S.fastLower
    let a : ℝ := lamRoom * k
    let c : ℝ := (mixedSmallClusterBound S ν : ℝ)
    let p : ℝ := mixedSmallComponentPrefactor S ν
    let rho : ℝ := mixedSmallRatioRadius S
    let F : ℝ := (T.eventCount.factorial : ℝ)
    let M : ℝ := G.majorant T
    let C : ℝ := ((c * p / rho ^ q) * r) * (M / F * (1 + m) ^ q)
    simp only [mixedSmallSeparatedTreeTerm, if_pos hactive]
    change ‖T.weight x * mixedSeparatedCoefficient T.cost 0 ν B l e‖ ≤ C
    have hk : 0 < k := by
      dsimp [k]
      have hfast := S.fastLower_positive
      positivity
    have ha : 0 < a := by
      dsimp [a]
      exact mul_pos (by linarith [hlam]) hk
    have hr : 0 ≤ r := by
      dsimp [r]
      unfold mixedSmallResidueBase mixedSmallProductBase pairProductBase
      positivity
    have hpaid : r ≤ a := by
      change mixedSmallResidueBase S ≤ lamRoom * (1 + 4 / S.fastLower)
      calc
        mixedSmallResidueBase S ≤ 4 * (1 + 4 / S.fastLower) := Z.base_paid
        _ ≤ lamRoom * (1 + 4 / S.fastLower) := by
          exact mul_le_mul_of_nonneg_right (by linarith [hlam]) hk.le
    have hratio0 : 0 ≤ r / a := div_nonneg hr ha.le
    have hratio1 : r / a ≤ 1 := (div_le_one ha).2 hpaid
    have hM : 0 ≤ M := by
      exact G.majorant_nonnegative T
    have hc : 0 ≤ c := by
      dsimp [c]
      exact Nat.cast_nonneg _
    have hp : 0 < p := Z.prefactor_positive ν
    have hrho : 0 < rho := P.radius_positive
    have hF : 0 < F := by
      dsimp [F]
      exact_mod_cast Nat.factorial_pos T.eventCount
    have hm : 0 ≤ m := by
      dsimp [m]
      exact Nat.cast_nonneg _
    have hweight' : ‖T.weight x‖ ≤ M / a ^ n := by
      simpa [M, a, k, n] using hweight T x hx
    have hscalar' : ‖mixedSeparatedCoefficient T.cost 0 ν B l e‖ ≤
        c * p * (r ^ (n + 1) / F) * ((1 + m) / rho) ^ q := by
      simpa [c, p, r, n, m, F, rho, q] using hscalar ν hν T B l e
    have hfactor_eq :
        M / a ^ n * (c * p * (r ^ (n + 1) / F) * ((1 + m) / rho) ^ q) =
          C * (r / a) ^ n := by
      dsimp [C]
      simp only [div_pow]
      rw [pow_succ]
      field_simp [ne_of_gt ha, ne_of_gt hF, ne_of_gt hrho]
      <;> ring_nf
    have hC : 0 ≤ C := by
      dsimp [C]
      positivity
    have hfactor :
        M / a ^ n * (c * p * (r ^ (n + 1) / F) * ((1 + m) / rho) ^ q) ≤ C := by
      calc
        M / a ^ n * (c * p * (r ^ (n + 1) / F) * ((1 + m) / rho) ^ q) =
            C * (r / a) ^ n := hfactor_eq
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hratio0 hratio1) hC
        _ = C := by rw [mul_one]
    have hweight_nonneg : 0 ≤ M / a ^ n :=
      div_nonneg hM (pow_nonneg ha.le _)
    calc
      ‖T.weight x * mixedSeparatedCoefficient T.cost 0 ν B l e‖ =
          ‖T.weight x‖ * ‖mixedSeparatedCoefficient T.cost 0 ν B l e‖ := norm_mul _ _
      _ ≤ (M / a ^ n) *
            (c * p * (r ^ (n + 1) / F) * ((1 + m) / rho) ^ q) :=
          mul_le_mul hweight' hscalar' (norm_nonneg _) hweight_nonneg
      _ ≤ C := hfactor
  · simpa [mixedSmallSeparatedTreeTerm, hactive] using hmajorant0 ν e T

end Hilbert16.MixedLayers
