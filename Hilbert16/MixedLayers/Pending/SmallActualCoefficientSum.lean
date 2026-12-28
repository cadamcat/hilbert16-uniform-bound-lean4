import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

private lemma mixedSmall_actualTerm_coefficient_identity {S : MixedSpec}
    (W : MixedSmallRegularComponents S) (ν : ℝ) (hν : 0 ≤ ν) (l q : ℕ)
    (y : ℂ × MixedCoefficientPoint S) (m : ℕ) (T : OrderedMixedTree S) :
    iteratedDeriv q (fun h => mixedSmallActualTerm S ν l (m, T) (h, y)) 0 /
        (q.factorial : ℂ) =
      mixedSmallSeparatedTreeTerm ν (mixedSmallSlopeIndex S ν m) l
        (mixedSmallInverseIndex S ν q) T y.2 * y.1 ^ m := by
  classical
  by_cases hcharge : ν ∈ mixedMainCharges T.cost 0
  · let B := mixedSmallSlopeIndex S ν m
    have hcoef := W.coefficient ν hν T B l q
    calc
      iteratedDeriv q (fun h => mixedSmallActualTerm S ν l (m, T) (h, y)) 0 /
          (q.factorial : ℂ) =
        ((T.weight y.2 * iteratedDeriv q (mixedSmallRegularized S ν T B l) 0) *
          y.1 ^ m) / (q.factorial : ℂ) := by
            simp only [mixedSmallActualTerm, if_pos hcharge,
              iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field]
            ring
      _ = (T.weight y.2 *
          (iteratedDeriv q (mixedSmallRegularized S ν T B l) 0 / (q.factorial : ℂ))) *
          y.1 ^ m := by ring
      _ = mixedSmallSeparatedTreeTerm ν B l
          (mixedSmallInverseIndex S ν q) T y.2 * y.1 ^ m := by
            rw [hcoef]
            simp [mixedSmallSeparatedTreeTerm, mixedSmallInverseIndex, B, hcharge]
  · simp [mixedSmallActualTerm, mixedSmallSeparatedTreeTerm, hcharge]

/-- Source: `08-mixed.tex:691–705,737–753,1166–1183`.

For each tree, W.coefficient and differentiation through constant factors identify its normalized derivative with the ORIGINAL separated tree summand times zeta^m. Analyticity at0 comes from W.analytic and R.zero_mem. N.normal_bound and the geometric sequence give absolute summability on the product index. Apply the justified product-tsum interchange: inner tree sum is mixedTreeSeparatedSum, and the remaining natural sum is exactly DampingSeries at inverseIndex(q).
Constants: integer q-inverseShift is the original Laurent exponent; no derivative of the actual infinite sum is taken. -/
theorem mixedSmall_actualCoefficient_sum {S : MixedSpec} (G : MixedTreeCoefficients S) (lamRoom : ℝ)
    (R : MixedSmallResidueCalculus) (N : MixedSmallNormalCoefficients G lamRoom)
    (W : MixedSmallRegularComponents S) : ∀ ν : ℝ, 0 ≤ ν → ∀ l q y,
    y ∈ mixedSmallDampingRoom G lamRoom →
    Summable (fun i : MixedSmallActualIndex S =>
      iteratedDeriv q (fun h => mixedSmallActualTerm S ν l i (h, y)) 0 / (q.factorial : ℂ)) ∧
    mixedSmallActualCoefficient S ν l q y =
      mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) y := by
  classical
  intro ν hν l q y hy
  rcases hy with ⟨hy₁, hy₂⟩
  let e := mixedSmallInverseIndex S ν q
  let f : MixedSmallActualIndex S → ℂ := fun i =>
    iteratedDeriv q (fun h => mixedSmallActualTerm S ν l i (h, y)) 0 /
      (q.factorial : ℂ)
  have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) := summable_geometric_two
  have hprodTree : Summable (fun p : OrderedMixedTree S × ℕ =>
      mixedSmallSeparatedMajorant G ν e p.1 * (1 / 2 : ℝ) ^ p.2) :=
    (N.majorant_summable ν e).mul_of_nonneg hgeom
      (fun T => N.majorant_nonnegative ν e T) (fun _ => by positivity)
  have hprod : Summable (fun i : MixedSmallActualIndex S =>
      mixedSmallSeparatedMajorant G ν e i.2 * (1 / 2 : ℝ) ^ i.1) := by
    have h := hprodTree.comp_injective
      (i := fun i : MixedSmallActualIndex S => (i.2, i.1))
      (by
        intro a b hab
        exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab))
    exact h
  have hterm (i : MixedSmallActualIndex S) :
      f i = mixedSmallSeparatedTreeTerm ν (mixedSmallSlopeIndex S ν i.1) l e i.2 y.2 *
        y.1 ^ i.1 := by
    simpa [f, e] using
      mixedSmall_actualTerm_coefficient_identity W ν hν l q y i.1 i.2
  have hmajorant (i : MixedSmallActualIndex S) : ‖f i‖ ≤
      mixedSmallSeparatedMajorant G ν e i.2 * (1 / 2 : ℝ) ^ i.1 := by
    rw [hterm, norm_mul, norm_pow]
    have htree := N.normal_bound ν hν (mixedSmallSlopeIndex S ν i.1) l e i.2 y.2 hy₂
    exact mul_le_mul htree
      (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hy₁) i.1)
      (pow_nonneg (norm_nonneg _) _) (N.majorant_nonnegative ν e i.2)
  have hsum : Summable f := Summable.of_norm_bounded hprod hmajorant
  refine ⟨?_, ?_⟩
  · exact hsum
  · change (∑' i : MixedSmallActualIndex S, f i) =
      mixedSmallDampingSeries S ν l e y
    calc
      (∑' i : ℕ × OrderedMixedTree S, f i) =
          ∑' m : ℕ, ∑' T : OrderedMixedTree S, f (m, T) := hsum.tsum_prod
      _ = ∑' m : ℕ,
          mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m) l e y.2 * y.1 ^ m := by
        apply tsum_congr
        intro m
        calc
          (∑' T : OrderedMixedTree S, f (m, T)) =
              ∑' T : OrderedMixedTree S,
                mixedSmallSeparatedTreeTerm ν (mixedSmallSlopeIndex S ν m) l e T y.2 * y.1 ^ m := by
                  apply tsum_congr
                  intro T
                  exact hterm (m, T)
          _ = mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m) l e y.2 *
              y.1 ^ m := by
                rw [tsum_mul_right]
                rfl
      _ = mixedSmallDampingSeries S ν l e y := rfl

end Hilbert16.MixedLayers
