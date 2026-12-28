import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:529–553,737–753`.

Differentiate the finite sum termwise. R.component_analytic at0 follows from R.zero_mem. Apply hshift with p=s-(inner.card+k), justified by O.power_le. Its condition p<=q equals0<=q-s+inner.card+k in the original Laurent selector, and its derivative order is the selector toNat. R.laurent_eq identifies the finite sum with the original separated coefficient.
Constants: integer q-s before conversion to a derivative order; no infinite h-series is differentiated. -/
theorem mixedSmall_regularized_coefficient {S : MixedSpec} (R : MixedSmallResidueCalculus) (O : MixedSmallResidueOrders S)
    (hshift : ∀ (f : ℂ → ℂ), AnalyticAt ℂ f 0 → ∀ p q : ℕ,
      iteratedDeriv q (fun h => h ^ p * f h) 0 / (q.factorial : ℂ) =
        if p ≤ q then iteratedDeriv (q - p) f 0 / ((q - p).factorial : ℂ) else 0) :
    ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l q,
    iteratedDeriv q (mixedSmallRegularized S ν T B l) 0 / (q.factorial : ℂ) =
      mixedSeparatedCoefficient T.cost 0 ν B l ((q : ℤ) - (mixedSmallInverseShift S ν : ℤ)) := by
  classical
  intro ν hν T B l q
  have hderiv :
      iteratedDeriv q (mixedSmallRegularized S ν T B l) 0 =
        ∑ k ∈ Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l),
          iteratedDeriv q
            (fun h => h ^ (mixedSmallInverseShift S ν -
              ((mixedCollisionCluster T.cost 0 ν \
                mixedSlopeGroup T.cost 0 ν B).card + k)) *
              mixedSmallResidueComponent T.cost 0 ν B l k h) 0 := by
    unfold mixedSmallRegularized
    apply iteratedDeriv_fun_sum
    intro k hk
    have ha : AnalyticAt ℂ (mixedSmallResidueComponent T.cost 0 ν B l k) 0 :=
      (R.component_analytic T.cost 0 ν B l k) 0 (R.zero_mem T.cost 0 ν B)
    exact (((analyticAt_id.pow _).mul ha).contDiffAt.of_le le_top)
  calc
    iteratedDeriv q (mixedSmallRegularized S ν T B l) 0 / (q.factorial : ℂ) =
        ∑ k ∈ Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l),
          iteratedDeriv q
            (fun h => h ^ (mixedSmallInverseShift S ν -
              ((mixedCollisionCluster T.cost 0 ν \
                mixedSlopeGroup T.cost 0 ν B).card + k)) *
              mixedSmallResidueComponent T.cost 0 ν B l k h) 0 / (q.factorial : ℂ) := by
      rw [hderiv, ← Finset.sum_div]
    _ = mixedSmallLaurentCoefficient T.cost 0 ν B l
          ((q : ℤ) - (mixedSmallInverseShift S ν : ℤ)) := by
      unfold mixedSmallLaurentCoefficient
      apply Finset.sum_congr rfl
      intro k hk
      let n := (mixedCollisionCluster T.cost 0 ν \
        mixedSlopeGroup T.cost 0 ν B).card
      let m := mixedSmallInverseShift S ν
      let p := m - (n + k)
      let f := mixedSmallResidueComponent T.cost 0 ν B l k
      have hpower : n + k ≤ m :=
        O.power_le ν hν T B l k (Finset.mem_range.mp hk)
      have hp : p + (n + k) = m := by
        dsimp [p]
        exact Nat.sub_add_cancel hpower
      have ha : AnalyticAt ℂ f 0 := by
        dsimp [f]
        exact (R.component_analytic T.cost 0 ν B l k) 0
          (R.zero_mem T.cost 0 ν B)
      let s := ((q : ℤ) - (m : ℤ)) + (n : ℤ) + (k : ℤ)
      have hs : s = (q : ℤ) - (p : ℤ) := by
        dsimp [s, p]
        omega
      have hs_nonneg : 0 ≤ s ↔ p ≤ q := by
        rw [hs]
        omega
      have hs_toNat (hpq : p ≤ q) : s.toNat = q - p := by
        apply (Nat.cast_inj (R := ℤ)).mp
        rw [Int.toNat_of_nonneg (by rw [hs]; omega), hs]
        norm_cast
      have hselector_nonneg :
          (0 ≤ (q : ℤ) - (m : ℤ) + (n : ℤ) + (k : ℤ)) ↔ p ≤ q := by
        change 0 ≤ s ↔ p ≤ q
        exact hs_nonneg
      have hselector_toNat (hpq : p ≤ q) :
          ((q : ℤ) - (m : ℤ) + (n : ℤ) + (k : ℤ)).toNat = q - p := by
        change s.toNat = q - p
        exact hs_toNat hpq
      have hexponent : mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \
            mixedSlopeGroup T.cost 0 ν B).card + k) = p := by
        rfl
      rw [hexponent, hshift f ha p q]
      by_cases hpq : p ≤ q
      · have hs0 := hselector_nonneg.mpr hpq
        have hidx := hselector_toNat hpq
        simp [f, m, n, hpq, hs0, hidx]
      · have hs0 : ¬ (0 ≤ (q : ℤ) - (m : ℤ) + (n : ℤ) + (k : ℤ)) :=
          fun hs0 => hpq (hselector_nonneg.mp hs0)
        simp [m, n, hpq, hs0]
    _ = mixedSeparatedCoefficient T.cost 0 ν B l
          ((q : ℤ) - (mixedSmallInverseShift S ν : ℤ)) :=
      R.laurent_eq T.cost 0 ν B l _

end Hilbert16.MixedLayers
