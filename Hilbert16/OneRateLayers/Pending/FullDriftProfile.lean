import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.DriftPositiveCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# The full truncated drift on the layer trajectory
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma fastMonomial_layerFastProfile_balanced {S : LayerSpec}
    (q D : ℂ) (w : LayerBoundedPoint S) (μ : LayerFastIndex S) (k : ℕ)
    (hleft : layerLeftCharge S μ = k) (hright : layerRightCharge S μ = k) :
    fastMonomial (layerFastProfile S q D w) μ =
      fastMonomial (Fin.append w.1 w.2.1) μ * Complex.exp (-q) ^ k := by
  classical
  change (∏ i : Fin (S.left.count + S.right.count),
      layerFastProfile S q D w i ^ μ i) =
    (∏ i : Fin (S.left.count + S.right.count),
      Fin.append w.1 w.2.1 i ^ μ i) * Complex.exp (-q) ^ k
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    layerFastProfile, mul_pow, ← Complex.exp_nat_mul, Finset.prod_mul_distrib,
    ← Complex.exp_sum]
  have hleftCharge :
      (∑ i : Fin S.left.count,
        (S.left.weight i : ℂ) * (μ (Fin.castAdd S.right.count i) : ℂ)) = (k : ℂ) := by
    exact_mod_cast hleft
  have hrightCharge :
      (∑ i : Fin S.right.count,
        (S.right.weight i : ℂ) * (μ (Fin.natAdd S.left.count i) : ℂ)) = (k : ℂ) := by
    exact_mod_cast hright
  have hleftExponent :
      (∑ i : Fin S.left.count,
        (μ (Fin.castAdd S.right.count i) : ℂ) *
          (-(S.left.weight i : ℂ) * D)) = -(k : ℂ) * D := by
    calc
      _ = (∑ i : Fin S.left.count,
          -((S.left.weight i : ℂ) * (μ (Fin.castAdd S.right.count i) : ℂ))) * D := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = -(k : ℂ) * D := by rw [Finset.sum_neg_distrib, hleftCharge]
  have hrightExponent :
      (∑ i : Fin S.right.count,
        (μ (Fin.natAdd S.left.count i) : ℂ) *
          (-(S.right.weight i : ℂ) * (q - D))) = -(k : ℂ) * (q - D) := by
    calc
      _ = (∑ i : Fin S.right.count,
          -((S.right.weight i : ℂ) * (μ (Fin.natAdd S.left.count i) : ℂ))) * (q - D) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = -(k : ℂ) * (q - D) := by rw [Finset.sum_neg_distrib, hrightCharge]
  rw [hleftExponent, hrightExponent]
  have hexp :
      Complex.exp (-(k : ℂ) * D) * Complex.exp (-(k : ℂ) * (q - D)) =
        Complex.exp (-q) ^ k := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    ring
  calc
    _ = ((∏ i : Fin S.left.count,
          w.1 i ^ μ (Fin.castAdd S.right.count i)) *
        (∏ i : Fin S.right.count,
          w.2.1 i ^ μ (Fin.natAdd S.left.count i))) *
          (Complex.exp (-(k : ℂ) * D) * Complex.exp (-(k : ℂ) * (q - D))) := by ring
    _ = ((∏ i : Fin S.left.count,
          w.1 i ^ μ (Fin.castAdd S.right.count i)) *
        (∏ i : Fin S.right.count,
          w.2.1 i ^ μ (Fin.natAdd S.left.count i))) * Complex.exp (-q) ^ k := by
      rw [hexp]
    _ = _ := by rw [← Complex.exp_nat_mul]

/- Proof sketch. Unfold `chargeFullDrift`, `chargeDrift`; `Finset.mul_sum`, pull `Complex.exp (-q)` inside the finite `j`-sum and the `tsum` (`tsum_mul_left`), then `Finset.sum_congr`/`tsum_congr` termwise in `μ`. If the condition `chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ` fails both terms are `0`. Otherwise, if `N.drift j μ x = 0` both are `0`; else `N.equations.drift_support j μ x hx` forces `layerImbalance S μ = 0`, so `layerRightCharge S μ = layerLeftCharge S μ =: k` with `1 ≤ k`. Split `fastMonomial` over `Fin.append` (`Fin.prod_univ_add`, `Fin.append_left`, `Fin.append_right`, `mul_pow`, `← Complex.exp_nat_mul`, `Complex.exp_sum`): `fastMonomial (layerFastProfile S q D w) μ = fastMonomial (Fin.append w.1 w.2.1) μ * Complex.exp (-(k:ℂ) * D) * Complex.exp (-(k:ℂ) * (q - D))` and the exponentials combine to `Complex.exp (-q) ^ k = Complex.exp (-q) * Complex.exp (-q) ^ (k - 1)` (`← Complex.exp_add`, `Complex.exp_nat_mul`, `pow_succ` after `k = (k - 1) + 1`). -/
/-- On the actual layer trajectory every retained balanced monomial of charge `k` equals its bounded amplitude monomial times the `k`-th power of the layer exponential, so the full truncated drift is the layer exponential times the reduced drift. -/
theorem chargeFullDrift_layerFastProfile {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
      (4 * N.stateRadius) (4 * N.parameterRadius))
    (q D : ℂ) (w : LayerBoundedPoint S) (h : ℂ) :
    chargeFullDrift N K J x (layerFastProfile S q D w) h =
      Complex.exp (-q) * chargeDrift N K J w x (Complex.exp (-q)) h := by
  classical
  unfold chargeFullDrift chargeDrift
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hinner :
      (∑' μ : LayerFastIndex S,
        if chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ then
          N.drift j μ x * fastMonomial (layerFastProfile S q D w) μ else 0) =
        Complex.exp (-q) * (∑' μ : LayerFastIndex S,
          if chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ then
            N.drift j μ x * fastMonomial (Fin.append w.1 w.2.1) μ *
              Complex.exp (-q) ^ (layerLeftCharge S μ - 1) else 0) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro μ
    by_cases hkeep : chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ
    · simp [hkeep]
      by_cases hzero : N.drift j μ x = 0
      · simp [hzero]
      · have hbal := N.drift_positive_charge j μ x hx hzero
        have hprof := fastMonomial_layerFastProfile_balanced q D w μ
          (layerLeftCharge S μ) rfl hbal.2.symm
        have hpow : layerLeftCharge S μ = (layerLeftCharge S μ - 1) + 1 :=
          (Nat.sub_add_cancel hkeep.2).symm
        rw [hprof]
        conv_lhs => rw [hpow, pow_succ]
        ring
    · simp [hkeep]
  calc
    _ = h ^ j * (Complex.exp (-q) * _ ) := by rw [hinner]
    _ = Complex.exp (-q) * (h ^ j * _) := by ring

end Hilbert16.OneRateLayers
