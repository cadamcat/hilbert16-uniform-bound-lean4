import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastJointDefs
import Hilbert16.MixedLayers.Pending.AnalyticCongr
import Hilbert16.MixedLayers.Pending.CompositionCongr
import Hilbert16.MixedLayers.Pending.FastFiberOneInverseSlopeGerm
import Hilbert16.MixedLayers.Pending.FastFiberOneSeries
import Hilbert16.MixedLayers.Pending.FastGraphInverseSlopeGerm
import Hilbert16.MixedLayers.Pending.FastInputCoeffEquation
import Hilbert16.MixedLayers.Pending.FastSeedSeries
import Hilbert16.MixedLayers.Pending.FastUnitConstants
import Hilbert16.MixedLayers.Pending.FieldTaylorAnalytic
import Hilbert16.MixedLayers.Pending.ImbalanceDegreeBound
import Hilbert16.MixedLayers.Pending.OperationAnalytic
import Hilbert16.MixedLayers.Pending.ProductAnalytic
import Hilbert16.MixedLayers.Pending.ProductCongr
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open MvPolynomial

private abbrev FastFiberGermPoint (S : MixedSpec) :=
  ℂ × (ℂ × FastEndpointOrdinaryPoint S)

private def inverseSlopeReducedFiberGerm (S : MixedSpec)
    (one graph : MixedFastIndex S → FastFiberGermPoint S → ℂ)
    (prev : ℕ → MixedFastIndex S → FastFiberGermPoint S → ℂ)
    (m : ℕ) (μ : MixedFastIndex S) (q : FastFiberGermPoint S) : ℂ :=
  mixedCoefficientProduct
    (fun ν => mixedCoefficientAnalytic (fun w : ℂ => w⁻¹) (fun κ => one κ q) ν)
    (fun ν => mixedFiberComposition S
      (fun κ v => mixedChartField S q.2.2.2 κ v)
      (fun ν => graph ν q)
      (fun k ν => if k < m then prev k ν q else 0) m ν) μ *
    (q.1 / ((q.1 * (mixedChartImbalance S μ : ℂ)) - ((m - 1 : ℕ) : ℂ) +
      ((m - 1 : ℕ) : ℂ) * q.1 * q.2.1))

private def inverseSlopeFiberStageGerm (S : MixedSpec)
    (one graph : MixedFastIndex S → FastFiberGermPoint S → ℂ) :
    ℕ → ℕ → MixedFastIndex S → FastFiberGermPoint S → ℂ
  | 0 => fun _ _ _ => 0
  | m + 1 => Function.update (inverseSlopeFiberStageGerm S one graph m) (m + 1)
      (if m = 0 then one else fun μ q =>
        mixedCoefficientProduct (fun ν => one ν q)
          (fun ν => inverseSlopeReducedFiberGerm S one graph
            (inverseSlopeFiberStageGerm S one graph m) (m + 1) ν q) μ)

private theorem inverseSlopeFiber_radius_mono (S : MixedSpec) (c : ℝ) (hc : 0 < c)
    {ν μ : MixedFastIndex S} (hν : ν ≤ μ) :
    c / ((additiveFastDegree μ : ℝ) + 1) ≤
      c / ((additiveFastDegree ν : ℝ) + 1) := by
  have hdeg : additiveFastDegree ν ≤ additiveFastDegree μ := by
    unfold additiveFastDegree
    exact Finset.sum_le_sum fun i _ => hν i
  have hdeg' : (additiveFastDegree ν : ℝ) ≤ (additiveFastDegree μ : ℝ) := by
    exact_mod_cast hdeg
  have hνpos : 0 < (additiveFastDegree ν : ℝ) + 1 := by positivity
  have hμpos : 0 < (additiveFastDegree μ : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hμpos hνpos]
  nlinarith

private theorem inverseSlopeFiber_divisor_ne (S : MixedSpec) {c : ℝ}
    (hc : 0 < c) (hcquarter : c ≤ 1 / 4)
    (hcLambda : c * (fastImbalanceSize S : ℝ) ≤ 1 / 2)
    {μ ν : MixedFastIndex S} (hν : ν ≤ μ) {z z' : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)))
    (hz' : z' ∈ Metric.ball (0 : ℂ) 1) (m : ℕ) (hm : 2 ≤ m) :
    z * (mixedChartImbalance S ν : ℂ) - ((m - 1 : ℕ) : ℂ) +
      ((m - 1 : ℕ) : ℂ) * z * z' ≠ 0 := by
  let D : ℕ := additiveFastDegree μ
  let Λ : ℝ := fastImbalanceSize S
  have hdegree : (additiveFastDegree ν : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (show additiveFastDegree ν ≤ additiveFastDegree μ from by
      unfold additiveFastDegree
      exact Finset.sum_le_sum fun i _ => hν i)
  have hDelta : ‖(mixedChartImbalance S ν : ℂ)‖ ≤ Λ * (additiveFastDegree ν : ℝ) := by
    simpa [Λ, imbW, mixedChartImbalance, mixedChartLeftCharge, mixedChartRightCharge] using
      (norm_imbW_le_degree S ν)
  have hznorm : ‖z‖ < c / ((D : ℝ) + 1) := by
    simpa [D] using Metric.mem_ball.mp hz
  have hdenpos : 0 < (D : ℝ) + 1 := by positivity
  have hfrac : (D : ℝ) / ((D : ℝ) + 1) ≤ 1 := by
    apply (div_le_one₀ hdenpos).2
    linarith
  have hcLambda' : 0 ≤ c * Λ := by positivity
  have hsmall : ‖z * (mixedChartImbalance S ν : ℂ)‖ ≤ 1 / 2 := by
    have hcalc : (c / ((D : ℝ) + 1)) * (Λ * (D : ℝ)) =
        (c * Λ) * ((D : ℝ) / ((D : ℝ) + 1)) := by
      field_simp [ne_of_gt hdenpos]
      <;> ring
    calc
      _ = ‖z‖ * ‖(mixedChartImbalance S ν : ℂ)‖ := norm_mul _ _
      _ ≤ (c / ((D : ℝ) + 1)) * (Λ * (D : ℝ)) := by
        apply mul_le_mul hznorm.le _ (norm_nonneg _) (by positivity)
        exact hDelta.trans (mul_le_mul_of_nonneg_left hdegree (by positivity))
      _ = (c * Λ) * ((D : ℝ) / ((D : ℝ) + 1)) := hcalc
      _ ≤ (c * Λ) * 1 := mul_le_mul_of_nonneg_left hfrac hcLambda'
      _ ≤ 1 / 2 := by simpa [Λ] using hcLambda
  have hz'Norm : ‖z'‖ < 1 := by simpa using Metric.mem_ball.mp hz'
  have hsmall' : ‖z * z'‖ ≤ 1 / 4 := by
    have hradius : c / ((D : ℝ) + 1) ≤ c := by
      apply (div_le_iff₀ hdenpos).2
      have hD : 0 ≤ (D : ℝ) := by positivity
      nlinarith
    calc
      _ = ‖z‖ * ‖z'‖ := norm_mul _ _
      _ ≤ (c / ((D : ℝ) + 1)) * 1 := by
        apply mul_le_mul hznorm.le hz'Norm.le (norm_nonneg _) (by positivity)
      _ ≤ c := by simpa using hradius
      _ ≤ 1 / 4 := hcquarter
  have hn : 1 ≤ m - 1 := by omega
  have hnreal : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hn
  let den := z * (mixedChartImbalance S ν : ℂ) - ((m - 1 : ℕ) : ℂ) +
    ((m - 1 : ℕ) : ℂ) * z * z'
  have htriangle : ((m - 1 : ℕ) : ℝ) ≤ ‖den‖ +
      ‖z * (mixedChartImbalance S ν : ℂ) + ((m - 1 : ℕ) : ℂ) * z * z'‖ := by
    have heq : (((m - 1 : ℕ) : ℂ)) =
        (z * (mixedChartImbalance S ν : ℂ) + ((m - 1 : ℕ) : ℂ) * z * z') - den := by
      dsimp [den]
      ring
    have hnorm := norm_sub_le
      (z * (mixedChartImbalance S ν : ℂ) + ((m - 1 : ℕ) : ℂ) * z * z') den
    rw [← heq] at hnorm
    simpa [add_comm] using hnorm
  have hsmallden : ‖z * (mixedChartImbalance S ν : ℂ) +
      ((m - 1 : ℕ) : ℂ) * z * z'‖ ≤ 1 / 2 + ((m - 1 : ℕ) : ℝ) / 4 := by
    calc
      _ ≤ ‖z * (mixedChartImbalance S ν : ℂ)‖ +
          ‖((m - 1 : ℕ) : ℂ) * z * z'‖ := norm_add_le _ _
      _ ≤ 1 / 2 + ((m - 1 : ℕ) : ℝ) / 4 := by
        have hnormfactor : ‖((m - 1 : ℕ) : ℂ) * z * z'‖ =
            ((m - 1 : ℕ) : ℝ) * ‖z * z'‖ := by
          rw [norm_mul]
          simp
          ring
        rw [hnormfactor]
        exact add_le_add hsmall (by nlinarith [mul_le_mul_of_nonneg_left hsmall' (by positivity :
          0 ≤ ((m - 1 : ℕ) : ℝ))])
  have hpos : 0 < ‖den‖ := by
    nlinarith [htriangle, hsmallden, hnreal]
  exact norm_pos_iff.mp hpos

private theorem mixedCoefficientAnalytic_zero_uniform {n : ℕ} (f : ℂ → ℂ)
    (a : (Fin n → ℕ) → ℂ) :
    mixedCoefficientAnalytic f a (0 : Fin n → ℕ) = f (a 0) := by
  have hidx : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
    ext i
    simp
  rw [mixedCoefficientAnalytic, hidx, ← MvPolynomial.constantCoeff_eq]
  simp [additiveFastDegree]

private theorem finiteFastPolynomial_constantCoeff_uniform {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℂ) :
    MvPolynomial.constantCoeff (finiteFastPolynomial N c) = c 0 := by
  rw [MvPolynomial.constantCoeff_eq, Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
  simp
  congr 1

private theorem mixedCoefficientProduct_zero_uniform {n : ℕ}
    (a b : (Fin n → ℕ) → ℂ) :
    mixedCoefficientProduct a b (0 : Fin n → ℕ) = a 0 * b 0 := by
  have hidx : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
    ext i
    simp
  rw [mixedCoefficientProduct, hidx, ← MvPolynomial.constantCoeff_eq]
  simp [additiveFastDegree, finiteFastPolynomial_constantCoeff_uniform]

private theorem mixedStateComposition_zero_uniform (S : MixedSpec)
    (F : MixedFastIndex S → ℂ → ℂ) (φ : MixedFastIndex S → ℂ) (hφ : φ 0 = 0) :
    mixedStateComposition S F φ 0 = F 0 0 := by
  classical
  have hdegree : additiveFastDegree (0 : MixedFastIndex S) = 0 := by
    simp [additiveFastDegree]
  have hidx : Finsupp.equivFunOnFinite.symm (0 : MixedFastIndex S) = 0 := by
    ext i
    simp
  rw [mixedStateComposition, hdegree, hidx, ← MvPolynomial.constantCoeff_eq]
  rw [MvPolynomial.map_eval₂Hom]
  have hsubs : (fun i : Fin (S.left.count + S.right.count + 1) =>
      MvPolynomial.constantCoeff
        (if h : i.val < S.left.count + S.right.count then
          MvPolynomial.X ⟨i.val, h⟩ else finiteFastPolynomial 0 φ)) = 0 := by
    funext i
    by_cases hi : i.val < S.left.count + S.right.count
    · simp [hi]
    · simp [hi, finiteFastPolynomial_constantCoeff_uniform, hφ]
  rw [hsubs]
  simp [mixedStateTaylorPolynomial, finiteFastPolynomial_constantCoeff_uniform]
  have hzero : (fun i : Fin (S.left.count + S.right.count) => (0 : ℕ)) =
      (0 : MixedFastIndex S) := by
    funext i
    rfl
  rw [hzero]

private theorem fastGraph_zero_uniform (S : MixedSpec) (x : MixedChartParameter S) :
    fastGraph S 0 x = 0 := by
  change fastGraphCoeff S x.1 x.2.2 0 = 0
  simp [fastGraphCoeff, triangularFix, Function.iterate_succ_apply', fastGraphStep]

private theorem fastInputCoeff_zero_uniform (S : MixedSpec) (c : ℂ)
    (η : ComplexSpace S.ordinaryDimension) (m : ℕ) :
    fastInputCoeff S c η 0 m = 0 := by
  simp [fastInputCoeff, triangularFix, Function.iterate_succ_apply', fastInputStep]

private theorem fastInputLog_zero_uniform (S : MixedSpec) (x : MixedChartParameter S)
    (v : ℂ) : fastInputLog S 0 (x, v) = 0 := by
  simp [fastInputLog, fastInputCoeff_zero_uniform]

private theorem fastInputUnit_zero_uniform (S : MixedSpec) (x : MixedChartParameter S)
    (v : ℂ) : mixedInputUnit (fastInputLog S) x v 0 = 1 := by
  rw [mixedInputUnit, mixedCoefficientAnalytic_zero_uniform]
  rw [fastInputLog_zero_uniform]
  simp

private theorem fastInputGraph_zero_uniform (S : MixedSpec) (x : MixedChartParameter S) :
    fastInputGraph S x 0 = 1 := by
  unfold fastInputGraph
  have hφ : fastGraphCoeff S x.1 x.2.2 0 = 0 := by
    simpa [fastGraph] using fastGraph_zero_uniform S x
  change mixedStateComposition S (fun κ v => mixedInputUnit (fastInputLog S) x v κ)
    (fastGraphCoeff S x.1 x.2.2) 0 = 1
  rw [mixedStateComposition_zero_uniform S _ _ hφ]
  exact fastInputUnit_zero_uniform S x 0

private theorem fastLinearLog_zero_uniform (S : MixedSpec) (x : MixedChartParameter S) :
    fastLinearLog S x 0 = 0 := by
  simp [fastLinearLog, mixedChartImbalance, mixedChartLeftCharge, mixedChartRightCharge,
    mixedLeftCost, mixedRightCost]

private theorem fastLinearSeed_zero_uniform (S : MixedSpec) (x : MixedChartParameter S) :
    fastLinearSeed S x 0 = 1 := by
  rw [fastLinearSeed, mixedCoefficientAnalytic_zero_uniform, fastLinearLog_zero_uniform]
  simp

private theorem fastLinearDefect_zero_uniform (S : MixedSpec) (x : MixedChartParameter S) :
    fastLinearDefect S x 0 = 1 := by
  rw [fastLinearDefect, mixedCoefficientProduct_zero_uniform,
    fastInputGraph_zero_uniform, fastLinearSeed_zero_uniform]
  norm_num

private theorem fastFiberOne_zero_uniform (S : MixedSpec) (x : MixedChartParameter S) :
    fastFiberOne S 0 x = 1 := by
  rw [fastFiberOne, mixedCoefficientProduct_zero_uniform]
  have hbal : mixedChartImbalance S (0 : MixedFastIndex S) = 0 := by
    simp [mixedChartImbalance, mixedChartLeftCharge, mixedChartRightCharge,
      mixedLeftCost, mixedRightCost]
  simp [fastBalancedReciprocal, hbal, mixedCoefficientAnalytic_zero_uniform,
    fastLinearDefect_zero_uniform, fastLinearSeed_zero_uniform]

private def fiberLastSubst_uniform {n : ℕ} (T : MvPolynomial (Fin (n + 1)) ℂ) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := fun i =>
  if h : i.val < n then MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ else T

private theorem fiber_eval₂_monomial_uniform {n : ℕ} (T : MvPolynomial (Fin (n + 1)) ℂ)
    (ν : Fin (n + 1) →₀ ℕ) (c : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C (fiberLastSubst_uniform T)
      (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial (ν.erase (Fin.last n)) c * T ^ ν (Fin.last n) := by
  classical
  let f := ν.erase (Fin.last n)
  have hmon : MvPolynomial.monomial f c =
      MvPolynomial.C c * ∏ i : Fin n,
        MvPolynomial.X (Fin.castSucc i) ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    rw [Fin.prod_univ_castSucc]
    simp [f, Fin.castSucc_ne_last]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C (fiberLastSubst_uniform T)
        (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin n,
          MvPolynomial.X (Fin.castSucc i) ^ ν (Fin.castSucc i)) *
            T ^ ν (Fin.last n) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
      rw [Finsupp.prod_fintype ν
        (fun i e => fiberLastSubst_uniform T i ^ e) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp [fiberLastSubst_uniform]
      ac_rfl
    _ = MvPolynomial.monomial f c * T ^ ν (Fin.last n) := by rw [← hmon]

private theorem fiber_coeff_pow_congr_uniform {n : ℕ}
    (T T' : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ)
    (hT : ∀ a : Fin n →₀ ℕ, a ≤ m → T.coeff a = T'.coeff a) :
    ∀ k (a : Fin n →₀ ℕ), a ≤ m → (T ^ k).coeff a = (T' ^ k).coeff a := by
  classical
  intro k
  induction k with
  | zero =>
      intro a ha
      simp
  | succ k ih =>
      intro a ha
      rw [pow_succ, MvPolynomial.coeff_mul, pow_succ, MvPolynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hpadd : p.1 + p.2 = a := by
        simpa only [Finset.HasAntidiagonal.mem_antidiagonal] using hp
      have hp1 : p.1 ≤ a := by rw [← hpadd]; exact le_add_right le_rfl
      have hp2 : p.2 ≤ a := by rw [← hpadd]; exact le_add_left le_rfl
      rw [ih p.1 (hp1.trans ha), hT p.2 (hp2.trans ha)]

private theorem fiber_eval₂_coeff_congr_uniform {n : ℕ}
    (W W' T T' : MvPolynomial (Fin (n + 1)) ℂ) (m : Fin (n + 1) →₀ ℕ)
    (hW : ∀ ν : Fin (n + 1) →₀ ℕ,
      ν.erase (Fin.last n) ≤ m → W.coeff ν = W'.coeff ν)
    (hT : ∀ a : Fin (n + 1) →₀ ℕ, a ≤ m → T.coeff a = T'.coeff a) :
    (MvPolynomial.eval₂Hom MvPolynomial.C (fiberLastSubst_uniform T) W).coeff m =
      (MvPolynomial.eval₂Hom MvPolynomial.C (fiberLastSubst_uniform T') W').coeff m := by
  classical
  let U := W.support ∪ W'.support
  have hWsum : W = ∑ ν ∈ U, MvPolynomial.monomial ν (W.coeff ν) := by
    calc
      W = ∑ ν ∈ W.support, MvPolynomial.monomial ν (W.coeff ν) := W.as_sum
      _ = ∑ ν ∈ U, MvPolynomial.monomial ν (W.coeff ν) := by
        apply Finset.sum_subset Finset.subset_union_left
        intro ν hν hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
  have hW'sum : W' = ∑ ν ∈ U, MvPolynomial.monomial ν (W'.coeff ν) := by
    calc
      W' = ∑ ν ∈ W'.support, MvPolynomial.monomial ν (W'.coeff ν) := W'.as_sum
      _ = ∑ ν ∈ U, MvPolynomial.monomial ν (W'.coeff ν) := by
        apply Finset.sum_subset (by
          intro ν hν
          exact Finset.mem_union_right _ hν)
        intro ν hν hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
  rw [hWsum, hW'sum, map_sum, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro ν hν
  let f := ν.erase (Fin.last n)
  by_cases hf : f ≤ m
  · have hpow := fiber_coeff_pow_congr_uniform T T' m hT (ν (Fin.last n))
      (m - f) (by exact tsub_le_self)
    rw [fiber_eval₂_monomial_uniform, fiber_eval₂_monomial_uniform,
      MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
    simp [f, hf, hpow, hW ν hf]
  · rw [fiber_eval₂_monomial_uniform, fiber_eval₂_monomial_uniform,
      MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
    simp [f, hf]

private theorem mixedStateTaylorPolynomial_coeff_formula_uniform (S : MixedSpec)
    (F : MixedFastIndex S → ℂ → ℂ) (N : ℕ)
    (a : Fin (S.left.count + S.right.count + 1) →₀ ℕ) :
    (mixedStateTaylorPolynomial S F N).coeff a =
      if ∑ i, a i ≤ N then
        iteratedDeriv (a (Fin.last (S.left.count + S.right.count)))
          (F (fun i => a (Fin.castAdd 1 i))) 0 /
            ((a (Fin.last (S.left.count + S.right.count))).factorial : ℂ)
      else 0 := by
  simp [mixedStateTaylorPolynomial, Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]

private theorem mixedFiberPolynomial_coeff_formula_uniform (S : MixedSpec)
    (φ : MixedFastIndex S → ℂ) (t : ℕ → MixedFastIndex S → ℂ) (N : ℕ)
    (a : Fin (S.left.count + S.right.count + 1) →₀ ℕ) :
    (mixedFiberPolynomial S φ t N).coeff a =
      if ∑ i, a i ≤ N then
        (if a (Fin.last (S.left.count + S.right.count)) = 0 then
          φ (fun i => a (Fin.castAdd 1 i))
        else t (a (Fin.last (S.left.count + S.right.count)))
          (fun i => a (Fin.castAdd 1 i)))
      else 0 := by
  simp [mixedFiberPolynomial, Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]

private theorem mixedFiberComposition_congr_uniform (S : MixedSpec)
    {F F' : MixedFastIndex S → ℂ → ℂ} {φ φ' : MixedFastIndex S → ℂ}
    {t t' : ℕ → MixedFastIndex S → ℂ} {m : ℕ} {μ : MixedFastIndex S}
    (hF : ∀ κ, κ ≤ μ → ∀ j, iteratedDeriv j (F κ) 0 = iteratedDeriv j (F' κ) 0)
    (hφ : ∀ ν, ν ≤ μ → φ ν = φ' ν)
    (ht : ∀ k, 1 ≤ k → k ≤ m → ∀ ν, ν ≤ μ → t k ν = t' k ν) :
    mixedFiberComposition S F φ t m μ = mixedFiberComposition S F' φ' t' m μ := by
  classical
  let n := S.left.count + S.right.count
  let N := m + additiveFastDegree μ
  let q := Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ : Fin 1 => m))
  let W := mixedStateTaylorPolynomial S F N
  let W' := mixedStateTaylorPolynomial S F' N
  let T := mixedFiberPolynomial S φ t N
  let T' := mixedFiberPolynomial S φ' t' N
  have hqcast (i : Fin n) : q (Fin.castSucc i) = μ i := by
    change Fin.append μ (fun _ : Fin 1 => m) (Fin.castAdd 1 i) = μ i
    exact Fin.append_left _ _ _
  have hqlast : q (Fin.last n) = m := by
    have hidx : Fin.natAdd n (Fin.last 0) = Fin.last n := by
      simpa using (Fin.natAdd_last (n := n) (m := 0))
    change Fin.append μ (fun _ : Fin 1 => m) (Fin.last n) = m
    rw [← hidx, Fin.append_right]
  have hW : ∀ ν : Fin (n + 1) →₀ ℕ, ν.erase (Fin.last n) ≤ q →
      W.coeff ν = W'.coeff ν := by
    intro ν hν
    let a := Finsupp.equivFunOnFinite ν
    let κ : MixedFastIndex S := fun i => a (Fin.castSucc i)
    let j := a (Fin.last n)
    have hκ : κ ≤ μ := by
      intro i
      have hi := hν (Fin.castSucc i)
      rw [Finsupp.erase_ne (Fin.castSucc_ne_last i)] at hi
      rw [hqcast] at hi
      change (Finsupp.equivFunOnFinite ν) (Fin.castSucc i) ≤ μ i
      exact hi
    rw [mixedStateTaylorPolynomial_coeff_formula_uniform,
      mixedStateTaylorPolynomial_coeff_formula_uniform]
    split_ifs with hdeg
    · exact congrArg (fun z : ℂ => z / (j.factorial : ℂ)) (hF κ hκ j)
    · rfl
  have hT : ∀ a : Fin (n + 1) →₀ ℕ, a ≤ q → T.coeff a = T'.coeff a := by
    intro a ha
    let v := Finsupp.equivFunOnFinite a
    let κ : MixedFastIndex S := fun i => v (Fin.castSucc i)
    let k := v (Fin.last n)
    have hκ : κ ≤ μ := by
      intro i
      have hi := ha (Fin.castSucc i)
      rw [hqcast] at hi
      change (Finsupp.equivFunOnFinite a) (Fin.castSucc i) ≤ μ i
      exact hi
    have hk : k ≤ m := by
      have hi := ha (Fin.last n)
      rw [hqlast] at hi
      change (Finsupp.equivFunOnFinite a) (Fin.last n) ≤ m
      exact hi
    rw [mixedFiberPolynomial_coeff_formula_uniform,
      mixedFiberPolynomial_coeff_formula_uniform]
    split_ifs with hdeg hk0
    · exact hφ κ hκ
    · have hkpos : 1 ≤ k := by
        apply Nat.one_le_iff_ne_zero.mpr
        simpa [k, v] using hk0
      change t k κ = t' k κ
      exact ht k hkpos hk κ hκ
    · rfl
  change (MvPolynomial.eval₂Hom MvPolynomial.C (fiberLastSubst_uniform T) W).coeff q =
    (MvPolynomial.eval₂Hom MvPolynomial.C (fiberLastSubst_uniform T') W').coeff q
  exact fiber_eval₂_coeff_congr_uniform W W' T T' q hW hT

private theorem analyticOnNhd_coeff_mul_uniform {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (p q : E → MvPolynomial (Fin n) ℂ)
    (hp : ∀ k, AnalyticOnNhd ℂ (fun x => (p x).coeff k) U)
    (hq : ∀ k, AnalyticOnNhd ℂ (fun x => (q x).coeff k) U)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (p x * q x).coeff m) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ a ∈ Finset.HasAntidiagonal.antidiagonal m,
        fun x => (p x).coeff a.1 * (q x).coeff a.2) U := by
    apply Finset.analyticOnNhd_sum
    intro a ha
    exact (hp a.1).mul (hq a.2)
  simpa only [← Finset.sum_fn, MvPolynomial.coeff_mul] using hsum

private theorem analyticOnNhd_coeff_pow_uniform {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (p : E → MvPolynomial (Fin n) ℂ)
    (hp : ∀ k, AnalyticOnNhd ℂ (fun x => (p x).coeff k) U) (r : ℕ) :
    ∀ m, AnalyticOnNhd ℂ (fun x => (p x ^ r).coeff m) U := by
  classical
  induction r with
  | zero =>
      intro m
      simpa using (analyticOnNhd_const : AnalyticOnNhd ℂ
        (fun _ : E => ((1 : MvPolynomial (Fin n) ℂ).coeff m)) U)
  | succ r ih =>
      intro m
      simpa only [pow_succ] using
        analyticOnNhd_coeff_mul_uniform (fun x => p x ^ r) p (fun k => ih k) hp m

private theorem analyticOnNhd_coeff_finiteFastPolynomial_uniform {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (N : ℕ)
    (c : (Fin n → ℕ) → E → ℂ) (hc : ∀ ν, AnalyticOnNhd ℂ (c ν) U)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ
      (fun x => (finiteFastPolynomial N (fun ν => c ν x)).coeff m) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun μ => (∑ i, (μ i).val) ≤ N),
        fun x => if Finsupp.equivFunOnFinite.symm (fun i => (μ i).val) = m
          then c (fun i => (μ i).val) x else 0) U := by
    apply Finset.analyticOnNhd_sum
    intro μ hμ
    by_cases h : Finsupp.equivFunOnFinite.symm (fun i => (μ i).val) = m
    · simpa [h] using hc (fun i => (μ i).val)
    · simpa [h] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  simpa only [finiteFastPolynomial, coeff_sum, coeff_monomial, ← Finset.sum_fn] using hsum

private theorem analyticOnNhd_coeff_eval₂_lastSubst_uniform {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (N N' : ℕ)
    (w τ : (Fin (n + 1) → ℕ) → E → ℂ)
    (hw : ∀ ν, AnalyticOnNhd ℂ (w ν) U)
    (hτ : ∀ ν, AnalyticOnNhd ℂ (τ ν) U)
    (m : Fin (n + 1) →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x =>
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩
          else finiteFastPolynomial N' (fun ν => τ ν x))
        (finiteFastPolynomial N (fun ν => w ν x))).coeff m) U := by
  classical
  let P : E → MvPolynomial (Fin (n + 1)) ℂ :=
    fun x => finiteFastPolynomial N' (fun ν => τ ν x)
  let g : E → Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := fun x i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ else P x
  have hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) U := by
    intro k
    exact analyticOnNhd_coeff_finiteFastPolynomial_uniform N' (fun ν => τ ν)
      (fun ν => hτ ν) k
  have hg : ∀ i k, AnalyticOnNhd ℂ (fun x => (g x i).coeff k) U := by
    intro i k
    by_cases h : i.val < n
    · simpa [g, h] using (analyticOnNhd_const : AnalyticOnNhd ℂ
        (fun _ : E => (MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ :
          MvPolynomial (Fin (n + 1)) ℂ).coeff k) U)
    · simpa [g, h] using hP k
  have hmon (e : Fin (n + 1) →₀ ℕ) (a : E → ℂ)
      (ha : AnalyticOnNhd ℂ a U) (k : Fin (n + 1) →₀ ℕ) :
      AnalyticOnNhd ℂ (fun x =>
        (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial e (a x))).coeff k) U := by
    have hprod : ∀ s : Finset (Fin (n + 1)), ∀ q : Fin (n + 1) →₀ ℕ,
        AnalyticOnNhd ℂ (fun x => ((∏ i ∈ s, g x i ^ e i).coeff q)) U := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro q
          simpa using (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : E => ((1 : MvPolynomial (Fin (n + 1)) ℂ).coeff q)) U)
      | @insert i s his ih =>
          intro q
          simpa only [Finset.prod_insert his] using
            analyticOnNhd_coeff_mul_uniform (fun x => g x i ^ e i)
              (fun x => ∏ j ∈ s, g x j ^ e j)
              (analyticOnNhd_coeff_pow_uniform (fun x => g x i) (hg i) (e i))
              (fun q => ih q) q
    have hprod' : AnalyticOnNhd ℂ
        (fun x => (e.prod fun i r => g x i ^ r).coeff k) U := by
      simpa [Finsupp.prod] using hprod e.support k
    simp only [eval₂Hom_monomial, coeff_C_mul]
    exact ha.mul hprod'
  have hsum : AnalyticOnNhd ℂ (fun x =>
      (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
        (finiteFastPolynomial N (fun ν => w ν x))).coeff m) U := by
    simp only [finiteFastPolynomial, map_sum, coeff_sum, ← Finset.sum_fn]
    apply Finset.analyticOnNhd_sum
    intro ν hν
    exact hmon (Finsupp.equivFunOnFinite.symm (fun i => (ν i).val))
      (fun x => w (fun i => (ν i).val) x) (hw (fun i => (ν i).val)) m
  simpa [P, g] using hsum

private theorem analyticOnNhd_mixedFiberComposition_uniform (S : MixedSpec)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    {F : E → MixedFastIndex S → ℂ → ℂ}
    {φ : E → MixedFastIndex S → ℂ} {t : E → ℕ → MixedFastIndex S → ℂ}
    {m : ℕ} {μ : MixedFastIndex S}
    (hF : ∀ κ, κ ≤ μ → ∀ j,
      AnalyticOnNhd ℂ (fun x => iteratedDeriv j (F x κ) 0) U)
    (hφ : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (fun x => φ x ν) U)
    (ht : ∀ k, 1 ≤ k → k ≤ m → ∀ ν, ν ≤ μ →
      AnalyticOnNhd ℂ (fun x => t x k ν) U) :
    AnalyticOnNhd ℂ (fun x => mixedFiberComposition S (F x) (φ x) (t x) m μ) U := by
  classical
  let F₀ : E → MixedFastIndex S → ℂ → ℂ := fun x κ v =>
    if κ ≤ μ then F x κ v else 0
  let φ₀ : E → MixedFastIndex S → ℂ := fun x ν => if ν ≤ μ then φ x ν else 0
  let t₀ : E → ℕ → MixedFastIndex S → ℂ := fun x k ν =>
    if 1 ≤ k ∧ k ≤ m ∧ ν ≤ μ then t x k ν else 0
  have hcongr :
      (fun x => mixedFiberComposition S (F x) (φ x) (t x) m μ) =
        (fun x => mixedFiberComposition S (F₀ x) (φ₀ x) (t₀ x) m μ) := by
    funext x
    apply mixedFiberComposition_congr_uniform
    · intro κ hκ j
      simp [F₀, hκ]
    · intro ν hν
      simp [φ₀, hν]
    · intro k hk₁ hkm ν hν
      simp [t₀, hk₁, hkm, hν]
  rw [hcongr]
  let n := S.left.count + S.right.count
  let N := m + additiveFastDegree μ
  let w : (Fin (n + 1) → ℕ) → E → ℂ := fun ν x =>
    let κ : MixedFastIndex S := fun i => ν (Fin.castAdd 1 i)
    let j := ν (Fin.last n)
    iteratedDeriv j (F₀ x κ) 0 / (j.factorial : ℂ)
  let τ : (Fin (n + 1) → ℕ) → E → ℂ := fun ν x =>
    let κ : MixedFastIndex S := fun i => ν (Fin.castAdd 1 i)
    let k := ν (Fin.last n)
    if k = 0 then φ₀ x κ else t₀ x k κ
  have hw : ∀ ν, AnalyticOnNhd ℂ (w ν) U := by
    intro ν
    let κ : MixedFastIndex S := fun i => ν (Fin.castAdd 1 i)
    let j := ν (Fin.last n)
    by_cases hκ : κ ≤ μ
    · have hc : AnalyticOnNhd ℂ (fun _ : E => ((j.factorial : ℂ)⁻¹)) U :=
        analyticOnNhd_const
      simpa [w, κ, j, F₀, hκ, div_eq_mul_inv] using (hF κ hκ j).mul hc
    · have hc : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U := analyticOnNhd_const
      simpa [w, κ, j, F₀, hκ, div_eq_mul_inv] using hc
  have hτ : ∀ ν, AnalyticOnNhd ℂ (τ ν) U := by
    intro ν
    let κ : MixedFastIndex S := fun i => ν (Fin.castAdd 1 i)
    let k := ν (Fin.last n)
    by_cases hk : k = 0
    · by_cases hκ : κ ≤ μ
      · simpa [τ, κ, k, φ₀, t₀, hk, hκ] using hφ κ hκ
      · simpa [τ, κ, k, φ₀, t₀, hk, hκ] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
    · have hk₁ : 1 ≤ k := by omega
      by_cases hkm : k ≤ m
      · by_cases hκ : κ ≤ μ
        · simpa [τ, κ, k, φ₀, t₀, hk, hk₁, hkm, hκ] using ht k hk₁ hkm κ hκ
        · simpa [τ, κ, k, φ₀, t₀, hk, hk₁, hkm, hκ] using
            (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
      · simpa [τ, κ, k, φ₀, t₀, hk, hk₁, hkm] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hmain := analyticOnNhd_coeff_eval₂_lastSubst_uniform N N w τ hw hτ
    (Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ : Fin 1 => m)))
  simpa [mixedFiberComposition, mixedFiberPolynomial, mixedStateTaylorPolynomial,
    n, N, w, τ] using hmain

/-- Each fixed coefficient of an output fiber, read in the inverse slope, extends analytically across zero jointly with
the scalar slot near zero and the field parameters, on disks of radius proportional to the reciprocal of the fast
degree, with a radius constant independent of the order of the fiber.
Source: `08-mixed.tex:878–927,1073–1137`. -/
theorem fastFiber_inverseSlope_germ_uniform (S : MixedSpec) (h : S.damped = true) {rv reta : ℝ}
    (hreta : reta ≤ S.parameterRadius) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (k : ℕ) (c : ℝ), 0 < c → c ≤ c0 → ∀ μ : MixedFastIndex S,
      ∃ g : ℂ × (ℂ × FastEndpointOrdinaryPoint S) → ℂ,
        AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) ×ˢ
          (Metric.ball (0 : ℂ) 1 ×ˢ fastEndpointOrdinaryRoom S rv reta)) ∧
        ∀ z z' y, z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) → z ≠ 0 →
          z' ∈ Metric.ball (0 : ℂ) 1 → y ∈ fastEndpointOrdinaryRoom S rv reta →
            g (z, z', y) = fastFiber S k μ (z⁻¹, z', y.2) := by
  classical
  obtain ⟨c1, hc1, hOneGerm⟩ :=
    fastFiberOne_inverseSlope_germ S h (rv := rv) (reta := reta) hreta
  let Λ : ℝ := fastImbalanceSize S
  let c0 : ℝ := min (min c1 (1 / 4)) (1 / (2 * Λ + 1))
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; positivity
  have hdenpos : 0 < 2 * Λ + 1 := by linarith
  have hc0 : 0 < c0 := by
    dsimp [c0]
    positivity
  refine ⟨c0, hc0, ?_⟩
  intro k c hc hc0 μ
  have hc1' : c ≤ c1 := le_trans hc0 (min_le_left _ _ |>.trans (min_le_left _ _))
  have hcquarter : c ≤ 1 / 4 := le_trans hc0 (min_le_left _ _ |>.trans (min_le_right _ _))
  have hcΛ : c * Λ ≤ 1 / 2 := by
    have hle : c * Λ ≤ (1 / (2 * Λ + 1)) * Λ :=
      mul_le_mul_of_nonneg_right (le_trans hc0 (min_le_right _ _)) hΛ
    have hratio : (1 / (2 * Λ + 1)) * Λ ≤ 1 / 2 := by
      rw [one_div_mul_eq_div]
      apply (div_le_iff₀ hdenpos).2
      nlinarith
    exact hle.trans hratio
  have hcGraph : 2 * c * Λ ≤ 1 := by nlinarith
  let D : ℕ := additiveFastDegree μ
  let r : ℝ := c / ((D : ℝ) + 1)
  let V : Set (FastFiberGermPoint S) := Metric.ball (0 : ℂ) r ×ˢ
    (Metric.ball (0 : ℂ) 1 ×ˢ fastEndpointOrdinaryRoom S rv reta)
  have hroomOpen : IsOpen (fastEndpointOrdinaryRoom S rv reta) := by
    have hEq : fastEndpointOrdinaryRoom S rv reta =
        Metric.ball (S.stateCenter : ℂ) rv ×ˢ
          Metric.ball (complexify S.parameterCenter) reta := by
      ext y
      simp [fastEndpointOrdinaryRoom, Metric.mem_ball, dist_eq_norm]
    rw [hEq]
    exact Metric.isOpen_ball.prod Metric.isOpen_ball
  have hVopen : IsOpen V := by
    dsimp [V]
    exact Metric.isOpen_ball.prod
      ((Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℂ) 1)).prod hroomOpen)
  have hEmbed : AnalyticOnNhd ℂ
      (fun q : FastFiberGermPoint S => (q.1, q.2.2)) V := by
    let e : FastFiberGermPoint S →L[ℂ] ℂ × FastEndpointOrdinaryPoint S :=
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × FastEndpointOrdinaryPoint S)).prod
        ((ContinuousLinearMap.snd ℂ ℂ (FastEndpointOrdinaryPoint S)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × FastEndpointOrdinaryPoint S)))
    have he : AnalyticOnNhd ℂ (fun q => e q) V := e.analyticOnNhd V
    have heq : V.EqOn (fun q => e q) (fun q => (q.1, q.2.2)) := by
      intro q hq
      simp [e, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
    exact AnalyticOnNhd.congr hVopen he heq
  have hEtaAnalytic : AnalyticOnNhd ℂ
      (fun q : FastFiberGermPoint S => q.2.2.2) V := by
    have h1 : AnalyticOnNhd ℂ
        (fun q : FastFiberGermPoint S => q.2) V := analyticOnNhd_snd
    have h2 : AnalyticOnNhd ℂ
        (fun q : ℂ × FastEndpointOrdinaryPoint S => q.2) Set.univ := analyticOnNhd_snd
    have h12 := h2.comp h1 (fun _ _ => Set.mem_univ _)
    have h3 : AnalyticOnNhd ℂ
        (fun y : FastEndpointOrdinaryPoint S => y.2) Set.univ := analyticOnNhd_snd
    exact h3.comp h12 (fun _ _ => Set.mem_univ _)
  have hEtaMaps : ∀ q ∈ V, ‖q.2.2.2 - complexify S.parameterCenter‖ < reta := by
    intro q hq
    exact hq.2.2.2
  have hEmbedMaps : ∀ (ν : MixedFastIndex S), ν ≤ μ → ∀ q ∈ V,
      (q.1, q.2.2) ∈
        Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) ×ˢ
          fastEndpointOrdinaryRoom S rv reta := by
    intro ν hν q hq
    refine ⟨?_, hq.2.2⟩
    apply Metric.ball_subset_ball
      (inverseSlopeFiber_radius_mono S c hc hν) hq.1
  have hOneSpec : ∀ ν : MixedFastIndex S,
      ∃ g : ℂ × FastEndpointOrdinaryPoint S → ℂ,
        AnalyticOnNhd ℂ g
          (Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) ×ˢ
            fastEndpointOrdinaryRoom S rv reta) ∧
        ∀ z y, z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) → z ≠ 0 →
          y ∈ fastEndpointOrdinaryRoom S rv reta →
            g (z, y) = fastFiberOne S ν (z⁻¹, 0, y.2) := by
    intro ν
    exact hOneGerm c hc hc1' ν
  have hGraphSpec : ∀ ν : MixedFastIndex S,
      ∃ g : ℂ × FastEndpointOrdinaryPoint S → ℂ,
        AnalyticOnNhd ℂ g
          (Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) ×ˢ
            fastEndpointOrdinaryRoom S rv reta) ∧
        ∀ z y, z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) → z ≠ 0 →
          y ∈ fastEndpointOrdinaryRoom S rv reta →
            g (z, y) = fastGraph S ν (z⁻¹, 0, y.2) := by
    intro ν
    exact fastGraph_inverseSlope_germ S h hreta hc hcGraph ν
  let one : MixedFastIndex S → FastFiberGermPoint S → ℂ := fun ν q =>
    if ν = 0 then 1 else Classical.choose (hOneSpec ν) (q.1, q.2.2)
  let graph : MixedFastIndex S → FastFiberGermPoint S → ℂ := fun ν q =>
    Classical.choose (hGraphSpec ν) (q.1, q.2.2)
  have hOneAnalytic : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (one ν) V := by
    intro ν hν
    by_cases hν0 : ν = 0
    · simpa [one, hν0] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ
          (fun _ : FastFiberGermPoint S => (1 : ℂ)) V)
    · have hcomp := (Classical.choose_spec (hOneSpec ν)).1.comp hEmbed
        (hEmbedMaps ν hν)
      have hEq : V.EqOn
          (fun q => Classical.choose (hOneSpec ν) (q.1, q.2.2)) (one ν) := by
        intro q hq
        simp [one, hν0]
      exact AnalyticOnNhd.congr hVopen hcomp hEq
  have hGraphAnalytic : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (graph ν) V := by
    intro ν hν
    have hcomp := (Classical.choose_spec (hGraphSpec ν)).1.comp hEmbed
      (hEmbedMaps ν hν)
    have hEq : V.EqOn
        (fun q => Classical.choose (hGraphSpec ν) (q.1, q.2.2)) (graph ν) := by
      intro q hq
      rfl
    exact AnalyticOnNhd.congr hVopen hcomp hEq
  have hOneValue : ∀ ν, ν ≤ μ → ∀ q, q ∈ V → q.1 ≠ 0 →
      one ν q = fastFiberOne S ν (q.1⁻¹, q.2.1, q.2.2.2) := by
    intro ν hν q hq hz
    by_cases hν0 : ν = 0
    · subst ν
      simp [one, fastFiberOne_zero_uniform]
    · have hzν := Metric.ball_subset_ball
        (inverseSlopeFiber_radius_mono S c hc hν) hq.1
      have hvalue := (Classical.choose_spec (hOneSpec ν)).2
        q.1 q.2.2 hzν hz hq.2.2
      have hscalar : fastFiberOne S ν (q.1⁻¹, q.2.1, q.2.2.2) =
          fastFiberOne S ν (q.1⁻¹, 0, q.2.2.2) := by
        simpa using fastFiberOne_scalar (q.1⁻¹, (0 : ℂ), q.2.2.2) q.2.1 ν
      simpa [one, hν0] using hvalue.trans hscalar.symm
  have hGraphValue : ∀ ν, ν ≤ μ → ∀ q, q ∈ V → q.1 ≠ 0 →
      graph ν q = fastGraph S ν (q.1⁻¹, q.2.1, q.2.2.2) := by
    intro ν hν q hq hz
    have hzν := Metric.ball_subset_ball
      (inverseSlopeFiber_radius_mono S c hc hν) hq.1
    have hvalue := (Classical.choose_spec (hGraphSpec ν)).2
      q.1 q.2.2 hzν hz hq.2.2
    simpa [graph, fastGraph] using hvalue
  have hStageValue : ∀ m j, j ≤ m → ∀ ν, ν ≤ μ → ∀ q, q ∈ V → q.1 ≠ 0 →
      inverseSlopeFiberStageGerm S one graph m j ν q =
        fastFiberStage S m j ν (q.1⁻¹, q.2.1, q.2.2.2) := by
    intro m
    induction m with
    | zero =>
        intro j hj ν hν q hq hz
        simp [inverseSlopeFiberStageGerm, fastFiberStage]
    | succ m ih =>
        intro j hj ν hν q hq hz
        by_cases hj : j = m + 1
        · subst j
          by_cases hm0 : m = 0
          · subst m
            simpa [inverseSlopeFiberStageGerm, fastFiberStage] using
              hOneValue ν hν q hq hz
          · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
            have hReducedValue : ∀ ρ, ρ ≤ ν →
                inverseSlopeReducedFiberGerm S one graph
                    (inverseSlopeFiberStageGerm S one graph m) (m + 1) ρ q =
                  fastReducedStep S (m + 1) (fastFiberStage S m) ρ
                    (q.1⁻¹, q.2.1, q.2.2.2) := by
              intro ρ hρ
              let x : MixedChartParameter S := (q.1⁻¹, q.2.1, q.2.2.2)
              have hrecip : ∀ σ, σ ≤ ρ →
                  mixedCoefficientAnalytic (fun w : ℂ => w⁻¹) (fun κ => one κ q) σ =
                    mixedCoefficientAnalytic (fun w : ℂ => w⁻¹)
                      (fun κ => fastFiberOne S κ x) σ := by
                intro σ hσ
                apply mixedCoefficientAnalytic_congr
                intro κ hκ
                exact hOneValue κ
                  (hκ.trans (hσ.trans (hρ.trans hν))) q hq hz
              have hcomp : ∀ σ, σ ≤ ρ →
                  mixedFiberComposition S
                      (fun κ v => mixedChartField S q.2.2.2 κ v)
                      (fun κ => graph κ q)
                      (fun l κ => if l < m + 1 then
                        inverseSlopeFiberStageGerm S one graph m l κ q else 0)
                      (m + 1) σ =
                    mixedFiberComposition S (mixedChartField S x.2.2)
                      (fun κ => fastGraph S κ x)
                      (fun l κ => if l < m + 1 then fastFiberStage S m l κ x else 0)
                      (m + 1) σ := by
                intro σ hσ
                apply mixedFiberComposition_congr_uniform
                · intro κ hκ j'
                  rfl
                · intro κ hκ
                  exact hGraphValue κ
                    (hκ.trans (hσ.trans (hρ.trans hν))) q hq hz
                · intro l hl1 hlm κ hκ
                  by_cases hlt : l < m + 1
                  · simp only [hlt]
                    have hlm' : l ≤ m := by omega
                    exact ih l hlm' κ (hκ.trans (hσ.trans (hρ.trans hν))) q hq hz
                  · simp [hlt]
              have hnum :
                  mixedCoefficientProduct
                    (fun σ => mixedCoefficientAnalytic (fun w : ℂ => w⁻¹)
                      (fun κ => one κ q) σ)
                    (fun σ => mixedFiberComposition S
                      (fun κ v => mixedChartField S q.2.2.2 κ v)
                      (fun κ => graph κ q)
                      (fun l κ => if l < m + 1 then
                        inverseSlopeFiberStageGerm S one graph m l κ q else 0)
                      (m + 1) σ) ρ =
                  mixedCoefficientProduct
                    (fun σ => mixedCoefficientAnalytic (fun w : ℂ => w⁻¹)
                      (fun κ => fastFiberOne S κ x) σ)
                    (fun σ => mixedFiberComposition S (mixedChartField S x.2.2)
                      (fun κ => fastGraph S κ x)
                      (fun l κ => if l < m + 1 then fastFiberStage S m l κ x else 0)
                      (m + 1) σ) ρ := by
                apply mixedCoefficientProduct_congr
                · intro σ hσ
                  exact hrecip σ hσ
                · intro σ hσ
                  exact hcomp σ hσ
              have hden := inverseSlopeFiber_divisor_ne S hc hcquarter hcΛ
                (hρ.trans hν) hq.1
                hq.2.1 (m + 1) (by omega)
              let orig := (mixedChartImbalance S ρ : ℂ) -
                (((m + 1 : ℕ) : ℂ) - 1) * (x.1 - x.2.1)
              let den := q.1 * (mixedChartImbalance S ρ : ℂ) -
                ((m : ℕ) : ℂ) + ((m : ℕ) : ℂ) * q.1 * q.2.1
              have hmcast : (((m + 1 : ℕ) : ℂ) - 1) = (m : ℂ) := by
                push_cast
                ring
              have hdeneq : q.1 * orig = den := by
                dsimp [orig, den, x]
                rw [hmcast]
                field_simp [hz]
                <;> ring
              have hdenne : den ≠ 0 := by
                exact hden
              have horig : orig ≠ 0 := by
                intro hzero
                apply hdenne
                have : den = q.1 * orig := hdeneq.symm
                rw [this, hzero]
                simp
              have hfactor : q.1 / den = orig⁻¹ := by
                rw [← hdeneq]
                field_simp [hz, horig]
                <;> ring
              calc
                inverseSlopeReducedFiberGerm S one graph
                    (inverseSlopeFiberStageGerm S one graph m) (m + 1) ρ q =
                    mixedCoefficientProduct
                      (fun σ => mixedCoefficientAnalytic (fun w : ℂ => w⁻¹)
                        (fun κ => one κ q) σ)
                      (fun σ => mixedFiberComposition S
                        (fun κ v => mixedChartField S q.2.2.2 κ v)
                        (fun κ => graph κ q)
                        (fun l κ => if l < m + 1 then
                          inverseSlopeFiberStageGerm S one graph m l κ q else 0)
                        (m + 1) σ) ρ * (q.1 / den) := rfl
                _ = mixedCoefficientProduct
                      (fun σ => mixedCoefficientAnalytic (fun w : ℂ => w⁻¹)
                        (fun κ => fastFiberOne S κ x) σ)
                      (fun σ => mixedFiberComposition S (mixedChartField S x.2.2)
                        (fun κ => fastGraph S κ x)
                        (fun l κ => if l < m + 1 then fastFiberStage S m l κ x else 0)
                        (m + 1) σ) ρ * orig⁻¹ := by rw [hnum, hfactor]
                _ = fastReducedStep S (m + 1) (fastFiberStage S m) ρ x := by
                  simp [fastReducedStep, orig, x, div_eq_mul_inv]
            have hprod :
                mixedCoefficientProduct (fun σ => one σ q)
                  (fun σ => inverseSlopeReducedFiberGerm S one graph
                    (inverseSlopeFiberStageGerm S one graph m) (m + 1) σ q) ν =
                mixedCoefficientProduct (fun σ => fastFiberOne S σ
                    (q.1⁻¹, q.2.1, q.2.2.2))
                  (fun σ => fastReducedStep S (m + 1) (fastFiberStage S m) σ
                    (q.1⁻¹, q.2.1, q.2.2.2)) ν := by
              apply mixedCoefficientProduct_congr
              · intro σ hσ
                exact hOneValue σ (hσ.trans hν) q hq hz
              · intro σ hσ
                exact hReducedValue σ hσ
            simpa [inverseSlopeFiberStageGerm, fastFiberStage, hm0] using hprod
        · have hjle : j ≤ m := by omega
          simpa [inverseSlopeFiberStageGerm, fastFiberStage, hj] using
            ih j hjle ν hν q hq hz
  have hStageAnalytic : ∀ m j, j ≤ m → ∀ ν, ν ≤ μ →
      AnalyticOnNhd ℂ (fun q => inverseSlopeFiberStageGerm S one graph m j ν q) V := by
    intro m
    induction m with
    | zero =>
        intro j hj ν hν
        simpa [inverseSlopeFiberStageGerm] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : FastFiberGermPoint S => (0 : ℂ)) V)
    | succ m ih =>
        intro j hj ν hν
        by_cases hjlast : j = m + 1
        · subst j
          by_cases hm0 : m = 0
          · simpa [inverseSlopeFiberStageGerm, hm0] using hOneAnalytic ν hν
          · have hrecip : ∀ σ, σ ≤ ν →
                AnalyticOnNhd ℂ
                  (fun q => mixedCoefficientAnalytic (fun w : ℂ => w⁻¹)
                    (fun κ => one κ q) σ) V := by
              intro σ hσ
              apply analyticOnNhd_mixedCoefficientAnalytic
              · intro κ hκ
                exact hOneAnalytic κ (hκ.trans (hσ.trans hν))
              · intro j'
                simpa [one] using (analyticOnNhd_const : AnalyticOnNhd ℂ
                  (fun _ : FastFiberGermPoint S =>
                    iteratedDeriv j' (fun w : ℂ => w⁻¹) (1 : ℂ)) V)
            have hcomp : ∀ σ, σ ≤ ν →
                AnalyticOnNhd ℂ
                  (fun q => mixedFiberComposition S
                    (fun κ v => mixedChartField S q.2.2.2 κ v)
                    (fun κ => graph κ q)
                    (fun l κ => if l < m + 1 then
                      inverseSlopeFiberStageGerm S one graph m l κ q else 0)
                    (m + 1) σ) V := by
              intro σ hσ
              apply analyticOnNhd_mixedFiberComposition_uniform
              · intro κ hκ j'
                exact (mixedChartField_taylor_analytic S h κ j').comp
                  hEtaAnalytic (fun q hq => by
                    exact lt_of_lt_of_le (hEtaMaps q hq) hreta)
              · intro κ hκ
                exact hGraphAnalytic κ (hκ.trans (hσ.trans hν))
              · intro l hl1 hlm κ hκ
                by_cases hlt : l < m + 1
                · simp only [hlt]
                  have hlm' : l ≤ m := by omega
                  exact ih l hlm' κ (hκ.trans (hσ.trans hν))
                · simpa [hlt] using (analyticOnNhd_const : AnalyticOnNhd ℂ
                    (fun _ : FastFiberGermPoint S => (0 : ℂ)) V)
            have hnum : ∀ σ, σ ≤ ν →
                AnalyticOnNhd ℂ
                  (fun q => mixedCoefficientProduct
                    (fun κ => mixedCoefficientAnalytic (fun w : ℂ => w⁻¹)
                      (fun ξ => one ξ q) κ)
                    (fun κ => mixedFiberComposition S
                      (fun κ' v => mixedChartField S q.2.2.2 κ' v)
                      (fun ξ => graph ξ q)
                      (fun l ξ => if l < m + 1 then
                        inverseSlopeFiberStageGerm S one graph m l ξ q else 0)
                      (m + 1) κ) σ) V := by
              intro σ hσ
              apply analyticOnNhd_mixedCoefficientProduct
              · intro κ hκ
                exact hrecip κ (hκ.trans hσ)
              · intro κ hκ
                exact hcomp κ (hκ.trans hσ)
            have hZ : AnalyticOnNhd ℂ
                (fun q : FastFiberGermPoint S => q.1) V := analyticOnNhd_fst
            have hZ' : AnalyticOnNhd ℂ
                (fun q : FastFiberGermPoint S => q.2.1) V := by
              exact analyticOnNhd_fst.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
            have hnconst : AnalyticOnNhd ℂ
                (fun _ : FastFiberGermPoint S => (m : ℂ)) V := analyticOnNhd_const
            have hred : ∀ σ, σ ≤ ν → AnalyticOnNhd ℂ
                (fun q => inverseSlopeReducedFiberGerm S one graph
                  (inverseSlopeFiberStageGerm S one graph m) (m + 1) σ q) V := by
              intro σ hσ
              have hdenσ : AnalyticOnNhd ℂ
                  (fun q : FastFiberGermPoint S =>
                    q.1 * (mixedChartImbalance S σ : ℂ) - (m : ℂ) +
                      (m : ℂ) * q.1 * q.2.1) V := by
                have hDσ : AnalyticOnNhd ℂ
                    (fun _ : FastFiberGermPoint S => (mixedChartImbalance S σ : ℂ)) V :=
                  analyticOnNhd_const
                exact (hZ.mul hDσ).sub hnconst |>.add ((hnconst.mul hZ).mul hZ')
              have hdenneσ : ∀ q ∈ V,
                  q.1 * (mixedChartImbalance S σ : ℂ) - (m : ℂ) +
                    (m : ℂ) * q.1 * q.2.1 ≠ 0 := by
                intro q hq
                exact inverseSlopeFiber_divisor_ne S hc hcquarter hcΛ
                  (hσ.trans hν) hq.1 hq.2.1 (m + 1) (by omega)
              have hfacσ : AnalyticOnNhd ℂ
                  (fun q : FastFiberGermPoint S => q.1 /
                    (q.1 * (mixedChartImbalance S σ : ℂ) - (m : ℂ) +
                      (m : ℂ) * q.1 * q.2.1)) V := hZ.div hdenσ hdenneσ
              have hnumσ := hnum σ hσ
              have hredσ : AnalyticOnNhd ℂ
                  (fun q => inverseSlopeReducedFiberGerm S one graph
                    (inverseSlopeFiberStageGerm S one graph m) (m + 1) σ q) V := by
                unfold inverseSlopeReducedFiberGerm
                simpa using hnumσ.mul hfacσ
              exact hredσ
            have hprod : AnalyticOnNhd ℂ
                (fun q => mixedCoefficientProduct (fun σ => one σ q)
                  (fun σ => inverseSlopeReducedFiberGerm S one graph
                    (inverseSlopeFiberStageGerm S one graph m) (m + 1) σ q) ν) V := by
              apply analyticOnNhd_mixedCoefficientProduct
              · intro σ hσ
                exact hOneAnalytic σ (hσ.trans hν)
              · intro σ hσ
                exact hred σ hσ
            simpa [inverseSlopeFiberStageGerm, hm0] using hprod
        · have hjle : j ≤ m := by omega
          simpa [inverseSlopeFiberStageGerm, hjlast] using ih j hjle ν hν
  let g : FastFiberGermPoint S → ℂ :=
    inverseSlopeFiberStageGerm S one graph k k μ
  refine ⟨g, ?_, ?_⟩
  · exact hStageAnalytic k k le_rfl μ le_rfl
  · intro z z' y hz hz0 hz' hy
    have hq : (z, (z', y)) ∈ V := ⟨hz, hz', hy⟩
    simpa [g, fastFiber] using
      hStageValue k k le_rfl μ le_rfl (z, (z', y)) hq hz0

end Hilbert16.MixedLayers
