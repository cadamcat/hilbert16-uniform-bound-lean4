import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Dimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Index
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerImbalance
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.OneRateBoxOpen
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Uniform bounds for the reduced drift
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def chargeDriftIndexSet (S : LayerSpec) (K : ℕ) :
    Finset (LayerFastIndex S) :=
  Fintype.piFinset fun _ : Fin (layerFastDimension S) => Finset.range (K + 1)

private def chargeDriftLeftIndexSet (S : LayerSpec) (K : ℕ) :
    Finset (Fin S.left.count → ℕ) :=
  Fintype.piFinset fun _ : Fin S.left.count => Finset.range (K + 1)

private lemma mem_chargeDriftIndexSet {S : LayerSpec} {K : ℕ}
    {μ : LayerFastIndex S} :
    μ ∈ chargeDriftIndexSet S K ↔ ∀ i, μ i ≤ K := by
  simp [chargeDriftIndexSet, Fintype.mem_piFinset, Finset.mem_range]

private lemma mem_chargeDriftLeftIndexSet {S : LayerSpec} {K : ℕ}
    {m : Fin S.left.count → ℕ} :
    m ∈ chargeDriftLeftIndexSet S K ↔ ∀ i, m i ≤ K := by
  simp [chargeDriftLeftIndexSet, Fintype.mem_piFinset, Finset.mem_range]

private lemma chargeDrift_leftCoordinate_le (S : LayerSpec) (μ : LayerFastIndex S)
    (i : Fin S.left.count) :
    μ (Fin.castAdd S.right.count i) ≤ layerLeftCharge S μ := by
  have hw : 1 ≤ S.left.weight i := Nat.succ_le_of_lt (S.left.positive i)
  have hm : μ (Fin.castAdd S.right.count i) ≤
      S.left.weight i * μ (Fin.castAdd S.right.count i) := by
    simpa only [one_mul] using Nat.mul_le_mul_right _ hw
  change μ (Fin.castAdd S.right.count i) ≤
    ∑ j : Fin S.left.count, S.left.weight j * μ (Fin.castAdd S.right.count j)
  calc μ (Fin.castAdd S.right.count i)
      ≤ S.left.weight i * μ (Fin.castAdd S.right.count i) := hm
    _ ≤ ∑ j : Fin S.left.count, S.left.weight j * μ (Fin.castAdd S.right.count j) :=
      Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin S.left.count => S.left.weight j * μ (Fin.castAdd S.right.count j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma chargeDrift_rightCoordinate_le (S : LayerSpec) (μ : LayerFastIndex S)
    (i : Fin S.right.count) :
    μ (Fin.natAdd S.left.count i) ≤ layerRightCharge S μ := by
  have hw : 1 ≤ S.right.weight i := Nat.succ_le_of_lt (S.right.positive i)
  have hm : μ (Fin.natAdd S.left.count i) ≤
      S.right.weight i * μ (Fin.natAdd S.left.count i) := by
    simpa only [one_mul] using Nat.mul_le_mul_right _ hw
  change μ (Fin.natAdd S.left.count i) ≤
    ∑ j : Fin S.right.count, S.right.weight j * μ (Fin.natAdd S.left.count j)
  calc μ (Fin.natAdd S.left.count i)
      ≤ S.right.weight i * μ (Fin.natAdd S.left.count i) := hm
    _ ≤ ∑ j : Fin S.right.count, S.right.weight j * μ (Fin.natAdd S.left.count j) :=
      Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin S.right.count => S.right.weight j * μ (Fin.natAdd S.left.count j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma chargeDrift_leftDegree_le_charge (S : LayerSpec) (μ : LayerFastIndex S) :
    additiveFastDegree (fun i => μ (Fin.castAdd S.right.count i)) ≤ layerLeftCharge S μ := by
  unfold additiveFastDegree layerLeftCharge
  apply Finset.sum_le_sum
  intro i hi
  have hw : 1 ≤ S.left.weight i := Nat.succ_le_of_lt (S.left.positive i)
  simpa only [one_mul] using Nat.mul_le_mul_right _ hw

private lemma chargeDrift_splitIndex (S : LayerSpec) (μ : LayerFastIndex S) :
    (LayerTailRequest.left (fun i => μ (Fin.castAdd S.right.count i))).index
      (fun i => μ (Fin.natAdd S.left.count i)) = μ := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · change Fin.append _ _ (Fin.castAdd S.right.count i) = _
    exact Fin.append_left _ _ _
  · change Fin.append _ _ (Fin.natAdd S.left.count i) = _
    exact Fin.append_right _ _ _

private lemma chargeDrift_degree_append {a b : ℕ} (m : Fin a → ℕ) (ν : Fin b → ℕ) :
    additiveFastDegree (Fin.append m ν) = additiveFastDegree m + additiveFastDegree ν := by
  simp only [additiveFastDegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private lemma chargeDrift_box_of_args {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) {s y : ℂ} {η : ComplexSpace S.ordinaryDimension}
    (hs : s ∈ layerTimeRoom (2 * N.timeRadius))
    (hy : y ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius))
    (hη : ‖η - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius) :
    (s, y, η) ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) := by
  rcases hs with ⟨t, ht, hst⟩
  refine ⟨⟨t, ht, ?_⟩, ?_, ?_⟩
  · linarith [N.time_positive]
  · have hy' : ‖y - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    linarith [N.state_positive]
  · linarith [N.parameter_positive]

private lemma chargeDrift_box_of_args_three {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) {s y : ℂ} {η : ComplexSpace S.ordinaryDimension}
    (hs : s ∈ layerTimeRoom (2 * N.timeRadius))
    (hy : y ∈ Metric.ball (S.base.stateCenter : ℂ) (3 * N.stateRadius))
    (hη : ‖η - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius) :
    (s, y, η) ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) := by
  rcases hs with ⟨t, ht, hst⟩
  refine ⟨⟨t, ht, ?_⟩, ?_, ?_⟩
  · linarith [N.time_positive]
  · have hy' : ‖y - (S.base.stateCenter : ℂ)‖ < 3 * N.stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    linarith [N.state_positive]
  · linarith [N.parameter_positive]

private lemma chargeDrift_fastMonomial_norm_le {S : LayerSpec}
    {R : LayerRectification S} (N : LayerFormalNormalization R)
    (w : LayerBoundedPoint S)
    (hw : ‖w.1‖ < N.fastRadius) (hw' : ‖w.2.1‖ < N.fastRadius)
    (μ : LayerFastIndex S) :
    ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ ≤
      N.fastRadius ^ additiveFastDegree μ := by
  have hcoord : ∀ i : Fin (layerFastDimension S),
      ‖(Fin.append w.1 w.2.1) i‖ ≤ N.fastRadius := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using (norm_le_pi_norm w.1 i).trans hw.le
    · simpa only [Fin.append_right] using (norm_le_pi_norm w.2.1 i).trans hw'.le
  calc ‖fastMonomial (Fin.append w.1 w.2.1) μ‖
      = ∏ i : Fin (layerFastDimension S),
          ‖(Fin.append w.1 w.2.1) i‖ ^ μ i := by
            simp only [fastMonomial, norm_prod, norm_pow]
            rfl
    _ ≤ ∏ i : Fin (layerFastDimension S), N.fastRadius ^ μ i := by
          refine Finset.prod_le_prod₀ (s := Finset.univ)
            (f := fun i : Fin (layerFastDimension S) =>
              ‖(Fin.append w.1 w.2.1) i‖ ^ μ i)
            (g := fun i => N.fastRadius ^ μ i)
            (fun i _ => by positivity) (fun i _ => ?_)
          exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _
    _ = N.fastRadius ^ additiveFastDegree μ := by
          rw [Finset.prod_pow_eq_pow_sum]
          rfl

private def chargeDriftTerm {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) (w : LayerBoundedPoint S)
    (ζ : ℂ) (j : ℕ) (μ : LayerFastIndex S)
    (x : OneRatePoint S.ordinaryDimension) : ℂ :=
  if chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ then
    N.drift j μ x * fastMonomial (Fin.append w.1 w.2.1) μ *
      ζ ^ (layerLeftCharge S μ - 1)
  else 0

private lemma chargeDriftTerm_eq_zero_of_not_mem {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) (w : LayerBoundedPoint S)
    (ζ : ℂ) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    {μ : LayerFastIndex S} (hμ : μ ∉ chargeDriftIndexSet S K) :
    chargeDriftTerm N K w ζ j μ x = 0 := by
  by_cases hcond : chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ
  · have hleft : 1 ≤ layerLeftCharge S μ := hcond.2
    have hret : chargeRetained S K μ := hcond.1
    by_cases hzero : N.drift j μ x = 0
    · simp [chargeDriftTerm, hcond, hzero]
    · have hsupp := N.equations.drift_support j μ x hx
      have hbal : layerImbalance S μ = 0 := by
        by_contra hbal
        exact hzero (hsupp (Or.inr hbal))
      have hcharges : layerRightCharge S μ = layerLeftCharge S μ := by
        unfold layerImbalance at hbal
        exact_mod_cast (sub_eq_zero.mp hbal)
      have hleftle : layerLeftCharge S μ ≤ K := by
        rcases hret with hl | hr
        · exact hl
        · rw [hcharges] at hr
          exact hr
      have hcoords : ∀ i, μ i ≤ K := by
        intro i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · exact (chargeDrift_leftCoordinate_le S μ i).trans hleftle
        · have hrightle : layerRightCharge S μ ≤ K := by
            rw [hcharges]
            exact hleftle
          exact (chargeDrift_rightCoordinate_le S μ i).trans hrightle
      exact (hμ ((mem_chargeDriftIndexSet).2 hcoords)).elim
  · simp [chargeDriftTerm, hcond]

private lemma chargeDrift_inner_eq_sum {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) (w : LayerBoundedPoint S)
    (ζ : ℂ) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) :
    (∑' μ : LayerFastIndex S, chargeDriftTerm N K w ζ j μ x) =
      ∑ μ ∈ chargeDriftIndexSet S K, chargeDriftTerm N K w ζ j μ x := by
  classical
  refine tsum_eq_sum (s := chargeDriftIndexSet S K) ?_
  intro μ hμ
  exact chargeDriftTerm_eq_zero_of_not_mem N K w ζ j x hx hμ

private lemma chargeDriftTerm_norm_le {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) (w : LayerBoundedPoint S)
    (ζ : ℂ) (j : ℕ) (μ : LayerFastIndex S) (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (hw : ‖w.1‖ < N.fastRadius) (hw' : ‖w.2.1‖ < N.fastRadius) (hζ : ‖ζ‖ ≤ 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hCbound : ∀ m ∈ chargeDriftLeftIndexSet S K,
      N.constant false (.left m) ≤ C) :
    ‖chargeDriftTerm N K w ζ j μ x‖ ≤
      (max 1 N.fastRadius) ^ K * C ^ (j + 1) * (j.factorial : ℝ) := by
  classical
  by_cases hcond : chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ
  · let m : Fin S.left.count → ℕ := fun i => μ (Fin.castAdd S.right.count i)
    let ν : Fin (LayerTailRequest.left m).dimension → ℕ :=
      fun i => μ (Fin.natAdd S.left.count i)
    by_cases hzero : N.drift j μ x = 0
    · simp [chargeDriftTerm, hcond, hzero]
      positivity
    · have hsupp := N.equations.drift_support j μ x hx
      have hbal : layerImbalance S μ = 0 := by
        by_contra hbal
        exact hzero (hsupp (Or.inr hbal))
      have hcharges : layerRightCharge S μ = layerLeftCharge S μ := by
        unfold layerImbalance at hbal
        exact_mod_cast (sub_eq_zero.mp hbal)
      have hleftle : layerLeftCharge S μ ≤ K := by
        rcases hcond.1 with hl | hr
        · exact hl
        · rw [hcharges] at hr
          exact hr
      have hmcoords : ∀ i, m i ≤ K := by
        intro i
        dsimp [m]
        exact (chargeDrift_leftCoordinate_le S μ i).trans hleftle
      have hm : m ∈ chargeDriftLeftIndexSet S K :=
        (mem_chargeDriftLeftIndexSet).2 hmcoords
      have hindex : (LayerTailRequest.left m).index ν = μ := by
        change (LayerTailRequest.left
          (fun i => μ (Fin.castAdd S.right.count i))).index
            (fun i => μ (Fin.natAdd S.left.count i)) = μ
        exact chargeDrift_splitIndex S μ
      have hdeg_m : additiveFastDegree m ≤ K := by
        calc additiveFastDegree m
            = additiveFastDegree (fun i => μ (Fin.castAdd S.right.count i)) := by
              rfl
          _ ≤ layerLeftCharge S μ := chargeDrift_leftDegree_le_charge S μ
          _ ≤ K := hleftle
      have hdegsplit : additiveFastDegree μ = additiveFastDegree m + additiveFastDegree ν := by
        calc additiveFastDegree μ
            = additiveFastDegree ((LayerTailRequest.left m).index ν) := by rw [hindex]
          _ = additiveFastDegree m + additiveFastDegree ν := by
                exact chargeDrift_degree_append m ν
      have hmajor := N.majorizes false (.left m) j ν x hx
      have hcoef : ‖N.drift j μ x‖ ≤ N.majorant false (.left m) j ν := by
        rw [← hindex]
        simpa [LayerTailRequest.index] using hmajor
      have hweighted : N.majorant false (.left m) j ν *
          N.fastRadius ^ additiveFastDegree ν ≤
          (N.constant false (.left m)) ^ (j + 1) * (j.factorial : ℝ) := by
        calc N.majorant false (.left m) j ν * N.fastRadius ^ additiveFastDegree ν
            ≤ ∑' ν' : Fin (LayerTailRequest.left m).dimension → ℕ,
                N.majorant false (.left m) j ν' * N.fastRadius ^ additiveFastDegree ν' :=
              (N.summable false (.left m) j).le_tsum ν (by
                intro ν' hν'
                exact mul_nonneg (N.majorant_nonnegative false (.left m) j ν')
                  (pow_nonneg N.fast_positive.le _))
          _ ≤ (N.constant false (.left m)) ^ (j + 1) * (j.factorial : ℝ) := by
              exact N.gevrey false (.left m) j
      have hconst : N.constant false (.left m) ≤ C := hCbound m hm
      have hconst_nonneg : 0 ≤ N.constant false (.left m) :=
        (N.constant_positive false (.left m)).le
      have hfast_le : N.fastRadius ^ additiveFastDegree m ≤
          (max 1 N.fastRadius) ^ K := by
        have hbase : N.fastRadius ≤ max 1 N.fastRadius := le_max_right _ _
        have hone : 1 ≤ max 1 N.fastRadius := le_max_left _ _
        calc N.fastRadius ^ additiveFastDegree m
            ≤ (max 1 N.fastRadius) ^ additiveFastDegree m :=
              pow_le_pow_left₀ N.fast_positive.le hbase _
          _ ≤ (max 1 N.fastRadius) ^ K := pow_le_pow_right₀ hone hdeg_m
      have hmono := chargeDrift_fastMonomial_norm_le N w hw hw' μ
      have hmono' : ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ ≤
          (max 1 N.fastRadius) ^ K * N.fastRadius ^ additiveFastDegree ν := by
        calc ‖fastMonomial (Fin.append w.1 w.2.1) μ‖
            ≤ N.fastRadius ^ additiveFastDegree μ := hmono
          _ = N.fastRadius ^ additiveFastDegree m *
                N.fastRadius ^ additiveFastDegree ν := by rw [hdegsplit, pow_add]
          _ ≤ (max 1 N.fastRadius) ^ K *
                N.fastRadius ^ additiveFastDegree ν :=
              mul_le_mul_of_nonneg_right hfast_le (pow_nonneg N.fast_positive.le _)
      have hζpow : ‖ζ ^ (layerLeftCharge S μ - 1)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hζ
      have hterm : ‖N.drift j μ x * fastMonomial (Fin.append w.1 w.2.1) μ *
          ζ ^ (layerLeftCharge S μ - 1)‖ ≤
          (max 1 N.fastRadius) ^ K * C ^ (j + 1) * (j.factorial : ℝ) := by
        rw [norm_mul, norm_mul]
        calc ‖N.drift j μ x‖ * ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ *
              ‖ζ ^ (layerLeftCharge S μ - 1)‖
            ≤ N.majorant false (.left m) j ν *
                ((max 1 N.fastRadius) ^ K * N.fastRadius ^ additiveFastDegree ν) * 1 := by
              have hmaj0 := N.majorant_nonnegative false (.left m) j ν
              calc (‖N.drift j μ x‖ * ‖fastMonomial (Fin.append w.1 w.2.1) μ‖) *
                    ‖ζ ^ (layerLeftCharge S μ - 1)‖
                  ≤ (N.majorant false (.left m) j ν *
                      ‖fastMonomial (Fin.append w.1 w.2.1) μ‖) *
                      ‖ζ ^ (layerLeftCharge S μ - 1)‖ := by
                        exact mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)) (norm_nonneg _)
                _ ≤ (N.majorant false (.left m) j ν *
                      ((max 1 N.fastRadius) ^ K * N.fastRadius ^ additiveFastDegree ν)) *
                      ‖ζ ^ (layerLeftCharge S μ - 1)‖ := by
                        exact mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left hmono' hmaj0) (norm_nonneg _)
                _ ≤ (N.majorant false (.left m) j ν *
                      ((max 1 N.fastRadius) ^ K * N.fastRadius ^ additiveFastDegree ν)) * 1 :=
                    mul_le_mul_of_nonneg_left hζpow
                      (mul_nonneg (N.majorant_nonnegative false (.left m) j ν)
                        (mul_nonneg (by positivity)
                          (pow_nonneg N.fast_positive.le _)))
          _ = (max 1 N.fastRadius) ^ K *
                (N.majorant false (.left m) j ν *
                  N.fastRadius ^ additiveFastDegree ν) := by ring
          _ ≤ (max 1 N.fastRadius) ^ K *
                ((N.constant false (.left m)) ^ (j + 1) * (j.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hweighted (by positivity)
          _ ≤ (max 1 N.fastRadius) ^ K * C ^ (j + 1) * (j.factorial : ℝ) := by
              calc (max 1 N.fastRadius) ^ K *
                    ((N.constant false (.left m)) ^ (j + 1) * (j.factorial : ℝ))
                  ≤ (max 1 N.fastRadius) ^ K *
                    (C ^ (j + 1) * (j.factorial : ℝ)) := by
                      exact mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_right
                          (pow_le_pow_left₀ hconst_nonneg hconst _)
                          (Nat.cast_nonneg _)) (by positivity)
                _ = (max 1 N.fastRadius) ^ K * C ^ (j + 1) *
                      (j.factorial : ℝ) := by ring
      simpa [chargeDriftTerm, hcond] using hterm
  · simp [chargeDriftTerm, hcond]
    positivity

private lemma chargeDrift_norm_pow_factorial_le {J j : ℕ} (hj : j ≤ J)
    {a δ : ℝ} (ha : 0 ≤ a) (h : a * ((J : ℝ) + 1) ≤ δ) :
    a ^ j * (j.factorial : ℝ) ≤ δ ^ j := by
  have hfac : j.factorial ≤ (J + 1) ^ j := by
    calc j.factorial ≤ j ^ j := Nat.factorial_le_pow _
      _ ≤ (J + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  have hfacR : (j.factorial : ℝ) ≤ ((J : ℝ) + 1) ^ j := by
    exact_mod_cast hfac
  calc a ^ j * (j.factorial : ℝ)
      ≤ a ^ j * ((J : ℝ) + 1) ^ j :=
        mul_le_mul_of_nonneg_left hfacR (pow_nonneg ha _)
    _ = (a * ((J : ℝ) + 1)) ^ j := by rw [mul_pow]
    _ ≤ δ ^ j := pow_le_pow_left₀ (mul_nonneg ha (by positivity)) h _

private lemma chargeDrift_sum_half_le (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have hsum : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j
      ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
        hsum.sum_le_tsum (Finset.range J) (fun j _ => by positivity)
    _ = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

private lemma layerTimeRoom_isOpen (r : ℝ) : IsOpen (layerTimeRoom r) := by
  let timeSlice : Set ℂ :=
    ⋃ t : {u : ℝ // u ∈ Icc (0 : ℝ) 1}, Metric.ball (t.val : ℂ) r
  have hEq : layerTimeRoom r = timeSlice := by
    ext s
    simp [timeSlice, layerTimeRoom, Metric.mem_ball, dist_eq_norm]
  rw [hEq]
  exact isOpen_iUnion fun _ => Metric.isOpen_ball

private lemma analyticOnNhd_chargeDriftTerm_slice {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) (w : LayerBoundedPoint S) (ζ : ℂ)
    (j : ℕ) (μ : LayerFastIndex S) (η : ComplexSpace S.ordinaryDimension)
    (U : Set (ℂ × ℂ))
    (hbox : ∀ x ∈ U, (x.1, x.2, η) ∈ oneRateBox S.base.stateCenter
      S.base.parameterCenter (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) :
    AnalyticOnNhd ℂ (fun x => chargeDriftTerm N K w ζ j μ (x.1, x.2, η)) U := by
  have hη : AnalyticOnNhd ℂ (fun _ : ℂ × ℂ => η) U := analyticOnNhd_const
  have hmap : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => (x.1, x.2, η)) U :=
    analyticOnNhd_fst.prod (analyticOnNhd_snd.prod hη)
  have hcoeff : AnalyticOnNhd ℂ
      (fun x : ℂ × ℂ => N.drift j μ (x.1, x.2, η)) U := by
    simpa [Function.comp_def] using
      (N.analytic false j μ).comp hmap hbox
  by_cases hc : chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ
  · have hmon : AnalyticOnNhd ℂ
        (fun _ : ℂ × ℂ => fastMonomial (Fin.append w.1 w.2.1) μ) U := analyticOnNhd_const
    have hζpow : AnalyticOnNhd ℂ
        (fun _ : ℂ × ℂ => ζ ^ (layerLeftCharge S μ - 1)) U := analyticOnNhd_const
    simpa [chargeDriftTerm, hc] using (hcoeff.mul hmon).mul hζpow
  · simpa [chargeDriftTerm, hc] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ × ℂ => (0 : ℂ)) U)

/- Proof sketch. A nonzero retained drift coefficient is balanced by `N.equations.drift_support`. Its two charges are equal, so either retained charge bound puts both charges at most `K`. Positive integer weights then force each coordinate of `μ` to be at most `K`; thus the inner `tsum` is supported on a finite coordinate cube. Write `μ = Fin.append m ν` with its left part `m` fixed. The bounds `N.majorizes` and `N.gevrey` control each term by the corresponding fixed-side majorant. Sum the finitely many possible `m` constants into one `C`; for `j < J`, use `‖h‖ ^ j * j! ≤ δ ^ j` and choose `Cδ = 1/2` to sum the geometric series uniformly in `J`. The drift is a finite sum of analytic coefficient functions. Its bound on the state ball of radius `3 * N.stateRadius` gives, by Cauchy's estimate on disks of radius `N.stateRadius`, a derivative bound on the ball of radius `2 * N.stateRadius`; convexity yields the stated Lipschitz bound. -/
/-- For slow order `J` and inverse clock of size proportional to `1 / J`, the reduced drift is holomorphic in slow time and state on the complex slow-time room and the state ball, with bounds and a state Lipschitz constant independent of `J`. -/
theorem chargeDrift_bounds {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) :
    ∃ δ M L : ℝ, 0 < δ ∧ ∀ (J : ℕ) (w : LayerBoundedPoint S) (ζ h : ℂ)
      (η : ComplexSpace S.ordinaryDimension),
      ‖w.1‖ < N.fastRadius → ‖w.2.1‖ < N.fastRadius → ‖ζ‖ ≤ 1 → ‖h‖ * (J + 1) ≤ δ →
      ‖η - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius →
      AnalyticOnNhd ℂ (fun x : ℂ × ℂ => chargeDrift N K J w (x.1, x.2, η) ζ h)
        (layerTimeRoom (2 * N.timeRadius) ×ˢ
          Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)) ∧
      (∀ s ∈ layerTimeRoom (2 * N.timeRadius),
        ∀ y ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius),
        ‖chargeDrift N K J w (s, y, η) ζ h‖ ≤ M) ∧
      (∀ s ∈ layerTimeRoom (2 * N.timeRadius),
        ∀ y ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius),
        ∀ y' ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius),
        ‖chargeDrift N K J w (s, y, η) ζ h - chargeDrift N K J w (s, y', η) ζ h‖ ≤
          L * ‖y - y'‖) := by
  classical
  let leftSet := chargeDriftLeftIndexSet S K
  let indexSet := chargeDriftIndexSet S K
  let C : ℝ := ∑ m ∈ leftSet, N.constant false (.left m)
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg fun m _ => (N.constant_positive false (.left m)).le
  have hzeroLeft : (fun _ : Fin S.left.count => 0) ∈ leftSet := by
    apply (mem_chargeDriftLeftIndexSet).2
    intro i
    simp
  have hCbound : ∀ m ∈ leftSet, N.constant false (.left m) ≤ C := by
    intro m hm
    dsimp [C]
    exact Finset.single_le_sum (s := leftSet)
      (f := fun m => N.constant false (.left m))
      (fun m _ => (N.constant_positive false (.left m)).le) hm
  have hCpos : 0 < C := by
    have hsingle := hCbound (fun _ : Fin S.left.count => 0) hzeroLeft
    exact (N.constant_positive false (.left (fun _ : Fin S.left.count => 0))).trans_le hsingle
  let δ : ℝ := 1 / (2 * C)
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hCδ : C * δ = 1 / 2 := by
    dsimp [δ]
    field_simp
  let A : ℝ := max 1 N.fastRadius
  let D : ℝ := (indexSet.card : ℝ) * A ^ K
  have hzeroIndex : (0 : LayerFastIndex S) ∈ indexSet := by
    apply (mem_chargeDriftIndexSet).2
    intro i
    exact Nat.zero_le _
  have hcardpos : 0 < (indexSet.card : ℝ) := by
    have hcard : 0 < indexSet.card := Finset.card_pos.mpr ⟨0, hzeroIndex⟩
    exact_mod_cast hcard
  have hDpos : 0 < D := by
    dsimp [D, A]
    positivity
  have hDnonneg : 0 ≤ D := hDpos.le
  let M : ℝ := D * C * 2
  let L : ℝ := M / N.stateRadius
  have hMpos : 0 < M := by
    dsimp [M]
    positivity
  have hLpos : 0 < L := by
    dsimp [L]
    exact div_pos hMpos N.state_positive
  refine ⟨δ, M, L, hδpos, ?_⟩
  intro J w ζ h η hw hw' hζ hh hη
  let U₂ : Set (ℂ × ℂ) :=
    layerTimeRoom (2 * N.timeRadius) ×ˢ
      Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)
  let U₃ : Set (ℂ × ℂ) :=
    layerTimeRoom (2 * N.timeRadius) ×ˢ
      Metric.ball (S.base.stateCenter : ℂ) (3 * N.stateRadius)
  have hU₂open : IsOpen U₂ := by
    dsimp [U₂]
    exact (layerTimeRoom_isOpen _).prod Metric.isOpen_ball
  have hU₃open : IsOpen U₃ := by
    dsimp [U₃]
    exact (layerTimeRoom_isOpen _).prod Metric.isOpen_ball
  have hbox₂ : ∀ x ∈ U₂,
      (x.1, x.2, η) ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) := by
    intro x hx
    rcases hx with ⟨hs, hy⟩
    exact chargeDrift_box_of_args N hs hy hη
  have hbox₃ : ∀ x ∈ U₃,
      (x.1, x.2, η) ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) := by
    intro x hx
    rcases hx with ⟨hs, hy⟩
    exact chargeDrift_box_of_args_three N hs hy hη
  let finiteDrift : ℂ × ℂ → ℂ := fun x =>
    ∑ j ∈ Finset.range J, h ^ j *
      ∑ μ ∈ indexSet, chargeDriftTerm N K w ζ j μ (x.1, x.2, η)
  have hcharge_eq₂ : ∀ x ∈ U₂,
      chargeDrift N K J w (x.1, x.2, η) ζ h = finiteDrift x := by
    intro x hx
    have hxbox := hbox₂ x hx
    dsimp [finiteDrift]
    unfold chargeDrift
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    simpa [chargeDriftTerm] using
      (chargeDrift_inner_eq_sum N K w ζ j (x.1, x.2, η) hxbox)
  have hcharge_eq₃ : ∀ x ∈ U₃,
      chargeDrift N K J w (x.1, x.2, η) ζ h = finiteDrift x := by
    intro x hx
    have hxbox := hbox₃ x hx
    dsimp [finiteDrift]
    unfold chargeDrift
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    simpa [chargeDriftTerm] using
      (chargeDrift_inner_eq_sum N K w ζ j (x.1, x.2, η) hxbox)
  have hfiniteAnalytic (V : Set (ℂ × ℂ)) (hVopen : IsOpen V)
      (hVbox : ∀ x ∈ V,
        (x.1, x.2, η) ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
          (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) :
      AnalyticOnNhd ℂ finiteDrift V := by
    dsimp [finiteDrift]
    apply Finset.analyticOnNhd_fun_sum
    intro j hj
    have hinner : AnalyticOnNhd ℂ
        (fun x : ℂ × ℂ =>
          ∑ μ ∈ indexSet, chargeDriftTerm N K w ζ j μ (x.1, x.2, η)) V := by
      apply Finset.analyticOnNhd_fun_sum
      intro μ hμ
      exact analyticOnNhd_chargeDriftTerm_slice N K w ζ j μ η V hVbox
    exact (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ × ℂ => h ^ j) V).mul hinner
  have hfiniteAnalytic₂ := hfiniteAnalytic U₂ hU₂open hbox₂
  have hfiniteAnalytic₃ := hfiniteAnalytic U₃ hU₃open hbox₃
  have hanalytic : AnalyticOnNhd ℂ
      (fun x : ℂ × ℂ => chargeDrift N K J w (x.1, x.2, η) ζ h) U₂ := by
    apply hfiniteAnalytic₂.congr hU₂open
    intro x hx
    exact (hcharge_eq₂ x hx).symm
  have hinnerBound (s y : ℂ) (hs : s ∈ layerTimeRoom (2 * N.timeRadius))
      (hy : y ∈ Metric.ball (S.base.stateCenter : ℂ) (3 * N.stateRadius)) (j : ℕ) :
      ‖∑ μ ∈ indexSet, chargeDriftTerm N K w ζ j μ (s, y, η)‖ ≤
        D * C ^ (j + 1) * (j.factorial : ℝ) := by
    have hxbox := chargeDrift_box_of_args_three N hs hy hη
    calc ‖∑ μ ∈ indexSet, chargeDriftTerm N K w ζ j μ (s, y, η)‖
        ≤ ∑ μ ∈ indexSet, ‖chargeDriftTerm N K w ζ j μ (s, y, η)‖ := norm_sum_le _ _
      _ ≤ ∑ μ ∈ indexSet,
          (max 1 N.fastRadius) ^ K * C ^ (j + 1) * (j.factorial : ℝ) :=
            Finset.sum_le_sum fun μ hμ =>
              chargeDriftTerm_norm_le N K w ζ j μ (s, y, η) hxbox hw hw' hζ C
                hCnonneg hCbound
      _ = (indexSet.card : ℝ) *
          ((max 1 N.fastRadius) ^ K * C ^ (j + 1) * (j.factorial : ℝ)) := by simp
      _ = D * C ^ (j + 1) * (j.factorial : ℝ) := by
            dsimp [D, A]
            ring
  have hcore (j : ℕ) (hj : j ∈ Finset.range J) :
      ‖h‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ) ≤ C * (1 / 2 : ℝ) ^ j := by
    have hpowfac : ‖h‖ ^ j * (j.factorial : ℝ) ≤ δ ^ j :=
      chargeDrift_norm_pow_factorial_le (by simp only [Finset.mem_range] at hj; omega)
        (norm_nonneg h) hh
    calc ‖h‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ)
        = C * (C ^ j * (‖h‖ ^ j * (j.factorial : ℝ))) := by
          rw [pow_succ]
          ring
      _ ≤ C * (C ^ j * δ ^ j) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpowfac (pow_nonneg hCnonneg _)) hCnonneg
      _ = C * (1 / 2 : ℝ) ^ j := by
            rw [← mul_pow, hCδ]
  have hfiniteBound (s y : ℂ) (hs : s ∈ layerTimeRoom (2 * N.timeRadius))
      (hy : y ∈ Metric.ball (S.base.stateCenter : ℂ) (3 * N.stateRadius)) :
      ‖finiteDrift (s, y)‖ ≤ M := by
    dsimp [finiteDrift]
    calc ‖∑ j ∈ Finset.range J, h ^ j *
          ∑ μ ∈ indexSet, chargeDriftTerm N K w ζ j μ (s, y, η)‖
        ≤ ∑ j ∈ Finset.range J, ‖h ^ j *
            ∑ μ ∈ indexSet, chargeDriftTerm N K w ζ j μ (s, y, η)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range J, D * C * (1 / 2 : ℝ) ^ j := by
            apply Finset.sum_le_sum
            intro j hj
            rw [norm_mul, norm_pow]
            calc ‖h‖ ^ j *
                  ‖∑ μ ∈ indexSet, chargeDriftTerm N K w ζ j μ (s, y, η)‖
                ≤ ‖h‖ ^ j * (D * C ^ (j + 1) * (j.factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hinnerBound s y hs hy j)
                    (pow_nonneg (norm_nonneg h) _)
              _ = D * (‖h‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ)) := by ring
              _ ≤ D * (C * (1 / 2 : ℝ) ^ j) :=
                  mul_le_mul_of_nonneg_left (hcore j hj) hDnonneg
              _ = D * C * (1 / 2 : ℝ) ^ j := by ring
      _ = D * C * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
            calc ∑ j ∈ Finset.range J, D * C * (1 / 2 : ℝ) ^ j
                = ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j * (D * C) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    ring
              _ = (∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j) * (D * C) :=
                    (Finset.sum_mul _ _ _).symm
              _ = D * C * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by ring
      _ ≤ D * C * 2 :=
            mul_le_mul_of_nonneg_left (chargeDrift_sum_half_le J)
              (mul_nonneg hDnonneg hCnonneg)
      _ = M := by rfl
  have hbound : ∀ s ∈ layerTimeRoom (2 * N.timeRadius),
      ∀ y ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius),
      ‖chargeDrift N K J w (s, y, η) ζ h‖ ≤ M := by
    intro s hs y hy
    have hy₃ : y ∈ Metric.ball (S.base.stateCenter : ℂ) (3 * N.stateRadius) := by
      have hy' : ‖y - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy'' : ‖y - (S.base.stateCenter : ℂ)‖ < 3 * N.stateRadius := by
        linarith [N.state_positive]
      simpa [Metric.mem_ball, dist_eq_norm] using hy''
    rw [hcharge_eq₂ (s, y) ⟨hs, hy⟩]
    exact hfiniteBound s y hs hy₃
  have hsliceAnalytic (s : ℂ) (hs : s ∈ layerTimeRoom (2 * N.timeRadius)) :
      AnalyticOnNhd ℂ (fun y : ℂ => finiteDrift (s, y))
        (Metric.ball (S.base.stateCenter : ℂ) (3 * N.stateRadius)) := by
    have hmap : AnalyticOnNhd ℂ (fun y : ℂ => (s, y))
        (Metric.ball (S.base.stateCenter : ℂ) (3 * N.stateRadius)) :=
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => s)
        (Metric.ball (S.base.stateCenter : ℂ) (3 * N.stateRadius))).prod analyticOnNhd_id
    have hmaps : ∀ y ∈ Metric.ball (S.base.stateCenter : ℂ) (3 * N.stateRadius),
        (s, y) ∈ U₃ := by
      intro y hy
      exact ⟨hs, hy⟩
    simpa only [Function.comp_def] using hfiniteAnalytic₃.comp hmap hmaps
  have hderivBound (s : ℂ) (hs : s ∈ layerTimeRoom (2 * N.timeRadius))
      (y : ℂ) (hy : y ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)) :
      ‖deriv (fun z : ℂ => finiteDrift (s, z)) y‖ ≤ L := by
    have hclosed : Metric.closedBall y N.stateRadius ⊆
        Metric.ball (S.base.stateCenter : ℂ) (3 * N.stateRadius) := by
      intro z hz
      have hzy : ‖z - y‖ ≤ N.stateRadius := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hy' : ‖y - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      have htri : ‖z - (S.base.stateCenter : ℂ)‖ ≤
          ‖z - y‖ + ‖y - (S.base.stateCenter : ℂ)‖ := by
        have heq : z - (S.base.stateCenter : ℂ) =
            (z - y) + (y - (S.base.stateCenter : ℂ)) := by ring
        rw [heq]
        exact norm_add_le _ _
      have hz' : ‖z - (S.base.stateCenter : ℂ)‖ < 3 * N.stateRadius := by
        linarith [htri, hzy, hy']
      simpa [Metric.mem_ball, dist_eq_norm] using hz'
    have hdiff := (hsliceAnalytic s hs).differentiableOn
    have hdc := hdiff.diffContOnCl_ball hclosed
    have hsphere : ∀ z ∈ Metric.sphere y N.stateRadius,
        ‖finiteDrift (s, z)‖ ≤ M := by
      intro z hz
      exact hfiniteBound s z hs (hclosed (Metric.sphere_subset_closedBall hz))
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      N.state_positive hdc hsphere
    simpa [L] using hcauchy
  have hlipschitz : ∀ s ∈ layerTimeRoom (2 * N.timeRadius),
      ∀ y ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius),
      ∀ y' ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius),
      ‖chargeDrift N K J w (s, y, η) ζ h - chargeDrift N K J w (s, y', η) ζ h‖ ≤
        L * ‖y - y'‖ := by
    intro s hs y hy y' hy'
    rw [hcharge_eq₂ (s, y) ⟨hs, hy⟩, hcharge_eq₂ (s, y') ⟨hs, hy'⟩]
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hsliceAnalytic s hs z
        (Metric.ball_subset_ball (by linarith [N.state_positive]) hz)).differentiableAt)
      (fun z hz => hderivBound s hs z hz)
      (convex_ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)) hy' hy
  exact ⟨hanalytic, hbound, hlipschitz⟩

end Hilbert16.OneRateLayers
