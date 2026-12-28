import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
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
import Hilbert16.OneRateLayers.ChargeStripBasics
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.DriftBounds
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# The drift charge strip
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private def driftStripCube (S : LayerSpec) (K : ℕ) : Finset (LayerFastIndex S) :=
  Fintype.piFinset fun _ : Fin (layerFastDimension S) => Finset.range (K + 1)

private lemma mem_driftStripCube {S : LayerSpec} {K : ℕ}
    {μ : LayerFastIndex S} :
    μ ∈ driftStripCube S K ↔ ∀ i, μ i ≤ K := by
  simp [driftStripCube, Fintype.mem_piFinset, Finset.mem_range]

private def driftStripLeftCube (S : LayerSpec) (K : ℕ) :
    Finset (Fin S.left.count → ℕ) :=
  Fintype.piFinset fun _ : Fin S.left.count => Finset.range (K + 1)

private lemma mem_driftStripLeftCube {S : LayerSpec} {K : ℕ}
    {m : Fin S.left.count → ℕ} :
    m ∈ driftStripLeftCube S K ↔ ∀ i, m i ≤ K := by
  simp [driftStripLeftCube, Fintype.mem_piFinset, Finset.mem_range]

private lemma driftStripCube_mono {S : LayerSpec} {K K' : ℕ}
    (hK : K ≤ K') : driftStripCube S K ⊆ driftStripCube S K' := by
  intro μ hμ
  apply mem_driftStripCube.mpr
  intro i
  exact (mem_driftStripCube.mp hμ i).trans hK

private lemma driftStrip_leftCoordinate_le (S : LayerSpec) (μ : LayerFastIndex S)
    (i : Fin S.left.count) :
    μ (Fin.castAdd S.right.count i) ≤ layerLeftCharge S μ := by
  have hw : 1 ≤ S.left.weight i := Nat.succ_le_of_lt (S.left.positive i)
  have hm : μ (Fin.castAdd S.right.count i) ≤
      S.left.weight i * μ (Fin.castAdd S.right.count i) := by
    simpa only [one_mul] using Nat.mul_le_mul_right _ hw
  change μ (Fin.castAdd S.right.count i) ≤
    ∑ j : Fin S.left.count, S.left.weight j * μ (Fin.castAdd S.right.count j)
  calc
    μ (Fin.castAdd S.right.count i) ≤
        S.left.weight i * μ (Fin.castAdd S.right.count i) := hm
    _ ≤ ∑ j : Fin S.left.count, S.left.weight j * μ (Fin.castAdd S.right.count j) :=
      Finset.single_le_sum
        (f := fun j : Fin S.left.count => S.left.weight j * μ (Fin.castAdd S.right.count j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma driftStrip_rightCoordinate_le (S : LayerSpec) (μ : LayerFastIndex S)
    (i : Fin S.right.count) :
    μ (Fin.natAdd S.left.count i) ≤ layerRightCharge S μ := by
  have hw : 1 ≤ S.right.weight i := Nat.succ_le_of_lt (S.right.positive i)
  have hm : μ (Fin.natAdd S.left.count i) ≤
      S.right.weight i * μ (Fin.natAdd S.left.count i) := by
    simpa only [one_mul] using Nat.mul_le_mul_right _ hw
  change μ (Fin.natAdd S.left.count i) ≤
    ∑ j : Fin S.right.count, S.right.weight j * μ (Fin.natAdd S.left.count j)
  calc
    μ (Fin.natAdd S.left.count i) ≤
        S.right.weight i * μ (Fin.natAdd S.left.count i) := hm
    _ ≤ ∑ j : Fin S.right.count, S.right.weight j * μ (Fin.natAdd S.left.count j) :=
      Finset.single_le_sum
        (f := fun j : Fin S.right.count => S.right.weight j * μ (Fin.natAdd S.left.count j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma driftStrip_leftDegree_le_charge (S : LayerSpec) (μ : LayerFastIndex S) :
    additiveFastDegree (fun i => μ (Fin.castAdd S.right.count i)) ≤ layerLeftCharge S μ := by
  unfold additiveFastDegree layerLeftCharge
  apply Finset.sum_le_sum
  intro i hi
  have hw : 1 ≤ S.left.weight i := Nat.succ_le_of_lt (S.left.positive i)
  simpa only [one_mul] using Nat.mul_le_mul_right _ hw

private lemma driftStrip_splitIndex (S : LayerSpec) (μ : LayerFastIndex S) :
    (LayerTailRequest.left (fun i => μ (Fin.castAdd S.right.count i))).index
      (fun i => μ (Fin.natAdd S.left.count i)) = μ := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · change Fin.append _ _ (Fin.castAdd S.right.count i) = _
    exact Fin.append_left _ _ _
  · change Fin.append _ _ (Fin.natAdd S.left.count i) = _
    exact Fin.append_right _ _ _

private lemma driftStrip_degree_append {a b : ℕ} (m : Fin a → ℕ) (ν : Fin b → ℕ) :
    additiveFastDegree (Fin.append m ν) = additiveFastDegree m + additiveFastDegree ν := by
  simp only [additiveFastDegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private lemma driftStrip_fastMonomial_norm_le {S : LayerSpec}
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
  calc
    ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ =
        ∏ i : Fin (layerFastDimension S),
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

private def driftStripTerm {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) (w : LayerBoundedPoint S)
    (ζ : ℂ) (j : ℕ) (μ : LayerFastIndex S)
    (x : OneRatePoint S.ordinaryDimension) : ℂ :=
  if chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ then
    N.drift j μ x * fastMonomial (Fin.append w.1 w.2.1) μ *
      ζ ^ (layerLeftCharge S μ - 1)
  else 0

private lemma driftStripTerm_diff_eq {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) {K K' : ℕ} (hK : K ≤ K')
    (w : LayerBoundedPoint S) (ζ : ℂ) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (μ : LayerFastIndex S) :
    driftStripTerm N K' w ζ j μ x - driftStripTerm N K w ζ j μ x =
      if chargeRetained S K' μ ∧ ¬ chargeRetained S K μ ∧
          1 ≤ layerLeftCharge S μ then
        N.drift j μ x * fastMonomial (Fin.append w.1 w.2.1) μ *
          ζ ^ (layerLeftCharge S μ - 1)
      else 0 := by
  classical
  by_cases hret' : chargeRetained S K' μ
  · by_cases hret : chargeRetained S K μ
    · by_cases hleft : 1 ≤ layerLeftCharge S μ
      · simp [driftStripTerm, hret', hret, hleft]
      · simp [driftStripTerm, hret', hret, hleft]
    · by_cases hleft : 1 ≤ layerLeftCharge S μ
      · simp [driftStripTerm, hret', hret, hleft]
      · simp [driftStripTerm, hret', hret, hleft]
  · have hret : ¬ chargeRetained S K μ := by
      intro hret
      rcases hret with hleft | hright
      · exact hret' (Or.inl (hleft.trans hK))
      · exact hret' (Or.inr (hright.trans hK))
    simp [driftStripTerm, hret', hret]

private lemma driftStripTerm_zero_of_not_mem {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) (w : LayerBoundedPoint S)
    (ζ : ℂ) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    {μ : LayerFastIndex S} (hμ : μ ∉ driftStripCube S K) :
    driftStripTerm N K w ζ j μ x = 0 := by
  by_cases hcond : chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ
  · have hleft : 1 ≤ layerLeftCharge S μ := hcond.2
    have hret : chargeRetained S K μ := hcond.1
    by_cases hzero : N.drift j μ x = 0
    · simp [driftStripTerm, hcond, hzero]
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
        · exact (driftStrip_leftCoordinate_le S μ i).trans hleftle
        · have hrightle : layerRightCharge S μ ≤ K := by
            rw [hcharges]
            exact hleftle
          exact (driftStrip_rightCoordinate_le S μ i).trans hrightle
      exact (hμ (mem_driftStripCube.mpr hcoords)).elim
  · simp [driftStripTerm, hcond]

private lemma driftStrip_inner_eq_cube {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) (w : LayerBoundedPoint S)
    (ζ : ℂ) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) :
    (∑' μ : LayerFastIndex S, driftStripTerm N K w ζ j μ x) =
      ∑ μ ∈ driftStripCube S K, driftStripTerm N K w ζ j μ x := by
  classical
  refine tsum_eq_sum (s := driftStripCube S K) ?_
  intro μ hμ
  exact driftStripTerm_zero_of_not_mem N K w ζ j x hx hμ

private lemma driftStrip_inner_eq_larger_cube {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) {K K' : ℕ} (hK : K ≤ K')
    (w : LayerBoundedPoint S) (ζ : ℂ) (j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) :
    (∑' μ : LayerFastIndex S, driftStripTerm N K w ζ j μ x) =
      ∑ μ ∈ driftStripCube S K', driftStripTerm N K w ζ j μ x := by
  classical
  refine tsum_eq_sum (s := driftStripCube S K') ?_
  intro μ hμ
  have hnot : μ ∉ driftStripCube S K := by
    intro hmem
    exact hμ (driftStripCube_mono hK hmem)
  exact driftStripTerm_zero_of_not_mem N K w ζ j x hx hnot

private def driftStripCoeffBound {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K j : ℕ) : ℝ :=
  ∑ m ∈ driftStripLeftCube S K,
    N.constant false (.left m) ^ (j + 1) * (j.factorial : ℝ)

private lemma driftStripCoeffBound_nonneg {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K j : ℕ) :
    0 ≤ driftStripCoeffBound N K j := by
  unfold driftStripCoeffBound
  apply Finset.sum_nonneg
  intro m hm
  exact mul_nonneg
    (pow_nonneg (N.constant_positive false (.left m)).le _)
    (Nat.cast_nonneg _)

private lemma driftStrip_active_term_bound {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K K' j : ℕ) (w : LayerBoundedPoint S)
    (ζ : ℂ) (μ : LayerFastIndex S) (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (hw : ‖w.1‖ < N.fastRadius) (hw' : ‖w.2.1‖ < N.fastRadius)
    (hζ : ‖ζ‖ ≤ 1) (hret : chargeRetained S K' μ)
    (hnot : ¬ chargeRetained S K μ)
    (hleft : 1 ≤ layerLeftCharge S μ) :
    ‖N.drift j μ x * fastMonomial (Fin.append w.1 w.2.1) μ *
        ζ ^ (layerLeftCharge S μ - 1)‖ ≤
      (max 1 N.fastRadius) ^ K' * driftStripCoeffBound N K' j * ‖ζ‖ ^ K := by
  by_cases hzero : N.drift j μ x = 0
  · simp [hzero]
    exact mul_nonneg
      (mul_nonneg (pow_nonneg (by positivity : 0 ≤ max 1 N.fastRadius) _)
        (driftStripCoeffBound_nonneg N K' j))
      (pow_nonneg (norm_nonneg ζ) K)
  · let m : Fin S.left.count → ℕ := fun i => μ (Fin.castAdd S.right.count i)
    let ν : Fin (LayerTailRequest.left m).dimension → ℕ :=
      fun i => μ (Fin.natAdd S.left.count i)
    have hsupp := N.equations.drift_support j μ x hx
    have hbal : layerImbalance S μ = 0 := by
      by_contra hbal
      exact hzero (hsupp (Or.inr hbal))
    have hcharges : layerRightCharge S μ = layerLeftCharge S μ := by
      unfold layerImbalance at hbal
      exact_mod_cast (sub_eq_zero.mp hbal)
    have hleftle : layerLeftCharge S μ ≤ K' := by
      rcases hret with hl | hr
      · exact hl
      · rw [hcharges] at hr
        exact hr
    have hmcoords : ∀ i, m i ≤ K' := by
      intro i
      dsimp [m]
      exact (driftStrip_leftCoordinate_le S μ i).trans hleftle
    have hm : m ∈ driftStripLeftCube S K' := mem_driftStripLeftCube.mpr hmcoords
    have hindex : (LayerTailRequest.left m).index ν = μ := by
      change (LayerTailRequest.left
        (fun i => μ (Fin.castAdd S.right.count i))).index
          (fun i => μ (Fin.natAdd S.left.count i)) = μ
      exact driftStrip_splitIndex S μ
    have hdeg_m : additiveFastDegree m ≤ K' := by
      calc
        additiveFastDegree m =
            additiveFastDegree (fun i => μ (Fin.castAdd S.right.count i)) := rfl
        _ ≤ layerLeftCharge S μ := driftStrip_leftDegree_le_charge S μ
        _ ≤ K' := hleftle
    have hdegsplit : additiveFastDegree μ = additiveFastDegree m + additiveFastDegree ν := by
      calc
        additiveFastDegree μ = additiveFastDegree ((LayerTailRequest.left m).index ν) := by
          rw [hindex]
        _ = additiveFastDegree m + additiveFastDegree ν := driftStrip_degree_append m ν
    have hmajor := N.majorizes false (.left m) j ν x hx
    have hcoef : ‖N.drift j μ x‖ ≤ N.majorant false (.left m) j ν := by
      rw [← hindex]
      simpa [LayerTailRequest.index] using hmajor
    have hweighted : N.majorant false (.left m) j ν *
        N.fastRadius ^ additiveFastDegree ν ≤
        (N.constant false (.left m)) ^ (j + 1) * (j.factorial : ℝ) := by
      calc
        N.majorant false (.left m) j ν * N.fastRadius ^ additiveFastDegree ν
            ≤ ∑' ν' : Fin (LayerTailRequest.left m).dimension → ℕ,
                N.majorant false (.left m) j ν' * N.fastRadius ^ additiveFastDegree ν' :=
              (N.summable false (.left m) j).le_tsum ν (by
                intro ν' hν'
                exact mul_nonneg (N.majorant_nonnegative false (.left m) j ν')
                  (pow_nonneg N.fast_positive.le _))
        _ ≤ (N.constant false (.left m)) ^ (j + 1) * (j.factorial : ℝ) :=
          N.gevrey false (.left m) j
    have hconstsum : (N.constant false (.left m)) ^ (j + 1) * (j.factorial : ℝ) ≤
        driftStripCoeffBound N K' j := by
      unfold driftStripCoeffBound
      exact Finset.single_le_sum (s := driftStripLeftCube S K')
        (f := fun m => N.constant false (.left m) ^ (j + 1) * (j.factorial : ℝ))
        (fun m hm => mul_nonneg
          (pow_nonneg (N.constant_positive false (.left m)).le _)
          (Nat.cast_nonneg _)) hm
    have hfast_le : N.fastRadius ^ additiveFastDegree m ≤
        (max 1 N.fastRadius) ^ K' := by
      have hbase : N.fastRadius ≤ max 1 N.fastRadius := le_max_right _ _
      have hone : 1 ≤ max 1 N.fastRadius := le_max_left _ _
      calc
        N.fastRadius ^ additiveFastDegree m ≤
            (max 1 N.fastRadius) ^ additiveFastDegree m :=
          pow_le_pow_left₀ N.fast_positive.le hbase _
        _ ≤ (max 1 N.fastRadius) ^ K' := pow_le_pow_right₀ hone hdeg_m
    have hmono := driftStrip_fastMonomial_norm_le N w hw hw' μ
    have hmono' : ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ ≤
        (max 1 N.fastRadius) ^ K' * N.fastRadius ^ additiveFastDegree ν := by
      calc
        ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ ≤ N.fastRadius ^ additiveFastDegree μ := hmono
        _ = N.fastRadius ^ additiveFastDegree m * N.fastRadius ^ additiveFastDegree ν := by
          rw [hdegsplit, pow_add]
        _ ≤ (max 1 N.fastRadius) ^ K' * N.fastRadius ^ additiveFastDegree ν :=
          mul_le_mul_of_nonneg_right hfast_le (pow_nonneg N.fast_positive.le _)
    have hchargeLower := (omitted_charge_lower_bounds hnot).1
    have hexp : K ≤ layerLeftCharge S μ - 1 := by omega
    have hζpow : ‖ζ ^ (layerLeftCharge S μ - 1)‖ ≤ ‖ζ‖ ^ K := by
      rw [norm_pow]
      have hdecomp : layerLeftCharge S μ - 1 = K + (layerLeftCharge S μ - 1 - K) := by
        omega
      rw [hdecomp, pow_add]
      calc
        ‖ζ‖ ^ K * ‖ζ‖ ^ (layerLeftCharge S μ - 1 - K) ≤ ‖ζ‖ ^ K * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hζ)
            (pow_nonneg (norm_nonneg _) _)
        _ = ‖ζ‖ ^ K := by rw [mul_one]
    have hTnonneg : 0 ≤ driftStripCoeffBound N K' j := driftStripCoeffBound_nonneg N K' j
    have hnorm :
        ‖N.drift j μ x * fastMonomial (Fin.append w.1 w.2.1) μ *
          ζ ^ (layerLeftCharge S μ - 1)‖ =
        ‖N.drift j μ x‖ * ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ *
          ‖ζ ^ (layerLeftCharge S μ - 1)‖ := by
      rw [norm_mul, norm_mul]
    rw [hnorm]
    calc
      ‖N.drift j μ x‖ * ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ *
          ‖ζ ^ (layerLeftCharge S μ - 1)‖
          ≤ N.majorant false (.left m) j ν *
              ((max 1 N.fastRadius) ^ K' * N.fastRadius ^ additiveFastDegree ν) *
                ‖ζ‖ ^ K := by
            calc
              (‖N.drift j μ x‖ * ‖fastMonomial (Fin.append w.1 w.2.1) μ‖) *
                    ‖ζ ^ (layerLeftCharge S μ - 1)‖
                  ≤ (N.majorant false (.left m) j ν *
                      ‖fastMonomial (Fin.append w.1 w.2.1) μ‖) *
                      ‖ζ ^ (layerLeftCharge S μ - 1)‖ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)) (norm_nonneg _)
              _ ≤ (N.majorant false (.left m) j ν *
                    ((max 1 N.fastRadius) ^ K' * N.fastRadius ^ additiveFastDegree ν)) *
                    ‖ζ ^ (layerLeftCharge S μ - 1)‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hmono'
                      (N.majorant_nonnegative false (.left m) j ν)) (norm_nonneg _)
              _ ≤ (N.majorant false (.left m) j ν *
                    ((max 1 N.fastRadius) ^ K' * N.fastRadius ^ additiveFastDegree ν)) *
                    ‖ζ‖ ^ K :=
                  mul_le_mul_of_nonneg_left hζpow
                    (mul_nonneg (N.majorant_nonnegative false (.left m) j ν)
                      (mul_nonneg (by positivity)
                        (pow_nonneg N.fast_positive.le _)))
      _ = (max 1 N.fastRadius) ^ K' *
          (N.majorant false (.left m) j ν * N.fastRadius ^ additiveFastDegree ν) *
            ‖ζ‖ ^ K := by ring
      _ ≤ (max 1 N.fastRadius) ^ K' *
          ((N.constant false (.left m)) ^ (j + 1) * (j.factorial : ℝ)) *
            ‖ζ‖ ^ K :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hweighted (by positivity))
            (pow_nonneg (norm_nonneg ζ) K)
      _ ≤ (max 1 N.fastRadius) ^ K' * driftStripCoeffBound N K' j * ‖ζ‖ ^ K :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hconstsum (by positivity))
            (pow_nonneg (norm_nonneg ζ) K)

/- Task sheet. source: `07-regular.tex:340–365` (balanced drift `∑_{k ≤ K} P^k C_k`, every nonconstant balanced monomial has
`A = B = k ≥ 1`), `07-regular.tex:184–303`. idea: as `chargeTransform_strip_right` with `kind = false`: both drift tsums are
summable by `layer_retained_tail_bound N false` (weights `‖fastMonomial (Fin.append w.1 w.2.1) μ‖`; the factor
`‖ζ‖ ^ (leftCharge - 1) ≤ 1` and the condition `1 ≤ leftCharge` only decrease the terms), their difference is the strip tsum, and
on the strip `leftCharge ≥ K + 1` (`omitted_charge_lower_bounds`) gives `‖ζ‖ ^ (leftCharge - 1) ≤ ‖ζ‖ ^ K`. constants:
`C := ∑_{j<J} C_j`, `C_j` from `layer_retained_tail_bound N false K' j`. -/
/-- The balanced drift differs between two charge budgets by the `K`-th power of the layer exponential: the added charges `k`
carry `ζ ^ (k - 1)` with `k - 1 ≥ K`. -/
theorem chargeDrift_strip {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N) {K K' : ℕ} (hK : K ≤ K')
    (J : ℕ) (w : LayerBoundedPoint S)
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : OneRatePoint S.ordinaryDimension) (ζ h : ℂ),
      x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) →
      ‖ζ‖ ≤ 1 → ‖h‖ ≤ 1 →
      ‖chargeDrift N K' J w x ζ h - chargeDrift N K J w x ζ h‖ ≤ C * ‖ζ‖ ^ K := by
  classical
  let indexSet := driftStripCube S K'
  let A : ℝ := max 1 N.fastRadius
  let C : ℝ := (indexSet.card : ℝ) * A ^ K' *
    ∑ j ∈ Finset.range J, driftStripCoeffBound N K' j
  have hApos : 0 ≤ A := by
    dsimp [A]
    positivity
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range J, driftStripCoeffBound N K' j := by
    apply Finset.sum_nonneg
    intro j hj
    exact driftStripCoeffBound_nonneg N K' j
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hfast : 2 * B.amplitude < N.fastRadius := by
    have hroom := B.amplitude_room
    have hroom' : min S.profileRadius (min R.fastRadius N.fastRadius) ≤ N.fastRadius :=
      (min_le_right _ _).trans (min_le_right _ _)
    have ha := B.amplitude_positive
    linarith
  have hwl : ‖w.1‖ < N.fastRadius := by
    have hw' : ‖w.1‖ < 2 * B.amplitude := hw.1
    exact hw'.trans hfast
  have hwr : ‖w.2.1‖ < N.fastRadius := by
    have hw' : ‖w.2.1‖ < 2 * B.amplitude := hw.2.1
    exact hw'.trans hfast
  refine ⟨C, hCnonneg, ?_⟩
  intro x ζ h hx hζ hh
  have htermBound (j : ℕ) (μ : LayerFastIndex S)
      (hμ : μ ∈ indexSet) :
      ‖driftStripTerm N K' w ζ j μ x - driftStripTerm N K w ζ j μ x‖ ≤
        A ^ K' * driftStripCoeffBound N K' j * ‖ζ‖ ^ K := by
    rw [driftStripTerm_diff_eq (N := N) (K := K) (K' := K') (w := w)
      (ζ := ζ) (j := j) (x := x) hK μ]
    by_cases hstrip : chargeRetained S K' μ ∧ ¬ chargeRetained S K μ ∧
        1 ≤ layerLeftCharge S μ
    · simp [hstrip]
      simpa [A, norm_mul] using
        (driftStrip_active_term_bound N K K' j w ζ μ x hx hwl hwr hζ
          hstrip.1 hstrip.2.1 hstrip.2.2)
    · simp [hstrip]
      exact mul_nonneg (mul_nonneg (pow_nonneg hApos _) (driftStripCoeffBound_nonneg N K' j))
        (pow_nonneg (norm_nonneg ζ) K)
  have hinnerK' (j : ℕ) :
      (∑' μ : LayerFastIndex S, driftStripTerm N K' w ζ j μ x) =
        ∑ μ ∈ indexSet, driftStripTerm N K' w ζ j μ x := by
    simpa [indexSet] using driftStrip_inner_eq_cube N K' w ζ j x hx
  have hinnerK (j : ℕ) :
      (∑' μ : LayerFastIndex S, driftStripTerm N K w ζ j μ x) =
        ∑ μ ∈ indexSet, driftStripTerm N K w ζ j μ x := by
    simpa [indexSet] using driftStrip_inner_eq_larger_cube N hK w ζ j x hx
  have hchargeK' : chargeDrift N K' J w x ζ h =
      ∑ j ∈ Finset.range J, h ^ j *
        ∑ μ ∈ indexSet, driftStripTerm N K' w ζ j μ x := by
    unfold chargeDrift
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    exact hinnerK' j
  have hchargeK : chargeDrift N K J w x ζ h =
      ∑ j ∈ Finset.range J, h ^ j *
        ∑ μ ∈ indexSet, driftStripTerm N K w ζ j μ x := by
    unfold chargeDrift
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    exact hinnerK j
  have hdiff : chargeDrift N K' J w x ζ h - chargeDrift N K J w x ζ h =
      ∑ j ∈ Finset.range J, ∑ μ ∈ indexSet,
        h ^ j * (driftStripTerm N K' w ζ j μ x - driftStripTerm N K w ζ j μ x) := by
    rw [hchargeK', hchargeK]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    calc
      h ^ j * ∑ μ ∈ indexSet, driftStripTerm N K' w ζ j μ x -
          h ^ j * ∑ μ ∈ indexSet, driftStripTerm N K w ζ j μ x =
        (∑ μ ∈ indexSet, h ^ j * driftStripTerm N K' w ζ j μ x) -
          ∑ μ ∈ indexSet, h ^ j * driftStripTerm N K w ζ j μ x := by
            rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ μ ∈ indexSet,
          (h ^ j * driftStripTerm N K' w ζ j μ x - h ^ j * driftStripTerm N K w ζ j μ x) :=
            by rw [← Finset.sum_sub_distrib]
      _ = ∑ μ ∈ indexSet,
          h ^ j * (driftStripTerm N K' w ζ j μ x - driftStripTerm N K w ζ j μ x) := by
            apply Finset.sum_congr rfl
            intro μ hμ
            ring
  calc
    ‖chargeDrift N K' J w x ζ h - chargeDrift N K J w x ζ h‖ =
        ‖∑ j ∈ Finset.range J, ∑ μ ∈ indexSet,
          h ^ j * (driftStripTerm N K' w ζ j μ x - driftStripTerm N K w ζ j μ x)‖ := by
            rw [hdiff]
    _ ≤ ∑ j ∈ Finset.range J, ‖∑ μ ∈ indexSet,
          h ^ j * (driftStripTerm N K' w ζ j μ x - driftStripTerm N K w ζ j μ x)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range J, ∑ μ ∈ indexSet,
          ‖h ^ j * (driftStripTerm N K' w ζ j μ x - driftStripTerm N K w ζ j μ x)‖ := by
            apply Finset.sum_le_sum
            intro j hj
            exact norm_sum_le _ _
    _ = ∑ j ∈ Finset.range J, ∑ μ ∈ indexSet,
          (‖h‖ ^ j *
            ‖driftStripTerm N K' w ζ j μ x - driftStripTerm N K w ζ j μ x‖) := by
            apply Finset.sum_congr rfl
            intro j hj
            apply Finset.sum_congr rfl
            intro μ hμ
            simp [norm_pow]
    _ ≤ ∑ j ∈ Finset.range J, ∑ μ ∈ indexSet,
          (A ^ K' * driftStripCoeffBound N K' j * ‖ζ‖ ^ K) := by
            apply Finset.sum_le_sum
            intro j hj
            apply Finset.sum_le_sum
            intro μ hμ
            calc
              ‖h‖ ^ j *
                  ‖driftStripTerm N K' w ζ j μ x - driftStripTerm N K w ζ j μ x‖
                  ≤ 1 * (A ^ K' * driftStripCoeffBound N K' j * ‖ζ‖ ^ K) :=
                    mul_le_mul
                      (pow_le_one₀ (norm_nonneg h) hh)
                      (htermBound j μ hμ)
                      (by positivity)
                      (by positivity)
              _ = A ^ K' * driftStripCoeffBound N K' j * ‖ζ‖ ^ K := by simp
    _ = C * ‖ζ‖ ^ K := by
          dsimp [C, indexSet]
          calc
            ∑ j ∈ Finset.range J, ∑ μ ∈ driftStripCube S K',
                (A ^ K' * driftStripCoeffBound N K' j * ‖ζ‖ ^ K) =
              ((driftStripCube S K').card : ℝ) * A ^ K' *
                (∑ j ∈ Finset.range J, driftStripCoeffBound N K' j) * ‖ζ‖ ^ K := by
                  calc
                    ∑ j ∈ Finset.range J, ∑ μ ∈ driftStripCube S K',
                        (A ^ K' * driftStripCoeffBound N K' j * ‖ζ‖ ^ K) =
                      ∑ j ∈ Finset.range J,
                        ((driftStripCube S K').card : ℝ) *
                          (A ^ K' * driftStripCoeffBound N K' j * ‖ζ‖ ^ K) := by
                            apply Finset.sum_congr rfl
                            intro j hj
                            simp
                    _ = ((driftStripCube S K').card : ℝ) * A ^ K' *
                        (∑ j ∈ Finset.range J, driftStripCoeffBound N K' j) * ‖ζ‖ ^ K := by
                          calc
                            ∑ j ∈ Finset.range J,
                                ((driftStripCube S K').card : ℝ) *
                                  (A ^ K' * driftStripCoeffBound N K' j * ‖ζ‖ ^ K) =
                              ∑ j ∈ Finset.range J,
                                (((driftStripCube S K').card : ℝ) * A ^ K' * ‖ζ‖ ^ K) *
                                  driftStripCoeffBound N K' j := by
                                    apply Finset.sum_congr rfl
                                    intro j hj
                                    ring
                            _ = (((driftStripCube S K').card : ℝ) * A ^ K' * ‖ζ‖ ^ K) *
                                (∑ j ∈ Finset.range J, driftStripCoeffBound N K' j) :=
                                  (Finset.mul_sum _ _ _).symm
                            _ = ((driftStripCube S K').card : ℝ) * A ^ K' *
                                (∑ j ∈ Finset.range J, driftStripCoeffBound N K' j) * ‖ζ‖ ^ K := by
                                  ring
            _ = C * ‖ζ‖ ^ K := by ring

end Hilbert16.OneRateLayers
