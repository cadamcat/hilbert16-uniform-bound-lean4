import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputCoordinate
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.Pending.AnalyticCongr
import Hilbert16.MixedLayers.Pending.CompositionCongr
import Hilbert16.MixedLayers.Pending.FastBetaInverseSlopeGerm
import Hilbert16.MixedLayers.Pending.FastInputLogInverseSlopeGerm
import Hilbert16.MixedLayers.Pending.FieldTaylorAnalytic
import Hilbert16.MixedLayers.Pending.OperationAnalytic
import Hilbert16.MixedLayers.Pending.ProductAnalytic
import Hilbert16.MixedLayers.Pending.ProductCongr
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology BigOperators ENNReal NNReal Interval

private theorem substitution_left_intercept_norm_le (S : MixedSpec)
    (j : Fin S.left.count) :
    ‖(S.left.intercept j : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) := by
  have hsum : ‖(S.left.intercept j : ℂ)‖₊ ≤
      ∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊ :=
    Finset.univ.single_le_sum
      (fun i hi => (bot_le : (0 : ℝ≥0) ≤ ‖(S.left.intercept i : ℂ)‖₊))
      (Finset.mem_univ j)
  have hsizeNN : ‖(S.left.intercept j : ℂ)‖₊ ≤ fastImbalanceSize S := by
    unfold fastImbalanceSize
    calc
      _ ≤ ∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊ := hsum
      _ ≤ (∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊) +
          (1 + ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊) :=
            le_add_of_nonneg_right (by positivity)
      _ = 1 + (∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊) +
          ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊ := by ring
  have hsizeR' : (‖(S.left.intercept j : ℂ)‖₊ : ℝ) ≤ (fastImbalanceSize S : ℝ) := by
    exact_mod_cast hsizeNN
  simpa only [coe_nnnorm] using hsizeR'

private theorem substitution_right_intercept_norm_le (S : MixedSpec)
    (j : Fin S.right.count) :
    ‖(S.right.intercept j : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) := by
  have hsum : ‖(S.right.intercept j : ℂ)‖₊ ≤
      ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊ :=
    Finset.univ.single_le_sum
      (fun i hi => (bot_le : (0 : ℝ≥0) ≤ ‖(S.right.intercept i : ℂ)‖₊))
      (Finset.mem_univ j)
  have hsizeNN : ‖(S.right.intercept j : ℂ)‖₊ ≤ fastImbalanceSize S := by
    unfold fastImbalanceSize
    calc
      _ ≤ ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊ := hsum
      _ ≤ (1 + ∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊) +
          (∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊) :=
            le_add_of_nonneg_left (by positivity)
      _ = 1 + (∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊) +
          ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊ := by ring
  have hsizeR' : (‖(S.right.intercept j : ℂ)‖₊ : ℝ) ≤ (fastImbalanceSize S : ℝ) := by
    exact_mod_cast hsizeNN
  simpa only [coe_nnnorm] using hsizeR'

private theorem substitution_mixedLeftCost_norm_le (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖(mixedLeftCost S false μ : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) *
      (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
  unfold mixedLeftCost
  push_cast
  calc
    _ ≤ ∑ j : Fin S.left.count,
        ‖((S.left.intercept j : ℚ) * (μ (Fin.castAdd S.right.count j) : ℚ) : ℂ)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j : Fin S.left.count,
        (fastImbalanceSize S : ℝ) * (μ (Fin.castAdd S.right.count j) : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_mul]
          have hcast : ((μ (Fin.castAdd S.right.count j) : ℚ) : ℂ) =
              (μ (Fin.castAdd S.right.count j) : ℂ) := by norm_cast
          rw [hcast, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right (substitution_left_intercept_norm_le S j)
            (Nat.cast_nonneg _)
    _ = (fastImbalanceSize S : ℝ) *
        (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
          rw [Finset.mul_sum]

private theorem substitution_mixedRightCost_norm_le (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖(mixedRightCost S false μ : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) *
      (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) := by
  unfold mixedRightCost
  push_cast
  calc
    _ ≤ ∑ j : Fin S.right.count,
        ‖((S.right.intercept j : ℚ) * (μ (Fin.natAdd S.left.count j) : ℚ) : ℂ)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j : Fin S.right.count,
        (fastImbalanceSize S : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_mul]
          have hcast : ((μ (Fin.natAdd S.left.count j) : ℚ) : ℂ) =
              (μ (Fin.natAdd S.left.count j) : ℂ) := by norm_cast
          rw [hcast, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right (substitution_right_intercept_norm_le S j)
            (Nat.cast_nonneg _)
    _ = (fastImbalanceSize S : ℝ) *
        (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) := by
          rw [Finset.mul_sum]

private theorem substitution_norm_imbalance_degree (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖(mixedChartImbalance S μ : ℂ)‖ ≤
      (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
  rw [mixedChartImbalance]
  push_cast
  calc
    _ ≤ ‖(mixedChartRightCharge S μ : ℂ)‖ +
        ‖(mixedChartLeftCharge S μ : ℂ)‖ := norm_sub_le _ _
    _ ≤ (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) +
        (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) :=
      add_le_add (substitution_mixedRightCost_norm_le S μ)
        (substitution_mixedLeftCost_norm_le S μ)
    _ = (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
      have hdeg : additiveFastDegree μ =
          (∑ j : Fin S.left.count, μ (Fin.castAdd S.right.count j)) +
            ∑ j : Fin S.right.count, μ (Fin.natAdd S.left.count j) := by
        simp [additiveFastDegree, Fin.sum_univ_add]
      rw [show (additiveFastDegree μ : ℝ) =
          (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) +
            ∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ) by
          exact_mod_cast hdeg]
      ring

private def substitutionTupleToCS (n : ℕ) :
    (ComplexSpace n × ℂ) →L[ℂ] ComplexSpace (n + 1) :=
  ContinuousLinearMap.pi fun i =>
    if h : i.val < n then
      (ContinuousLinearMap.proj (⟨i.val, h⟩ : Fin n)).comp
        (ContinuousLinearMap.fst ℂ (ComplexSpace n) ℂ)
    else ContinuousLinearMap.snd ℂ (ComplexSpace n) ℂ

private def substitutionCSToTuple (n : ℕ) :
    ComplexSpace (n + 1) →L[ℂ] (ComplexSpace n × ℂ) :=
  (ContinuousLinearMap.pi fun j : Fin n => ContinuousLinearMap.proj j.castSucc).prod
    (ContinuousLinearMap.proj (Fin.last n))

private theorem substitutionCSToTuple_tupleToCS (n : ℕ) (x : ComplexSpace n × ℂ) :
    substitutionCSToTuple n (substitutionTupleToCS n x) = x := by
  ext j
  · simp only [substitutionCSToTuple, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_pi', substitutionTupleToCS, Fin.val_castSucc, Fin.is_lt,
      dif_pos, ContinuousLinearMap.coe_comp, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', Function.comp_apply]
  · simp only [substitutionCSToTuple, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, substitutionTupleToCS, ContinuousLinearMap.coe_pi',
      Fin.val_last, lt_self_iff_false, dif_neg, not_false_eq_true,
      ContinuousLinearMap.coe_snd']

private def substitutionToCS (S : MixedSpec) :
    (ℂ × FastEndpointOrdinaryPoint S) →L[ℂ]
      ComplexSpace (S.ordinaryDimension + 2) := by
  let inner : FastEndpointOrdinaryPoint S →L[ℂ]
      ComplexSpace (S.ordinaryDimension + 1) :=
    (substitutionTupleToCS S.ordinaryDimension).comp
      ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)).prod
        (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)))
  let outerPair : (ℂ × FastEndpointOrdinaryPoint S) →L[ℂ]
      (ComplexSpace (S.ordinaryDimension + 1) × ℂ) :=
    (inner.comp (ContinuousLinearMap.snd ℂ ℂ (FastEndpointOrdinaryPoint S))).prod
      (ContinuousLinearMap.fst ℂ ℂ (FastEndpointOrdinaryPoint S))
  exact (substitutionTupleToCS (S.ordinaryDimension + 1)).comp outerPair

private def substitutionFromCS (S : MixedSpec) :
    ComplexSpace (S.ordinaryDimension + 2) →L[ℂ]
      (ℂ × FastEndpointOrdinaryPoint S) := by
  let outer : ComplexSpace (S.ordinaryDimension + 2) →L[ℂ]
      (ComplexSpace (S.ordinaryDimension + 1) × ℂ) :=
    substitutionCSToTuple (S.ordinaryDimension + 1)
  let inner : ComplexSpace (S.ordinaryDimension + 1) →L[ℂ]
      (ComplexSpace S.ordinaryDimension × ℂ) :=
    substitutionCSToTuple S.ordinaryDimension
  let outerFst : ComplexSpace (S.ordinaryDimension + 2) →L[ℂ]
      ComplexSpace (S.ordinaryDimension + 1) :=
    ContinuousLinearMap.fst ℂ (ComplexSpace (S.ordinaryDimension + 1)) ℂ
      |>.comp outer
  let outerSnd : ComplexSpace (S.ordinaryDimension + 2) →L[ℂ] ℂ :=
    ContinuousLinearMap.snd ℂ (ComplexSpace (S.ordinaryDimension + 1)) ℂ
      |>.comp outer
  let innerFst : ComplexSpace (S.ordinaryDimension + 2) →L[ℂ]
      ComplexSpace S.ordinaryDimension :=
    (ContinuousLinearMap.fst ℂ (ComplexSpace S.ordinaryDimension) ℂ).comp
      (inner.comp outerFst)
  let innerSnd : ComplexSpace (S.ordinaryDimension + 2) →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ (ComplexSpace S.ordinaryDimension) ℂ).comp
      (inner.comp outerFst)
  exact outerSnd.prod (innerSnd.prod innerFst)

private theorem substitutionFromCS_toCS (S : MixedSpec)
    (p : ℂ × FastEndpointOrdinaryPoint S) :
    substitutionFromCS S (substitutionToCS S p) = p := by
  rcases p with ⟨z, v, η⟩
  simp [substitutionFromCS, substitutionToCS, substitutionTupleToCS,
    substitutionCSToTuple, substitutionCSToTuple_tupleToCS]

private def substitutionStateZero (S : MixedSpec) :
    (ℂ × FastEndpointOrdinaryPoint S) →L[ℂ]
      (ℂ × FastEndpointOrdinaryPoint S) := by
  let eta : (ℂ × FastEndpointOrdinaryPoint S) →L[ℂ]
      ComplexSpace S.ordinaryDimension :=
    (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
      (ContinuousLinearMap.snd ℂ ℂ (FastEndpointOrdinaryPoint S))
  exact (ContinuousLinearMap.fst ℂ ℂ (FastEndpointOrdinaryPoint S)).prod
    ((0 : (ℂ × FastEndpointOrdinaryPoint S) →L[ℂ] ℂ).prod eta)

private theorem substitutionStateZero_apply (S : MixedSpec)
    (p : ℂ × FastEndpointOrdinaryPoint S) :
    substitutionStateZero S p = (p.1, (0, p.2.2)) := by
  simp [substitutionStateZero, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply]

private def substitutionScaleState (S : MixedSpec) (s : ℂ) :
    (ℂ × FastEndpointOrdinaryPoint S) →L[ℂ]
      (ℂ × FastEndpointOrdinaryPoint S) := by
  let eta : (ℂ × FastEndpointOrdinaryPoint S) →L[ℂ]
      ComplexSpace S.ordinaryDimension :=
    (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
      (ContinuousLinearMap.snd ℂ ℂ (FastEndpointOrdinaryPoint S))
  let state : (ℂ × FastEndpointOrdinaryPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
      (ContinuousLinearMap.snd ℂ ℂ (FastEndpointOrdinaryPoint S))
  let stateScaled := ((s • ContinuousLinearMap.id ℂ ℂ).comp state)
  exact (ContinuousLinearMap.fst ℂ ℂ (FastEndpointOrdinaryPoint S)).prod
    (stateScaled.prod eta)

private theorem substitutionScaleState_apply (S : MixedSpec) (s : ℂ)
    (p : ℂ × FastEndpointOrdinaryPoint S) :
    substitutionScaleState S s p = (p.1, (s * p.2.1, p.2.2)) := by
  simp [substitutionScaleState, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]

private theorem substitution_iteratedDeriv_slice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set (E × ℂ)} (hW : IsOpen W) {G : E × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G W) (x : E) (hx : (x, 0) ∈ W) (j : ℕ) :
    iteratedDeriv j (fun v => G (x, v)) 0 =
      iteratedFDeriv ℂ j G (x, 0) (fun _ => (0, 1)) := by
  let a : E × ℂ := (x, 0)
  let L : ℂ →L[ℂ] E × ℂ := ContinuousLinearMap.inr ℂ E ℂ
  let T : E × ℂ → ℂ := fun z => G (z + a)
  let S : Set (E × ℂ) := (fun z : E × ℂ => z + a) ⁻¹' W
  have hSopen : IsOpen S := by
    change IsOpen ((fun z : E × ℂ => z + a) ⁻¹' W)
    exact hW.preimage (continuous_id.add continuous_const)
  have hPreopen : IsOpen (L ⁻¹' S) := hSopen.preimage L.continuous
  have haS : (0 : E × ℂ) ∈ S := by
    change (0 : E × ℂ) + a ∈ W
    simpa [a] using hx
  have hL0 : L 0 ∈ S := by
    change L 0 + a ∈ W
    simpa [L, a] using hx
  have hT : ContDiffOn ℂ j T S := by
    intro z hz
    have hzW : z + a ∈ W := hz
    have hshift : AnalyticAt ℂ (fun y : E × ℂ => y + a) z := by fun_prop
    have hanalytic : AnalyticAt ℂ T z := by
      change AnalyticAt ℂ (G ∘ fun y : E × ℂ => y + a) z
      exact AnalyticAt.comp (f := fun y : E × ℂ => y + a) (hG (z + a) hzW) hshift
    exact hanalytic.contDiffAt.contDiffWithinAt
  have hcomp := L.iteratedFDerivWithin_comp_right (f := T) hT hSopen.uniqueDiffOn
    hPreopen.uniqueDiffOn hL0 (i := j) le_rfl
  have hTwithin : iteratedFDerivWithin ℂ j T S (0, 0) =
      iteratedFDeriv ℂ j T (0, 0) :=
    iteratedFDerivWithin_of_isOpen j hSopen (x := (0, 0)) (by
      change (0 : E × ℂ) + a ∈ W
      simpa [a] using hx)
  have hLinewithin :
      iteratedFDerivWithin ℂ j (T ∘ L) (L ⁻¹' S) 0 =
        iteratedFDeriv ℂ j (T ∘ L) 0 :=
    iteratedFDerivWithin_of_isOpen j hPreopen (x := 0) (by simpa using haS)
  have hEval := congrArg (fun f => f (fun _ : Fin j => (1 : ℂ))) hcomp
  have hcompEval :
      iteratedFDeriv ℂ j (T ∘ L) 0 (fun _ : Fin j => (1 : ℂ)) =
        iteratedFDeriv ℂ j T (0, 0) (fun _ : Fin j => (0, 1)) := by
    rw [← hLinewithin, ← hTwithin]
    simpa [L, ContinuousMultilinearMap.compContinuousLinearMap_apply] using hEval
  have hslice : (fun v : ℂ => G (x, v)) = T ∘ L := by
    funext v
    simp [T, L, a]
  calc
    iteratedDeriv j (fun v => G (x, v)) 0 =
        iteratedFDeriv ℂ j (fun v => G (x, v)) 0 (fun _ : Fin j => (1 : ℂ)) := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
    _ = iteratedFDeriv ℂ j (T ∘ L) 0 (fun _ : Fin j => (1 : ℂ)) := by rw [hslice]
    _ = iteratedFDeriv ℂ j T 0 (fun _ : Fin j => (0, 1)) := hcompEval
    _ = iteratedFDeriv ℂ j G (x, 0) (fun _ : Fin j => (0, 1)) := by
      have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℂ) (f := G) j a (0 : E × ℂ)
      have heval := congrArg
        (fun f : ContinuousMultilinearMap ℂ (fun _ : Fin j => E × ℂ) ℂ =>
          f (fun _ : Fin j => (0, 1))) hshift
      simpa [T, a] using heval

private theorem substitution_analyticOnNhd_iteratedDeriv_snd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set (E × ℂ)} (hW : IsOpen W) {G : E × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G W) (j : ℕ) :
    AnalyticOnNhd ℂ (fun x => iteratedDeriv j (fun v => G (x, v)) 0)
      {x | (x, 0) ∈ W} := by
  let A : Set E := {x | (x, 0) ∈ W}
  let v : Fin j → E × ℂ := fun _ => (0, 1)
  let ev : ContinuousMultilinearMap ℂ (fun _ : Fin j => E × ℂ) ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => f v
        map_add' := by intro f g; simp
        map_smul' := by intro c f; simp }
      (∏ i, ‖v i‖) (by intro f; simpa [mul_comm] using (f.le_opNorm v))
  have hAopen : IsOpen A := by
    change IsOpen ((fun x : E => (x, (0 : ℂ))) ⁻¹' W)
    exact hW.preimage (ContinuousLinearMap.inl ℂ E ℂ).continuous
  have hder : AnalyticOnNhd ℂ
      (fun y : E × ℂ => iteratedFDeriv ℂ j G y v) W := by
    have hc := ev.comp_analyticOnNhd (hG.iteratedFDeriv_of_isOpen hW j)
    have hEq : W.EqOn (fun y : E × ℂ => ev (iteratedFDeriv ℂ j G y))
        (fun y => iteratedFDeriv ℂ j G y v) := by
      intro y hy
      simp [ev, LinearMap.mkContinuous_apply]
    exact AnalyticOnNhd.congr hW hc hEq
  have hpair : AnalyticOnNhd ℂ (fun x : E => (x, (0 : ℂ))) A := by
    have hp := (ContinuousLinearMap.inl ℂ E ℂ).analyticOnNhd (s := A)
    have hpEq : A.EqOn (fun x : E => ContinuousLinearMap.inl ℂ E ℂ x)
        (fun x => (x, (0 : ℂ))) := by
      intro x hx
      simp [ContinuousLinearMap.inl_apply]
    exact AnalyticOnNhd.congr hAopen hp hpEq
  have hcomp := hder.comp hpair (by intro x hx; exact hx)
  have hEq : A.EqOn (fun x : E => iteratedFDeriv ℂ j G (x, 0) v)
      (fun x => iteratedDeriv j (fun w => G (x, w)) 0) := by
    intro x hx
    exact (substitution_iteratedDeriv_slice hW hG x hx j).symm
  have hcomp' : AnalyticOnNhd ℂ
      (fun x : E => iteratedFDeriv ℂ j G (x, 0) v) A := by
    simpa [A, Function.comp_def] using hcomp
  exact AnalyticOnNhd.congr hAopen hcomp' hEq

private theorem substitution_analyticOnNhd_coeff_finiteFastPolynomial
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set E} (N : ℕ) (c : (Fin n → ℕ) → E → ℂ)
    (hc : ∀ ν, AnalyticOnNhd ℂ (c ν) V) (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => c ν x)).coeff m) V := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ ν ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun ν => (∑ i, (ν i).val) ≤ N),
        fun x => if Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
          then c (fun i => (ν i).val) x else 0) V := by
    apply Finset.analyticOnNhd_sum
    intro ν hν
    by_cases h : Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
    · simpa [h] using hc (fun i => (ν i).val)
    · simpa [h] using (analyticOnNhd_const :
        AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) V)
  simpa only [finiteFastPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    ← Finset.sum_fn] using hsum

private theorem substitution_analyticOnNhd_coeff_mul_family
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set E} (P Q : E → MvPolynomial (Fin n) ℂ)
    (hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) V)
    (hQ : ∀ k, AnalyticOnNhd ℂ (fun x => (Q x).coeff k) V)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (P x * Q x).coeff m) V := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        fun x => (P x).coeff p.1 * (Q x).coeff p.2) V := by
    apply Finset.analyticOnNhd_sum
    intro p hp
    exact (hP p.1).mul (hQ p.2)
  simpa only [← Finset.sum_fn, MvPolynomial.coeff_mul] using hsum

private theorem substitution_eval₂Hom_fastLast_monomial {n : ℕ}
    (P : MvPolynomial (Fin n) ℂ) (g : Fin (n + 1) → MvPolynomial (Fin n) ℂ)
    (hg : ∀ i, g (Fin.castSucc i) = MvPolynomial.X i)
    (hlast : g (Fin.last n) = P) (ν : Fin (n + 1) →₀ ℕ) (c : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last n) := by
  classical
  let fast := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  have hmon : MvPolynomial.monomial fast c =
      MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype fast (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [fast, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last n) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
      rw [Finsupp.prod_fintype ν (fun i e => g i ^ e) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hg, hlast]
      ac_rfl
    _ = MvPolynomial.monomial fast c * P ^ ν (Fin.last n) := by rw [← hmon]

private theorem substitution_analyticOnNhd_coeff_eval₂_fastLast
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set E} (N : ℕ) (w : (Fin (n + 1) → ℕ) → E → ℂ)
    (τ : (Fin n → ℕ) → E → ℂ)
    (hw : ∀ ν, AnalyticOnNhd ℂ (w ν) V)
    (hτ : ∀ ν, AnalyticOnNhd ℂ (τ ν) V) (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ
      (fun x =>
        let P := finiteFastPolynomial N (fun ν => τ ν x)
        let g := fun i : Fin (n + 1) =>
          if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
        (MvPolynomial.eval₂Hom MvPolynomial.C g
          (finiteFastPolynomial N (fun ν => w ν x))).coeff m) V := by
  classical
  let P : E → MvPolynomial (Fin n) ℂ := fun x =>
    finiteFastPolynomial N (fun ν => τ ν x)
  have hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) V := by
    intro k
    exact substitution_analyticOnNhd_coeff_finiteFastPolynomial N τ hτ k
  have hpow : ∀ j k, AnalyticOnNhd ℂ (fun x => ((P x) ^ j).coeff k) V := by
    intro j
    induction j with
    | zero =>
        intro k
        simpa using (analyticOnNhd_const :
          AnalyticOnNhd ℂ (fun _ : E => ((1 : MvPolynomial (Fin n) ℂ).coeff k)) V)
    | succ j ih =>
        intro k
        simpa only [pow_succ] using
          (substitution_analyticOnNhd_coeff_mul_family (fun x => (P x) ^ j) P ih hP k)
  let s : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun ν => (∑ i, (ν i).val) ≤ N)
  let g : E → Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun x i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P x
  have hg (x : E) (i : Fin n) : g x (Fin.castSucc i) = MvPolynomial.X i := by
    simp [g]
  have hlast (x : E) : g x (Fin.last n) = P x := by
    simp [g]
  have hterm (ν : Fin (n + 1) → ℕ) : AnalyticOnNhd ℂ
      (fun x =>
        (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x))).coeff m) V := by
    let fast := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
    have hmono : ∀ k, AnalyticOnNhd ℂ
        (fun x => (MvPolynomial.monomial fast (w ν x)).coeff k) V := by
      intro k
      by_cases hk : fast = k
      · simpa [hk] using hw ν
      · simpa [hk] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) V)
    have heval : ∀ x,
        MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x)) =
        MvPolynomial.monomial fast (w ν x) * (P x) ^ ν (Fin.last n) := by
      intro x
      simpa [fast] using
        (substitution_eval₂Hom_fastLast_monomial (P x) (g x) (hg x) (hlast x)
          (Finsupp.equivFunOnFinite.symm ν) (w ν x))
    have hmul := substitution_analyticOnNhd_coeff_mul_family
      (fun x => MvPolynomial.monomial fast (w ν x))
      (fun x => (P x) ^ ν (Fin.last n)) hmono (hpow _) m
    simpa only [← heval] using hmul
  have hsum : AnalyticOnNhd ℂ
      (fun x => (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
        (finiteFastPolynomial N (fun ν => w ν x))).coeff m) V := by
    change AnalyticOnNhd ℂ
      (fun x =>
        (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (∑ ν ∈ s, MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (fun i => (ν i).val))
            (w (fun i => (ν i).val) x))).coeff m) V
    simp only [map_sum, MvPolynomial.coeff_sum, ← Finset.sum_fn]
    apply Finset.analyticOnNhd_sum
    intro ν hν
    exact hterm (fun i => (ν i).val)
  simpa only [P, g] using hsum

private theorem substitution_analyticOnNhd_mixedStateComposition
    (S : MixedSpec) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {F : E → MixedFastIndex S → ℂ → ℂ}
    {φ : E → MixedFastIndex S → ℂ} {μ : MixedFastIndex S}
    (hF : ∀ κ, κ ≤ μ → ∀ j,
      AnalyticOnNhd ℂ (fun x => iteratedDeriv j (F x κ) 0) U)
    (hφ : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (fun x => φ x ν) U) :
    AnalyticOnNhd ℂ (fun x => mixedStateComposition S (F x) (φ x) μ) U := by
  classical
  let F₀ : E → MixedFastIndex S → ℂ → ℂ := fun x κ v => if κ ≤ μ then F x κ v else 0
  let φ₀ : E → MixedFastIndex S → ℂ := fun x ν => if ν ≤ μ then φ x ν else 0
  have hF₀ : ∀ κ j, AnalyticOnNhd ℂ
      (fun x => iteratedDeriv j (F₀ x κ) 0) U := by
    intro κ j
    by_cases hκ : κ ≤ μ
    · simpa [F₀, hκ] using hF κ hκ j
    · simpa [F₀, hκ] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hφ₀ : ∀ ν, AnalyticOnNhd ℂ (φ₀ · ν) U := by
    intro ν
    by_cases hν : ν ≤ μ
    · simpa [φ₀, hν] using hφ ν hν
    · simpa [φ₀, hν] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hred : AnalyticOnNhd ℂ
      (fun x => mixedStateComposition S (F₀ x) (φ₀ x) μ) U := by
    let n := S.left.count + S.right.count
    let N := additiveFastDegree μ
    have hw : ∀ ν : Fin (n + 1) → ℕ,
        AnalyticOnNhd ℂ
          (fun x => iteratedDeriv (ν (Fin.last n))
            (F₀ x (fun i => ν (Fin.castAdd 1 i))) 0 /
              ((ν (Fin.last n)).factorial : ℂ)) U := by
      intro ν
      exact (hF₀ (fun i => ν (Fin.castAdd 1 i)) (ν (Fin.last n))).div_const
        (c := ((ν (Fin.last n)).factorial : ℂ))
    have hτ : ∀ ν : Fin n → ℕ, AnalyticOnNhd ℂ (φ₀ · ν) U := by
      intro ν
      exact hφ₀ ν
    have h := substitution_analyticOnNhd_coeff_eval₂_fastLast N
      (fun ν x => iteratedDeriv (ν (Fin.last n))
        (F₀ x (fun i => ν (Fin.castAdd 1 i))) 0 /
          ((ν (Fin.last n)).factorial : ℂ))
      (fun ν x => φ₀ x ν) hw hτ (Finsupp.equivFunOnFinite.symm μ)
    simpa [mixedStateComposition, mixedStateTaylorPolynomial, n, N] using h
  have hcongr (x : E) :
      mixedStateComposition S (F x) (φ x) μ =
        mixedStateComposition S (F₀ x) (φ₀ x) μ := by
    apply mixedStateComposition_congr
    · intro κ hκ j
      simp [F₀, hκ]
    · intro ν hν
      simp [φ₀, hν]
  rw [show (fun x => mixedStateComposition S (F x) (φ x) μ) =
      (fun x => mixedStateComposition S (F₀ x) (φ₀ x) μ) from funext hcongr]
  exact hred

/-- Each fixed fast coefficient of the input coordinate with the balanced detuning substituted, read in
the inverse slope, extends analytically across zero jointly with the state and the field parameters, on
a disk of radius proportional to the reciprocal of its fast degree.
Source: `08-mixed.tex:836–864,938–940,1073–1137`. -/
theorem fastInputSubstitution_inverseSlope_germ (S : MixedSpec) (h : S.damped = true) {rv reta c : ℝ}
    (hrv : rv ≤ S.stateRadius / 16) (hreta : reta ≤ S.parameterRadius) (hc : 0 < c)
    (hcK : c * (2 * (fastImbalanceSize S : ℝ) +
      32 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1) /
        S.stateRadius) ≤ 1)
    (μ : MixedFastIndex S) :
    ∃ g : ℂ × FastEndpointOrdinaryPoint S → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) ×ˢ
        fastEndpointOrdinaryRoom S rv reta) ∧
      ∀ z y, z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) → z ≠ 0 →
        y ∈ fastEndpointOrdinaryRoom S rv reta →
          g (z, y) = mixedInputDetuningSubstitution S (fastInputLog S) (fastConstant S) (fastBeta S)
            (z⁻¹, 0, y.2) y.1 μ := by
  classical
  let D : ℕ := additiveFastDegree μ
  let r : ℝ := c / ((D : ℝ) + 1)
  let E := ℂ × FastEndpointOrdinaryPoint S
  let U : Set E := Metric.ball (0 : ℂ) r ×ˢ fastEndpointOrdinaryRoom S rv reta
  let qRadius : ℝ := 1 / (4 * c)
  let Q : Set ℂ := Metric.ball (0 : ℂ) qRadius
  let W : Set (E × ℂ) := U ×ˢ Q
  let Λ : ℝ := (fastImbalanceSize S : ℝ)
  let M : ℝ := 32 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
    (2 / S.stateRadius + 1) / S.stateRadius
  have hcenter : S.stateCenter = 0 := S.damped_center h
  have hDpos : 0 < (D : ℝ) + 1 := by positivity
  have hrpos : 0 < r := by dsimp [r, D]; positivity
  have hqRadius : 0 < qRadius := by dsimp [qRadius]; positivity
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; positivity
  have hM : 0 ≤ M := by
    have hs : 0 < S.stateRadius := S.stateRadius_positive
    have hf : 0 < S.field.bound := S.field.bound_positive
    dsimp [M]
    positivity
  have hcΛ : 2 * c * Λ ≤ 1 := by
    have hcM : 0 ≤ c * M := mul_nonneg hc.le hM
    dsimp [Λ, M] at hcK ⊢
    nlinarith
  have hdegree_le {ν : MixedFastIndex S} (hν : ν ≤ μ) :
      additiveFastDegree ν ≤ D := by
    dsimp [D, additiveFastDegree]
    exact Finset.sum_le_sum (fun i _ => hν i)
  have hdegree_real {ν : MixedFastIndex S} (hν : ν ≤ μ) :
      (additiveFastDegree ν : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast hdegree_le hν
  have hradius {ν : MixedFastIndex S} (hν : ν ≤ μ) :
      r ≤ c / ((additiveFastDegree ν : ℝ) + 1) := by
    dsimp [r, D]
    have hden : 0 < (additiveFastDegree ν : ℝ) + 1 := by positivity
    exact div_le_div_of_nonneg_left hc.le hden (by linarith [hdegree_real hν])
  have hroomOpen : IsOpen (fastEndpointOrdinaryRoom S rv reta) := by
    have hstate : Continuous fun y : FastEndpointOrdinaryPoint S =>
        ‖y.1 - (S.stateCenter : ℂ)‖ :=
      continuous_norm.comp (continuous_fst.sub continuous_const)
    have hparameter : Continuous fun y : FastEndpointOrdinaryPoint S =>
        ‖y.2 - complexify S.parameterCenter‖ :=
      continuous_norm.comp (continuous_snd.sub continuous_const)
    simpa [fastEndpointOrdinaryRoom, setOf_and] using
      (isOpen_lt hstate continuous_const).inter (isOpen_lt hparameter continuous_const)
  have hUopen : IsOpen U := by
    dsimp [U]
    exact Metric.isOpen_ball.prod hroomOpen
  have hWopen : IsOpen W := by
    dsimp [W, Q]
    exact hUopen.prod Metric.isOpen_ball

  let inputSpec : ∀ ν : MixedFastIndex S,
      ∃ g : E → ℂ,
        AnalyticOnNhd ℂ g
          (Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) ×ˢ
            fastEndpointOrdinaryRoom S rv reta) ∧
        ∀ z y, z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) → z ≠ 0 →
          y ∈ fastEndpointOrdinaryRoom S rv reta →
            g (z, y) = fastInputLog S ν ((z⁻¹, 0, y.2), y.1) :=
    fun ν => fastInputLog_inverseSlope_germ S h (rv := rv) (reta := reta) (c := c)
      hrv hreta hc hcK ν
  let inputG : MixedFastIndex S → E → ℂ := fun ν => Classical.choose (inputSpec ν)
  have inputData (ν : MixedFastIndex S) := Classical.choose_spec (inputSpec ν)
  have inputAnalytic (ν : MixedFastIndex S) (hν : ν ≤ μ) :
      AnalyticOnNhd ℂ (inputG ν) U := by
    exact (inputData ν).1.mono
      (Set.prod_mono (Metric.ball_subset_ball (hradius hν)) Set.Subset.rfl)
  have inputValue (ν : MixedFastIndex S) (hν : ν ≤ μ) (p : E)
      (hp : p ∈ U) (hz : p.1 ≠ 0) :
      inputG ν p = fastInputLog S ν ((p.1⁻¹, 0, p.2.2), p.2.1) := by
    exact (inputData ν).2 p.1 p.2
      (Metric.ball_subset_ball (hradius hν) hp.1)
      hz hp.2

  let unitG : MixedFastIndex S → E → ℂ := fun κ p =>
    mixedCoefficientAnalytic Complex.exp (fun ν => inputG ν p) κ
  have unitAnalytic (κ : MixedFastIndex S) (hκ : κ ≤ μ) :
      AnalyticOnNhd ℂ (unitG κ) U := by
    apply analyticOnNhd_mixedCoefficientAnalytic Complex.exp
    · intro ν hν
      exact inputAnalytic ν (hν.trans hκ)
    · intro j
      have hExp : iteratedDeriv j Complex.exp = Complex.exp := by
        simpa using (iteratedDeriv_cexp_const_mul j (1 : ℂ))
      rw [hExp]
      have hzero : (0 : MixedFastIndex S) ≤ μ := fun i => Nat.zero_le (μ i)
      exact (analyticOnNhd_cexp (u := Set.univ)).comp (inputAnalytic 0 hzero)
        (fun _ _ => Set.mem_univ _)
  have unitValue (κ : MixedFastIndex S) (hκ : κ ≤ μ) (p : E)
      (hp : p ∈ U) (hz : p.1 ≠ 0)
      (q : ℂ) :
      unitG κ p = mixedInputUnit (fastInputLog S) (p.1⁻¹, q, p.2.2) p.2.1 κ := by
    unfold unitG mixedInputUnit
    apply mixedCoefficientAnalytic_congr
    intro ν hν
    calc
      inputG ν p = fastInputLog S ν ((p.1⁻¹, 0, p.2.2), p.2.1) :=
        inputValue ν (hν.trans hκ) p hp hz
      _ = fastInputLog S ν ((p.1⁻¹, q, p.2.2), p.2.1) := by rfl

  let betaSpec : ∀ ν : MixedFastIndex S,
      ∃ g : E → ℂ,
        AnalyticOnNhd ℂ g
          (Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) ×ˢ
            fastEndpointOrdinaryRoom S rv reta) ∧
        ∀ z y, z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) → z ≠ 0 →
          y ∈ fastEndpointOrdinaryRoom S rv reta → g (z, y) = fastBeta S ν (z⁻¹, 0, y.2) :=
    fun ν => fastBeta_inverseSlope_germ S h hreta hc hcΛ ν
  let betaG : MixedFastIndex S → E → ℂ := fun ν => Classical.choose (betaSpec ν)
  have betaData (ν : MixedFastIndex S) := Classical.choose_spec (betaSpec ν)
  have betaAnalytic (ν : MixedFastIndex S) (hν : ν ≤ μ) :
      AnalyticOnNhd ℂ (betaG ν) U := by
    exact (betaData ν).1.mono
      (Set.prod_mono (Metric.ball_subset_ball (hradius hν)) Set.Subset.rfl)
  have betaValue (ν : MixedFastIndex S) (hν : ν ≤ μ) (p : E)
      (hp : p ∈ U) (hz : p.1 ≠ 0) :
      betaG ν p = fastBeta S ν (p.1⁻¹, 0, p.2.2) := by
    exact (betaData ν).2 p.1 p.2
      (Metric.ball_subset_ball (hradius hν) hp.1)
      hz hp.2

  have hscaleMaps (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Set.MapsTo (substitutionScaleState S (s : ℂ)) U U := by
    intro p hp
    rcases hp with ⟨hz, hy⟩
    rw [substitutionScaleState_apply]
    refine ⟨hz, ?_⟩
    change ‖(s : ℂ) * p.2.1 - (S.stateCenter : ℂ)‖ < rv ∧
      ‖p.2.2 - complexify S.parameterCenter‖ < reta
    change ‖p.2.1 - (S.stateCenter : ℂ)‖ < rv ∧
      ‖p.2.2 - complexify S.parameterCenter‖ < reta at hy
    have hyState : ‖p.2.1‖ < rv := by simpa [hcenter, sub_zero] using hy.1
    have hsNorm : ‖(s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2
    have hscaled : ‖(s : ℂ) * p.2.1‖ < rv := by
      calc
        ‖(s : ℂ) * p.2.1‖ = ‖(s : ℂ)‖ * ‖p.2.1‖ := norm_mul _ _
        _ ≤ ‖p.2.1‖ := by nlinarith [norm_nonneg p.2.1]
        _ < rv := hyState
    constructor
    · simpa [hcenter, sub_zero] using hscaled
    · exact hy.2

  let etaProj : E →L[ℂ] ComplexSpace S.ordinaryDimension :=
    (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
      (ContinuousLinearMap.snd ℂ ℂ (FastEndpointOrdinaryPoint S))
  have etaAnalytic : AnalyticOnNhd ℂ etaProj U := etaProj.analyticOnNhd U
  have etaMaps : Set.MapsTo etaProj U
      {η | ‖η - complexify S.parameterCenter‖ < S.parameterRadius} := by
    intro p hp
    exact lt_of_lt_of_le hp.2.2 hreta
  have fieldAnalytic (κ : MixedFastIndex S) :
      AnalyticOnNhd ℂ (fun p : E => mixedChartField S (etaProj p) κ 0) U := by
    simpa only [Function.comp_def, iteratedDeriv_zero] using
      (mixedChartField_taylor_analytic S h κ 0).comp etaAnalytic etaMaps

  have stateZeroMaps : Set.MapsTo (substitutionStateZero S) U U := by
    intro p hp
    rcases hp with ⟨hz, hy⟩
    have hrvpos : 0 < rv := lt_of_le_of_lt (norm_nonneg p.2.1) (by
      simpa [hcenter, sub_zero] using hy.1)
    have hzero : (0 : ℂ) ∈ Metric.ball (S.stateCenter : ℂ) rv := by
      rw [hcenter]
      simpa [Metric.mem_ball, dist_eq_norm] using hrvpos
    have hroom : (0, p.2.2) ∈ fastEndpointOrdinaryRoom S rv reta := by
      change ‖(0 : ℂ) - (S.stateCenter : ℂ)‖ < rv ∧
        ‖p.2.2 - complexify S.parameterCenter‖ < reta
      rw [hcenter]
      exact ⟨by simpa using hrvpos, hy.2⟩
    rw [substitutionStateZero_apply]
    change p.1 ∈ Metric.ball (0 : ℂ) r ∧ (0, p.2.2) ∈
      fastEndpointOrdinaryRoom S rv reta
    exact ⟨hz, hroom⟩
  have unitZeroAnalytic (κ : MixedFastIndex S) (hκ : κ ≤ μ) :
      AnalyticOnNhd ℂ (fun p : E => unitG κ (substitutionStateZero S p)) U :=
    (unitAnalytic κ hκ).comp ((substitutionStateZero S).analyticOnNhd U) stateZeroMaps

  let numeratorG : MixedFastIndex S → E → ℂ := fun κ p =>
    mixedCoefficientProduct (fun ν => mixedChartField S (etaProj p) ν 0)
      (fun ν => unitG ν (substitutionStateZero S p)) κ
  have numeratorAnalytic (κ : MixedFastIndex S) (hκ : κ ≤ μ) :
      AnalyticOnNhd ℂ (numeratorG κ) U := by
    apply analyticOnNhd_mixedCoefficientProduct
    · intro ν hν
      exact fieldAnalytic ν
    · intro ν hν
      exact unitZeroAnalytic ν (hν.trans hκ)

  have integralAnalytic (κ : MixedFastIndex S) (hκ : κ ≤ μ) :
      AnalyticOnNhd ℂ
        (fun p : E => ∫ s in (0 : ℝ)..1,
          unitG κ (substitutionScaleState S (s : ℂ) p)) U := by
    let V : Set (ComplexSpace (S.ordinaryDimension + 2)) :=
      substitutionFromCS S ⁻¹' U
    have hVopen : IsOpen V := hUopen.preimage (substitutionFromCS S).continuous
    let integrand : ℝ → ComplexSpace (S.ordinaryDimension + 2) → ℂ := fun s x =>
      unitG κ (substitutionScaleState S (s : ℂ) (substitutionFromCS S x))
    have integrandAnalytic (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        AnalyticOnNhd ℂ (integrand s) V := by
      have hscale : AnalyticOnNhd ℂ
          (fun p : E => unitG κ (substitutionScaleState S (s : ℂ) p)) U :=
        (unitAnalytic κ hκ).comp
          ((substitutionScaleState S (s : ℂ)).analyticOnNhd U)
          (hscaleMaps s hs)
      exact hscale.comp ((substitutionFromCS S).analyticOnNhd V)
        (fun _ hx => hx)
    have hfromJoint : Continuous (fun p : ℝ × ComplexSpace (S.ordinaryDimension + 2) =>
        substitutionFromCS S p.2) :=
      (substitutionFromCS S).continuous.comp continuous_snd
    have hfromZ : Continuous (fun p : ℝ × ComplexSpace (S.ordinaryDimension + 2) =>
        (substitutionFromCS S p.2).1) := continuous_fst.comp hfromJoint
    have hfromEnd := continuous_snd.comp hfromJoint
    have hfromState : Continuous (fun p : ℝ × ComplexSpace (S.ordinaryDimension + 2) =>
        (substitutionFromCS S p.2).2.1) := continuous_fst.comp hfromEnd
    have hfromEta : Continuous (fun p : ℝ × ComplexSpace (S.ordinaryDimension + 2) =>
        (substitutionFromCS S p.2).2.2) := continuous_snd.comp hfromEnd
    have hsCast : Continuous (fun p : ℝ × ComplexSpace (S.ordinaryDimension + 2) =>
        (p.1 : ℂ)) := Complex.continuous_ofReal.comp continuous_fst
    have hjoint : Continuous
        (fun p : ℝ × ComplexSpace (S.ordinaryDimension + 2) =>
          ((substitutionFromCS S p.2).1,
            ((p.1 : ℂ) * (substitutionFromCS S p.2).2.1,
              (substitutionFromCS S p.2).2.2))) := by
      refine hfromZ.prodMk ((hsCast.mul hfromState).prodMk hfromEta)
    have hjointMaps : Set.MapsTo
        (fun p : ℝ × ComplexSpace (S.ordinaryDimension + 2) =>
          substitutionScaleState S (p.1 : ℂ) (substitutionFromCS S p.2))
        (Icc (0 : ℝ) 1 ×ˢ V) U := by
      intro p hp
      have hp' : substitutionFromCS S p.2 ∈ U := hp.2
      simpa [substitutionScaleState_apply] using
        hscaleMaps p.1 hp.1 hp'
    have hparam : Hilbert16.AdditivePrimitives.ParamAnalytic V integrand 0 1 := {
      analytic := integrandAnalytic
      continuous := by
        change ContinuousOn (fun p : ℝ × ComplexSpace (S.ordinaryDimension + 2) =>
          unitG κ (substitutionScaleState S (p.1 : ℂ) (substitutionFromCS S p.2)))
          (Icc (0 : ℝ) 1 ×ˢ V)
        exact (unitAnalytic κ hκ).continuousOn.comp hjoint.continuousOn hjointMaps
    }
    have hIntegralCS : AnalyticOnNhd ℂ
        (fun x : ComplexSpace (S.ordinaryDimension + 2) =>
          ∫ s in (0 : ℝ)..1, integrand s x) V :=
      Hilbert16.AdditivePrimitives.ParamAnalytic.analyticOnNhd_integral
        hparam hVopen zero_le_one
    have hIntegralComp : AnalyticOnNhd ℂ
        (fun p : E => ∫ s in (0 : ℝ)..1, integrand s (substitutionToCS S p)) U := by
      intro p hp
      have hmem : substitutionToCS S p ∈ V := by
        change substitutionFromCS S (substitutionToCS S p) ∈ U
        simpa [substitutionFromCS_toCS] using hp
      exact (hIntegralCS (substitutionToCS S p) hmem).compContinuousLinearMap
    have hEq : U.EqOn
        (fun p : E => ∫ s in (0 : ℝ)..1, integrand s (substitutionToCS S p))
        (fun p : E => ∫ s in (0 : ℝ)..1,
          unitG κ (substitutionScaleState S (s : ℂ) p)) := by
      intro p hp
      simp [integrand, substitutionFromCS_toCS]
    exact AnalyticOnNhd.congr hUopen hIntegralComp hEq

  let betaFamily : E → MixedFastIndex S → ℂ := fun p ν => betaG ν p
  let F : E → MixedFastIndex S → ℂ → ℂ := fun p κ q =>
    -(numeratorG κ p) * p.1 /
        (1 + p.1 * ((mixedChartImbalance S κ : ℂ) - q)) +
      p.2.1 * (∫ s in (0 : ℝ)..1,
        unitG κ (substitutionScaleState S (s : ℂ) p))
  have denominatorNe (κ : MixedFastIndex S) (hκ : κ ≤ μ) (p : E) (q : ℂ)
      (hp : p ∈ U) (hq : q ∈ Q) :
      1 + p.1 * ((mixedChartImbalance S κ : ℂ) - q) ≠ 0 := by
    have hznorm : ‖p.1‖ < c / ((D : ℝ) + 1) := by
      simpa [U, r, D, Metric.mem_ball, dist_zero_right] using hp.1
    have hΔ : ‖(mixedChartImbalance S κ : ℂ)‖ ≤
        Λ * (additiveFastDegree κ : ℝ) := by
      simpa [Λ] using substitution_norm_imbalance_degree S κ
    have hprod : ‖p.1 * (mixedChartImbalance S κ : ℂ)‖ ≤ 1 / 2 := by
      calc
        _ = ‖p.1‖ * ‖(mixedChartImbalance S κ : ℂ)‖ := norm_mul _ _
        _ ≤ (c / ((D : ℝ) + 1)) * (Λ * (additiveFastDegree κ : ℝ)) :=
          mul_le_mul hznorm.le hΔ (norm_nonneg _) (by positivity)
        _ ≤ (c / ((D : ℝ) + 1)) * (Λ * (D : ℝ)) := by
          gcongr
          exact_mod_cast hdegree_le hκ
        _ = (c * Λ) * ((D : ℝ) / ((D : ℝ) + 1)) := by ring
        _ ≤ 1 / 2 := by
          have hfrac : (D : ℝ) / ((D : ℝ) + 1) ≤ 1 := by
            apply (div_le_iff₀ hDpos).2
            linarith
          have hcΛ' : c * Λ ≤ 1 / 2 := by nlinarith [hcΛ]
          have hcΛ0 : 0 ≤ c * Λ := mul_nonneg hc.le hΛ
          nlinarith [mul_le_mul_of_nonneg_left hfrac hcΛ0]
    have hzle : ‖p.1‖ ≤ c := by
      calc
        ‖p.1‖ ≤ c / ((D : ℝ) + 1) := hznorm.le
        _ ≤ c := by
          apply div_le_self hc.le
          linarith
    have hqnorm : ‖q‖ < 1 / (4 * c) := by
      simpa [Q, qRadius, Metric.mem_ball, dist_zero_right] using hq
    have hqprod : ‖p.1 * q‖ < 1 / 4 := by
      calc
        _ = ‖p.1‖ * ‖q‖ := norm_mul _ _
        _ ≤ c * ‖q‖ := mul_le_mul_of_nonneg_right hzle (norm_nonneg _)
        _ < c * (1 / (4 * c)) := mul_lt_mul_of_pos_left hqnorm hc
        _ = 1 / 4 := by field_simp [ne_of_gt hc]
    have hsub : ‖p.1 * ((mixedChartImbalance S κ : ℂ) - q)‖ < 1 := by
      calc
        _ = ‖p.1 * (mixedChartImbalance S κ : ℂ) - p.1 * q‖ := by
          congr 1 <;> ring
        _ ≤ ‖p.1 * (mixedChartImbalance S κ : ℂ)‖ + ‖p.1 * q‖ := norm_sub_le _ _
        _ < 1 := by linarith
    intro hz
    have heq : (1 : ℂ) = -(p.1 * ((mixedChartImbalance S κ : ℂ) - q)) := by
      linear_combination hz
    have hnorm : (1 : ℝ) = ‖p.1 * ((mixedChartImbalance S κ : ℂ) - q)‖ := by
      calc
        1 = ‖(1 : ℂ)‖ := by norm_num
        _ = ‖-(p.1 * ((mixedChartImbalance S κ : ℂ) - q))‖ := by rw [heq]
        _ = _ := norm_neg _
    linarith
  have inputAnalyticOnW (κ : MixedFastIndex S) (hκ : κ ≤ μ) :
      AnalyticOnNhd ℂ (fun x : E × ℂ => F x.1 κ x.2) W := by
    let base : E × ℂ →L[ℂ] E := ContinuousLinearMap.fst ℂ E ℂ
    let zProj : E × ℂ →L[ℂ] ℂ :=
      (ContinuousLinearMap.fst ℂ ℂ (FastEndpointOrdinaryPoint S)).comp base
    let qProj : E × ℂ →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ E ℂ
    let stateProj : E × ℂ →L[ℂ] ℂ :=
      (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
        ((ContinuousLinearMap.snd ℂ ℂ (FastEndpointOrdinaryPoint S)).comp base)
    let den : E × ℂ → ℂ := fun x =>
      1 + zProj x * ((mixedChartImbalance S κ : ℂ) - qProj x)
    have hbase : AnalyticOnNhd ℂ (fun x : E × ℂ => base x) W := base.analyticOnNhd W
    have hnum : AnalyticOnNhd ℂ (fun x : E × ℂ => numeratorG κ (base x)) W :=
      (numeratorAnalytic κ hκ).comp hbase (fun _ hx => hx.1)
    have hz : AnalyticOnNhd ℂ zProj W := zProj.analyticOnNhd W
    have hq : AnalyticOnNhd ℂ qProj W := qProj.analyticOnNhd W
    have hdenAnalytic : AnalyticOnNhd ℂ den W := by
      dsimp [den]
      exact analyticOnNhd_const.add
        (hz.mul (analyticOnNhd_const.sub hq))
    have hdenNe : ∀ x, x ∈ W → den x ≠ 0 := by
      intro x hx
      rcases hx with ⟨hp, hqmem⟩
      simpa [den, zProj, qProj, base, ContinuousLinearMap.comp_apply] using
        denominatorNe κ hκ x.1 x.2 hp hqmem
    have hrat : AnalyticOnNhd ℂ
        (fun x : E × ℂ => -(numeratorG κ (base x)) * zProj x / den x) W := by
      exact (hnum.neg.mul hz).div hdenAnalytic hdenNe
    have hbaseIntegral : AnalyticOnNhd ℂ
        (fun x : E × ℂ =>
          ∫ s in (0 : ℝ)..1,
            unitG κ (substitutionScaleState S (s : ℂ) (base x))) W :=
      (integralAnalytic κ hκ).comp hbase (fun _ hx => hx.1)
    have hstate : AnalyticOnNhd ℂ stateProj W := stateProj.analyticOnNhd W
    have hint : AnalyticOnNhd ℂ
        (fun x : E × ℂ => stateProj x *
          (∫ s in (0 : ℝ)..1,
            unitG κ (substitutionScaleState S (s : ℂ) (base x)))) W :=
      hstate.mul hbaseIntegral
    have hsum := hrat.add hint
    have hEq : (fun x : E × ℂ => F x.1 κ x.2) =
        (fun x => -(numeratorG κ (base x)) * zProj x / den x +
          stateProj x * (∫ s in (0 : ℝ)..1,
            unitG κ (substitutionScaleState S (s : ℂ) (base x)))) := by
      funext x
      simp [F, base, zProj, den, qProj, stateProj, ContinuousLinearMap.comp_apply]
      <;> ring
    rw [hEq]
    exact hsum

  have hTaylor (κ : MixedFastIndex S) (hκ : κ ≤ μ) (j : ℕ) :
      AnalyticOnNhd ℂ (fun p : E => iteratedDeriv j (F p κ) 0) U := by
    have h := substitution_analyticOnNhd_iteratedDeriv_snd hWopen
      (inputAnalyticOnW κ hκ) j
    have hsub : U ⊆ {p : E | (p, (0 : ℂ)) ∈ W} := by
      intro p hp
      exact ⟨hp, Metric.mem_ball_self hqRadius⟩
    simpa only [Function.comp_def] using h.mono hsub
  have hBeta : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (betaFamily · ν) U := by
    intro ν hν
    exact betaAnalytic ν hν
  have hComposition : AnalyticOnNhd ℂ
      (fun p : E => mixedStateComposition S (F p) (betaFamily p) μ) U :=
    substitution_analyticOnNhd_mixedStateComposition S hTaylor hBeta
  let g : E → ℂ := fun p => mixedStateComposition S (F p) (betaFamily p) μ
  refine ⟨g, ?_, ?_⟩
  · exact hComposition
  · intro z y hz hz0 hy
    let p : E := (z, y)
    have hp : p ∈ U := ⟨hz, hy⟩
    have hFvalue (κ : MixedFastIndex S) (hκ : κ ≤ μ) (q : ℂ)
        (hq : q ∈ Q) :
        F p κ q = mixedInputCoordinate (fastInputLog S) (fastConstant S)
          (z⁻¹, q, y.2) y.1 κ := by
      have hNumValue : numeratorG κ p =
          mixedCoefficientProduct (fun ν => mixedChartField S y.2 ν 0)
            (fun ν => mixedInputUnit (fastInputLog S) (z⁻¹, q, y.2) 0 ν) κ := by
        unfold numeratorG
        apply mixedCoefficientProduct_congr
        · intro ν hν
          rfl
        · intro ν hν
          have hp0 : substitutionStateZero S p ∈ U := stateZeroMaps hp
          have huv := unitValue ν (hν.trans hκ) (substitutionStateZero S p) hp0 hz0 q
          simpa only [substitutionStateZero_apply] using huv
      have hdenExt : 1 + z * ((mixedChartImbalance S κ : ℂ) - q) ≠ 0 := by
        exact denominatorNe κ hκ p q hp hq
      have hdenEq : 1 + z * ((mixedChartImbalance S κ : ℂ) - q) =
          z * ((mixedChartImbalance S κ : ℂ) + z⁻¹ - q) := by
        calc
          1 + z * ((mixedChartImbalance S κ : ℂ) - q) =
              z * (mixedChartImbalance S κ : ℂ) + 1 - z * q := by ring
          _ = z * (mixedChartImbalance S κ : ℂ) + z * z⁻¹ - z * q := by
                rw [mul_inv_cancel₀ hz0]
          _ = z * ((mixedChartImbalance S κ : ℂ) + z⁻¹ - q) := by ring
      have hdenAct : (mixedChartImbalance S κ : ℂ) + z⁻¹ - q ≠ 0 := by
        intro hzero
        apply hdenExt
        rw [hdenEq, hzero]
        simp
      have hfrac : z /
          (1 + z * ((mixedChartImbalance S κ : ℂ) - q)) =
            1 / ((mixedChartImbalance S κ : ℂ) + z⁻¹ - q) := by
        rw [hdenEq]
        field_simp [hz0, hdenAct]
      have hconstant :
          -(numeratorG κ p) * z /
              (1 + z * ((mixedChartImbalance S κ : ℂ) - q)) =
            fastConstant S κ (z⁻¹, q, y.2) := by
        rw [hNumValue]
        unfold fastConstant
        calc
          -(mixedCoefficientProduct (fun ν => mixedChartField S y.2 ν 0)
              (fun ν => mixedInputUnit (fastInputLog S) (z⁻¹, q, y.2) 0 ν) κ) * z /
              (1 + z * ((mixedChartImbalance S κ : ℂ) - q)) =
            -(mixedCoefficientProduct (fun ν => mixedChartField S y.2 ν 0)
              (fun ν => mixedInputUnit (fastInputLog S) (z⁻¹, q, y.2) 0 ν) κ) *
              (z / (1 + z * ((mixedChartImbalance S κ : ℂ) - q))) := by ring
          _ = _ := by rw [hfrac]; ring
      have hIntEq :
          (∫ s in (0 : ℝ)..1,
            unitG κ (substitutionScaleState S (s : ℂ) p)) =
          ∫ s in (0 : ℝ)..1,
            mixedInputUnit (fastInputLog S) (z⁻¹, q, y.2) (y.1 * (s : ℂ)) κ := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hscale : substitutionScaleState S (s : ℂ) p ∈ U :=
          hscaleMaps s hs hp
        have huv := unitValue κ hκ (substitutionScaleState S (s : ℂ) p) hscale hz0 q
        simpa [p, substitutionScaleState_apply, mul_comm] using huv
      unfold F mixedInputCoordinate
      rw [hconstant, hIntEq]
    have hlocal (κ : MixedFastIndex S) (hκ : κ ≤ μ) :
        (fun q => F p κ q) =ᶠ[nhds (0 : ℂ)]
          (fun q => mixedInputCoordinate (fastInputLog S) (fastConstant S)
            (z⁻¹, q, y.2) y.1 κ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hqRadius] with q hq
      exact hFvalue κ hκ q hq
    have hCompositionEq : mixedStateComposition S (F p) (betaFamily p) μ =
        mixedInputDetuningSubstitution S (fastInputLog S) (fastConstant S) (fastBeta S)
          (z⁻¹, 0, y.2) y.1 μ := by
      apply mixedStateComposition_congr
      · intro κ hκ j
        apply Filter.EventuallyEq.iteratedDeriv_eq
        exact hlocal κ hκ
      · intro ν hν
        exact betaValue ν hν p hp hz0
    simpa [g, p, betaFamily, F, mixedInputDetuningSubstitution] using hCompositionEq

end Hilbert16.MixedLayers
