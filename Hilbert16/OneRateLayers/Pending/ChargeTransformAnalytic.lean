import Hilbert16.AdditivePrimitives.PolydiscCauchy
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Dimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Index
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.Pending.AnalyticVolterra
import Hilbert16.OneRateLayers.Pending.OneRateBoxOpen
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Analyticity of the truncated transform modulo the charge ideal
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditivePrimitives.PolydiscCauchy
open scoped Topology

set_option maxHeartbeats 0 in
private theorem analyticOnNhd_uniformLimit_pi {ι : Type*} {l : Filter ι} [NeBot l]
    {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {f : ι → (Fin n → ℂ) → ℂ} {g : (Fin n → ℂ) → ℂ}
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) U)
    (hfg : TendstoUniformlyOn f g l U) : AnalyticOnNhd ℂ g U := by
  intro x hx
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρr : ρ < r := by dsimp [ρ]; linarith
  have hxplus {y : Fin n → ℂ} (hy : y ∈ Metric.closedBall 0 ρ) : x + y ∈ U := by
    apply hrU
    rw [Metric.mem_ball, dist_eq_norm]
    have hy' : ‖y‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    simpa [add_sub_cancel_left] using lt_of_le_of_lt hy' hρr
  have hfclosed (k : ι) : DifferentiableOn ℂ (fun y : Fin n → ℂ => f k (x + y))
      (Metric.closedBall 0 ρ) := by
    intro y hy
    have htrans : DifferentiableAt ℂ (fun z : Fin n → ℂ => x + z) y :=
      ((differentiable_const x).add differentiable_id).differentiableAt
    exact ((hf k (x + y) (hxplus hy)).differentiableAt.comp y htrans).differentiableWithinAt
  have hfgclosed : TendstoUniformlyOn (fun k y => f k (x + y)) (fun y => g (x + y))
      l (Metric.closedBall 0 ρ) := by
    apply (hfg.comp (fun y : Fin n → ℂ => x + y)).mono
    intro y hy
    exact Set.mem_preimage.mpr (hxplus hy)
  have hgclosed : ContinuousOn (fun y : Fin n → ℂ => g (x + y)) (Metric.closedBall 0 ρ) :=
    hfgclosed.continuousOn (Frequently.of_forall fun k => (hfclosed k).continuousOn)
  let Bk : ι → C((Fin n → RadiusCircle ρ), ℂ) := fun k =>
    torusBoundary hρ.le (fun y => f k (x + y)) (hfclosed k).continuousOn
  let B : C((Fin n → RadiusCircle ρ), ℂ) :=
    torusBoundary hρ.le (fun y => g (x + y)) hgclosed
  have hBuniform : TendstoUniformlyOn (fun k ζ => Bk k ζ) B l Set.univ := by
    have hcomp := hfg.comp (fun ζ : Fin n → RadiusCircle ρ => x + torusVal n ρ ζ)
    have hsub : Set.univ ⊆
        (fun ζ : Fin n → RadiusCircle ρ => x + torusVal n ρ ζ) ⁻¹' U := by
      intro ζ _
      apply Set.mem_preimage.mpr
      apply hxplus
      exact torusVal_mem_closedBall hρ.le ζ
    simpa [Bk, B, torusBoundary, Function.comp_def] using hcomp.mono hsub
  have hB : Tendsto Bk l (𝓝 B) := by
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    exact hBuniform.mono (Set.subset_univ K)
  have hlimit : ∀ y ∈ Metric.ball 0 ρ,
      cauchyTransform hρ.le B y = g (x + y) := by
    intro y hy
    let P : C((Fin n → RadiusCircle ρ), ℂ) := ∏ j, torusResolvent j y
    have hP : Tendsto (fun _ : ι => P) l (𝓝 P) := tendsto_const_nhds
    have hpair : Tendsto (fun k : ι => (Bk k, P)) l (𝓝 (B, P)) := by
      rw [nhds_prod_eq]
      exact hB.prodMk hP
    have hmul : Tendsto (fun k => Bk k * P) l (𝓝 (B * P)) := by
      simpa only [Function.comp_def] using (continuous_mul.tendsto (B, P)).comp hpair
    have hcauchy : Tendsto
        (fun k => iteratedCauchyFunctional ρ hρ.le n (Bk k * P))
        l (𝓝 (iteratedCauchyFunctional ρ hρ.le n (B * P))) :=
      (iteratedCauchyFunctional ρ hρ.le n).continuous.tendsto _ |>.comp hmul
    have heq (k : ι) :
        cauchyTransform hρ.le (Bk k) y = f k (x + y) := by
      simpa [Bk] using cauchyTransform_eq hρ (hfclosed k) hy
    have hcauchy' : Tendsto
        (fun k => cauchyTransform hρ.le (Bk k) y)
        l (𝓝 (cauchyTransform hρ.le B y)) := by
      simpa [cauchyTransform, P] using hcauchy
    have hpoint : Tendsto (fun k => f k (x + y)) l (𝓝 (g (x + y))) :=
      hfg.tendsto_at (hxplus (Metric.mem_ball.mp hy).le)
    have hleft : Tendsto (fun k => f k (x + y)) l
        (𝓝 (cauchyTransform hρ.le B y)) :=
      Tendsto.congr' (Eventually.of_forall fun k => heq k) hcauchy'
    exact tendsto_nhds_unique hleft hpoint
  have hg0 : AnalyticAt ℂ (fun y : Fin n → ℂ => g (x + y)) (0 : Fin n → ℂ) := by
    apply (analyticAt_cauchyTransform hρ B (Metric.mem_ball_self hρ)).congr
    filter_upwards [Metric.ball_mem_nhds 0 hρ] with y hy
    exact hlimit y hy
  simpa [Function.comp_def, add_sub_cancel_left] using hg0.comp_sub x

set_option maxHeartbeats 0 in
private theorem analyticOnNhd_uniformLimit_finiteDim {ι : Type*} {l : Filter ι} [NeBot l]
    {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {f : ι → E → ℂ} {g : E → ℂ}
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) U)
    (hfg : TendstoUniformlyOn f g l U) : AnalyticOnNhd ℂ g U := by
  let e : (Fin (Module.finrank ℂ E) → ℂ) ≃L[ℂ] E :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.symm
  let U' : Set (Fin (Module.finrank ℂ E) → ℂ) := e ⁻¹' U
  have hU' : IsOpen U' := hU.preimage e.continuous
  have hf' (k : ι) : AnalyticOnNhd ℂ (fun y => f k (e y)) U' := by
    simpa [U', Function.comp_def] using
      (hf k).compContinuousLinearMap (u := e.toContinuousLinearMap)
  have hfg' : TendstoUniformlyOn (fun k y => f k (e y)) (fun y => g (e y)) l U' := by
    simpa [U', Function.comp_def] using hfg.comp e
  have hg' : AnalyticOnNhd ℂ (fun y => g (e y)) U' :=
    analyticOnNhd_uniformLimit_pi hU' hf' hfg'
  have heInv : AnalyticOnNhd ℂ (e.symm : E → (Fin (Module.finrank ℂ E) → ℂ)) Set.univ :=
    e.symm.toContinuousLinearMap.analyticOnNhd Set.univ
  have heInvU := heInv.mono (Set.subset_univ U)
  have hmap : Set.MapsTo e.symm U U' := by
    intro z hz
    exact Set.mem_preimage.mpr (by simpa [e] using hz)
  have h := hg'.comp heInvU hmap
  simpa [U', Function.comp_def] using h

private def layerLeftIndex {S : LayerSpec} (μ : LayerFastIndex S) : Fin S.left.count → ℕ :=
  fun i => μ (Fin.castAdd S.right.count i)

private def layerRightIndex {S : LayerSpec} (μ : LayerFastIndex S) : Fin S.right.count → ℕ :=
  fun i => μ (Fin.natAdd S.left.count i)

private def layerSideCharge (C : ChargeList) (m : Fin C.count → ℕ) : ℕ :=
  ∑ i, C.weight i * m i

private theorem layerSideExponent_le_charge (C : ChargeList) (m : Fin C.count → ℕ)
    (i : Fin C.count) : m i ≤ layerSideCharge C m := by
  unfold layerSideCharge
  calc
    m i = 1 * m i := by simp
    _ ≤ C.weight i * m i := Nat.mul_le_mul_right _ (C.positive i)
    _ ≤ ∑ j, C.weight j * m j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (C.weight j * m j)) (Finset.mem_univ i)

private def layerChargeIndices (C : ChargeList) (K : ℕ) : Finset (Fin C.count → ℕ) :=
  (Fintype.piFinset (fun _ : Fin C.count => Finset.range (K + 1))).filter
    (fun m => layerSideCharge C m ≤ K)

private theorem mem_layerChargeIndices (C : ChargeList) (K : ℕ) (m : Fin C.count → ℕ) :
    m ∈ layerChargeIndices C K ↔ layerSideCharge C m ≤ K := by
  simp only [layerChargeIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    intro i
    exact Nat.lt_succ_of_le ((layerSideExponent_le_charge C m i).trans h)

private theorem layer_chargeRetained_iff {S : LayerSpec} (K : ℕ) (μ : LayerFastIndex S) :
    chargeRetained S K μ ↔
      layerSideCharge S.left (layerLeftIndex μ) ≤ K ∨
        layerSideCharge S.right (layerRightIndex μ) ≤ K := by
  simp [chargeRetained, layerLeftCharge, layerRightCharge, layerLeftIndex, layerRightIndex,
    layerSideCharge]

private def layerFastIndexEquiv (S : LayerSpec) : LayerFastIndex S ≃
    (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) where
  toFun μ := (layerLeftIndex μ, layerRightIndex μ)
  invFun p := Fin.append p.1 p.2
  left_inv μ := Fin.append_castAdd_natAdd
  right_inv p := by
    rcases p with ⟨m, n⟩
    apply Prod.ext
    · funext i
      change (Fin.append m n) (Fin.castAdd S.right.count i) = m i
      rw [Fin.append_left]
    · funext i
      change (Fin.append m n) (Fin.natAdd S.left.count i) = n i
      rw [Fin.append_right]

private theorem layerFastDegree_append {a b : ℕ} (m : Fin a → ℕ) (n : Fin b → ℕ) :
    additiveFastDegree (Fin.append m n) = additiveFastDegree m + additiveFastDegree n := by
  simp only [additiveFastDegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem degree_le_layerSideCharge (C : ChargeList) (m : Fin C.count → ℕ) :
    additiveFastDegree m ≤ layerSideCharge C m := by
  unfold additiveFastDegree layerSideCharge
  apply Finset.sum_le_sum
  intro i hi
  simpa using Nat.mul_le_mul_right (m i) (C.positive i)

private theorem norm_fastMonomial_le {d : ℕ} (z : ComplexSpace d) (μ : Fin d → ℕ)
    {r : ℝ} (hz : ‖z‖ ≤ r) :
    ‖fastMonomial z μ‖ ≤ r ^ additiveFastDegree μ := by
  have hcoord (i : Fin d) : ‖z i‖ ≤ r := (norm_le_pi_norm z i).trans hz
  unfold fastMonomial additiveFastDegree
  calc
    ‖∏ i, z i ^ μ i‖ = ∏ i, ‖z i‖ ^ μ i := by simp
    _ ≤ ∏ i, r ^ μ i := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact pow_nonneg (norm_nonneg _) _
      · intro i hi
        exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _
    _ = r ^ ∑ i, μ i := Finset.prod_pow_eq_pow_sum Finset.univ μ r

private theorem analyticOnNhd_fastMonomial {d : ℕ} (μ : Fin d → ℕ) :
    AnalyticOnNhd ℂ (fun z : ComplexSpace d => fastMonomial z μ) Set.univ := by
  unfold fastMonomial
  apply Finset.analyticOnNhd_fun_prod Finset.univ
  intro i hi
  exact ((ContinuousLinearMap.proj (i := i) : ComplexSpace d →L[ℂ] ℂ).analyticOnNhd
    Set.univ).pow (μ i)

private theorem fixed_side_power_le {r : ℝ} (hr : 0 < r) {d K : ℕ} (hd : d ≤ K) :
    r ^ d ≤ (max 1 r) ^ K := by
  by_cases hr1 : r ≤ 1
  · calc
      r ^ d ≤ 1 := pow_le_one₀ hr.le hr1
      _ ≤ (max 1 r) ^ K := one_le_pow₀ (le_max_left 1 r)
  · have h1r : 1 ≤ r := le_of_not_ge hr1
    calc
      r ^ d ≤ r ^ K := pow_le_pow_right₀ h1r hd
      _ = (max 1 r) ^ K := by rw [max_eq_right h1r]

/- Proof sketch. The sum over `j` is finite, so fix `j`. A retained index `μ` has left charge `≤ K` or right charge `≤ K`; since all weights are positive, its left part `m = μ ∘ Fin.castAdd _` (resp. right part) lies in a finite set, and `μ = (LayerTailRequest.left m).index ν` with `ν = μ ∘ Fin.natAdd _` (resp. `.right n`). So the retained terms are dominated by the finitely many fixed-side majorants: for `x` in the box and `‖E‖ ≤ r < N.fastRadius`, `‖N.transform j μ x * fastMonomial E μ‖ ≤ N.majorant true r' j ν * N.fastRadius ^ additiveFastDegree ν * max 1 N.fastRadius ^ K` (`N.majorizes`, `‖E i‖ ≤ ‖E‖`, `fastMonomial` bound), summable by `N.summable` after reindexing (`Function.Injective.summable_iff`/`Summable.of_norm_bounded`). Partial sums over finite sets of `μ` are analytic (products of coordinates times `N.analytic`). By the Weierstrass M-test the partial sums converge locally uniformly, and the limit is analytic (`analyticOnNhd_of_tendstoUniformlyOn` in `Pending/UniformLimitAnalytic.lean`, or `TendstoLocallyUniformlyOn` with `DifferentiableOn` and `DifferentiableOn.analyticOnNhd` in finite dimension). -/
/-- The canonical transform modulo the charge ideal, truncated at a slow order, is holomorphic in the slow point, the fast arguments and the inverse clock on the normalization box and fast disk. -/
theorem analyticOnNhd_chargeTransform {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) :
    AnalyticOnNhd ℂ (fun z : OneRatePoint S.ordinaryDimension ×
        ComplexSpace (layerFastDimension S) × ℂ => chargeTransform N K J z.1 z.2.1 z.2.2)
      (oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
        (4 * N.stateRadius) (4 * N.parameterRadius) ×ˢ
          (Metric.ball (0 : ComplexSpace (layerFastDimension S)) N.fastRadius ×ˢ Set.univ)) := by
  let E := OneRatePoint S.ordinaryDimension × ComplexSpace (layerFastDimension S) × ℂ
  let D : Set E :=
    oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
      (4 * N.stateRadius) (4 * N.parameterRadius) ×ˢ
        (Metric.ball (0 : ComplexSpace (layerFastDimension S)) N.fastRadius ×ˢ Set.univ)
  change AnalyticOnNhd ℂ (fun z : E => chargeTransform N K J z.1 z.2.1 z.2.2) D
  have hDopen : IsOpen D := by
    dsimp [D]
    exact (oneRateBox_isOpen _ _ _ _ _).prod (Metric.isOpen_ball.prod isOpen_univ)
  let projSlow : E →L[ℂ] OneRatePoint S.ordinaryDimension :=
    ContinuousLinearMap.fst ℂ (OneRatePoint S.ordinaryDimension)
      (ComplexSpace (layerFastDimension S) × ℂ)
  let projFast : E →L[ℂ] ComplexSpace (layerFastDimension S) :=
    (ContinuousLinearMap.fst ℂ (ComplexSpace (layerFastDimension S)) ℂ).comp
      (ContinuousLinearMap.snd ℂ (OneRatePoint S.ordinaryDimension)
        (ComplexSpace (layerFastDimension S) × ℂ))
  let projClock : E →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ (ComplexSpace (layerFastDimension S)) ℂ).comp
      (ContinuousLinearMap.snd ℂ (OneRatePoint S.ordinaryDimension)
        (ComplexSpace (layerFastDimension S) × ℂ))
  have hfastAll (μ : LayerFastIndex S) :
      AnalyticOnNhd ℂ (fun z : E => fastMonomial (projFast z) μ) Set.univ := by
    simpa only [Function.comp_def, Set.preimage_univ] using
      (analyticOnNhd_fastMonomial μ).compContinuousLinearMap (u := projFast)
  have hclockAll (j : ℕ) : AnalyticOnNhd ℂ (fun z : E => projClock z ^ j) Set.univ := by
    exact (projClock.analyticOnNhd Set.univ).pow j
  let term (j : ℕ) (μ : LayerFastIndex S) (z : E) : ℂ :=
    if chargeRetained S K μ then
      N.transform j μ (projSlow z) * fastMonomial (projFast z) μ else 0
  have hterm (j : ℕ) (μ : LayerFastIndex S) : AnalyticOnNhd ℂ (term j μ) D := by
    by_cases hretain : chargeRetained S K μ
    · simp [term, hretain]
      have hcoeffAll : AnalyticOnNhd ℂ (fun z : E => N.transform j μ (projSlow z))
          (projSlow ⁻¹' oneRateBox S.base.stateCenter S.base.parameterCenter
            (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) := by
        have hN : AnalyticOnNhd ℂ (N.transform j μ)
            (oneRateBox S.base.stateCenter S.base.parameterCenter
              (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) := by
          simpa using N.analytic true j μ
        simpa [Function.comp_def] using hN.compContinuousLinearMap (u := projSlow)
      have hcoeff : AnalyticOnNhd ℂ (fun z : E => N.transform j μ (projSlow z)) D :=
        hcoeffAll.mono (by
          intro z hz
          have hzSlow : projSlow z ∈
              oneRateBox S.base.stateCenter S.base.parameterCenter
                (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) := by
            change z.1 ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
              (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)
            exact hz.1
          exact Set.mem_preimage.mpr hzSlow)
      have hfast : AnalyticOnNhd ℂ (fun z : E => fastMonomial (projFast z) μ) D :=
        (hfastAll μ).mono (Set.subset_univ D)
      exact hcoeff.mul hfast
    · simp [term, hretain]
      exact analyticOnNhd_const
  let C : ℝ := (max 1 N.fastRadius) ^ K
  let vL (j : ℕ) : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ := fun p =>
    if layerSideCharge S.left p.1 ≤ K then
      C * (N.majorant true (.left p.1) j p.2 * N.fastRadius ^ additiveFastDegree p.2)
    else 0
  let vRswap (j : ℕ) : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ) → ℝ := fun p =>
    if layerSideCharge S.right p.1 ≤ K then
      C * (N.majorant true (.right p.1) j p.2 * N.fastRadius ^ additiveFastDegree p.2)
    else 0
  let vR (j : ℕ) : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ :=
    fun p => vRswap j (Equiv.prodComm _ _ p)
  let e := layerFastIndexEquiv S
  let u (j : ℕ) : LayerFastIndex S → ℝ := fun μ => vL j (e μ) + vR j (e μ)
  have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
  have hvLnonneg (j : ℕ) (p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ)) :
      0 ≤ vL j p := by
    dsimp [vL]
    split_ifs with hp
    · exact mul_nonneg hCnonneg (mul_nonneg
        (N.majorant_nonnegative true (.left p.1) j p.2)
        (pow_nonneg (N.fast_positive.le) _))
    · exact le_rfl
  have hvRnonneg (j : ℕ) (p : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ)) :
      0 ≤ vRswap j p := by
    dsimp [vRswap]
    split_ifs with hp
    · exact mul_nonneg hCnonneg (mul_nonneg
        (N.majorant_nonnegative true (.right p.1) j p.2)
        (pow_nonneg (N.fast_positive.le) _))
    · exact le_rfl
  have hvLrow (j : ℕ) (m : Fin S.left.count → ℕ) :
      Summable (fun n : Fin S.right.count → ℕ => vL j (m, n)) := by
    by_cases hm : layerSideCharge S.left m ≤ K
    · simpa [vL, hm, C, LayerTailRequest.dimension] using
        (N.summable true (.left m) j).mul_left ((max 1 N.fastRadius) ^ K)
    · simp [vL, hm]
  have hvLouter (j : ℕ) : Summable (fun m : Fin S.left.count → ℕ => ∑' n, vL j (m, n)) := by
    apply summable_of_hasFiniteSupport
    refine (layerChargeIndices S.left K).finite_toSet.subset ?_
    intro m hm
    by_contra hmem
    have hlow : ¬ layerSideCharge S.left m ≤ K := by
      simpa [mem_layerChargeIndices] using hmem
    apply hm
    simp [vL, hlow]
  have hvLpair (j : ℕ) : Summable (vL j) :=
    (summable_prod_of_nonneg (hvLnonneg j)).2 ⟨hvLrow j, hvLouter j⟩
  have hvRrow (j : ℕ) (n : Fin S.right.count → ℕ) :
      Summable (fun m : Fin S.left.count → ℕ => vRswap j (n, m)) := by
    by_cases hn : layerSideCharge S.right n ≤ K
    · simpa [vRswap, hn, C, LayerTailRequest.dimension] using
        (N.summable true (.right n) j).mul_left ((max 1 N.fastRadius) ^ K)
    · simp [vRswap, hn]
  have hvRouter (j : ℕ) : Summable (fun n : Fin S.right.count → ℕ => ∑' m, vRswap j (n, m)) := by
    apply summable_of_hasFiniteSupport
    refine (layerChargeIndices S.right K).finite_toSet.subset ?_
    intro n hn
    by_contra hmem
    have hlow : ¬ layerSideCharge S.right n ≤ K := by
      simpa [mem_layerChargeIndices] using hmem
    apply hn
    simp [vRswap, hlow]
  have hvRswap (j : ℕ) : Summable (vRswap j) :=
    (summable_prod_of_nonneg (hvRnonneg j)).2 ⟨hvRrow j, hvRouter j⟩
  have hvR (j : ℕ) : Summable (vR j) := by
    simpa [vR, Function.comp_def, Equiv.prodComm] using
      (Equiv.prodComm (Fin S.left.count → ℕ) (Fin S.right.count → ℕ)).summable_iff.mpr
        (hvRswap j)
  have hu (j : ℕ) : Summable (u j) := by
    have hpair : Summable (fun p => vL j p + vR j p) := (hvLpair j).add (hvR j)
    simpa [u, Function.comp_def] using e.summable_iff.mpr hpair
  have htermBound (j : ℕ) (μ : LayerFastIndex S) (z : E) (hz : z ∈ D) :
      ‖term j μ z‖ ≤ u j μ := by
    let m := layerLeftIndex μ
    let n := layerRightIndex μ
    have hdecomp : Fin.append m n = μ := by
      dsimp [m, n, layerLeftIndex, layerRightIndex]
      exact Fin.append_castAdd_natAdd
    let hnTail : Fin (LayerTailRequest.left m).dimension → ℕ := n
    let hmTail : Fin (LayerTailRequest.right n).dimension → ℕ := m
    have hdegree : additiveFastDegree μ = additiveFastDegree m + additiveFastDegree n := by
      calc
        additiveFastDegree μ = additiveFastDegree (Fin.append m n) :=
          congrArg additiveFastDegree hdecomp.symm
        _ = additiveFastDegree m + additiveFastDegree n := layerFastDegree_append m n
    have hx : z.1 ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) := hz.1
    have hEr : ‖z.2.1‖ ≤ N.fastRadius := by
      exact le_of_lt (by
        simpa only [Metric.mem_ball, dist_zero_right] using hz.2.1)
    have hprojSlow : projSlow z = z.1 := by
      change z.1 = z.1
      rfl
    have hprojFast : projFast z = z.2.1 := by
      change z.2.1 = z.2.1
      rfl
    have hmon : ‖fastMonomial (projFast z) μ‖ ≤
        N.fastRadius ^ additiveFastDegree μ := by
      rw [hprojFast]
      exact norm_fastMonomial_le z.2.1 μ hEr
    by_cases hl : layerSideCharge S.left m ≤ K
    · have hret : chargeRetained S K μ :=
        (layer_chargeRetained_iff K μ).2 (Or.inl (by simpa [m] using hl))
      have hcoeff : ‖N.transform j μ z.1‖ ≤ N.majorant true (.left m) j n := by
        simpa [LayerTailRequest.index, hnTail, hdecomp] using
          N.majorizes true (.left m) j hnTail z.1 hx
      have hfixed : N.fastRadius ^ additiveFastDegree m ≤ C :=
        fixed_side_power_le N.fast_positive
          ((degree_le_layerSideCharge S.left m).trans hl)
      have hbase :
          ‖N.transform j μ (projSlow z) * fastMonomial (projFast z) μ‖ ≤
            C * (N.majorant true (.left m) j n *
              N.fastRadius ^ additiveFastDegree n) := by
        rw [hprojSlow, hprojFast, norm_mul]
        calc
          ‖N.transform j μ z.1‖ * ‖fastMonomial z.2.1 μ‖ ≤
              N.majorant true (.left m) j n * ‖fastMonomial z.2.1 μ‖ :=
            mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
          _ ≤ N.majorant true (.left m) j n * N.fastRadius ^ additiveFastDegree μ :=
            mul_le_mul_of_nonneg_left hmon
              (N.majorant_nonnegative true (.left m) j n)
          _ = (N.majorant true (.left m) j n * N.fastRadius ^ additiveFastDegree m) *
              N.fastRadius ^ additiveFastDegree n := by
            rw [hdegree, pow_add]
            ring
          _ ≤ (N.majorant true (.left m) j n * C) *
              N.fastRadius ^ additiveFastDegree n :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfixed
                (N.majorant_nonnegative true (.left m) j n))
              (pow_nonneg N.fast_positive.le _)
          _ = C * (N.majorant true (.left m) j n *
              N.fastRadius ^ additiveFastDegree n) := by ring
      have hLval : vL j (e μ) = C * (N.majorant true (.left m) j n *
          N.fastRadius ^ additiveFastDegree n) := by
        change vL j (m, n) = _
        simp [vL, C, hl]
      have hRnonneg : 0 ≤ vR j (e μ) :=
        hvRnonneg j (Equiv.prodComm _ _ (e μ))
      change ‖if chargeRetained S K μ then
          N.transform j μ (projSlow z) * fastMonomial (projFast z) μ else 0‖ ≤ _
      rw [if_pos hret]
      calc
        ‖N.transform j μ (projSlow z) * fastMonomial (projFast z) μ‖ ≤
            C * (N.majorant true (.left m) j n *
              N.fastRadius ^ additiveFastDegree n) := hbase
        _ = vL j (e μ) := hLval.symm
        _ ≤ vL j (e μ) + vR j (e μ) := le_add_of_nonneg_right hRnonneg
    · by_cases hr : layerSideCharge S.right n ≤ K
      · have hret : chargeRetained S K μ :=
          (layer_chargeRetained_iff K μ).2 (Or.inr (by simpa [n] using hr))
        have hcoeff : ‖N.transform j μ z.1‖ ≤ N.majorant true (.right n) j m := by
          simpa [LayerTailRequest.index, hmTail, hdecomp] using
            N.majorizes true (.right n) j hmTail z.1 hx
        have hfixed : N.fastRadius ^ additiveFastDegree n ≤ C :=
          fixed_side_power_le N.fast_positive
            ((degree_le_layerSideCharge S.right n).trans hr)
        have hbase :
            ‖N.transform j μ (projSlow z) * fastMonomial (projFast z) μ‖ ≤
              C * (N.majorant true (.right n) j m *
                N.fastRadius ^ additiveFastDegree m) := by
          rw [hprojSlow, hprojFast, norm_mul]
          calc
            ‖N.transform j μ z.1‖ * ‖fastMonomial z.2.1 μ‖ ≤
                N.majorant true (.right n) j m * ‖fastMonomial z.2.1 μ‖ :=
              mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
            _ ≤ N.majorant true (.right n) j m * N.fastRadius ^ additiveFastDegree μ :=
              mul_le_mul_of_nonneg_left hmon
                (N.majorant_nonnegative true (.right n) j m)
            _ = (N.majorant true (.right n) j m * N.fastRadius ^ additiveFastDegree n) *
                N.fastRadius ^ additiveFastDegree m := by
              rw [hdegree, pow_add]
              ring
            _ ≤ (N.majorant true (.right n) j m * C) *
                N.fastRadius ^ additiveFastDegree m :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfixed
                  (N.majorant_nonnegative true (.right n) j m))
                (pow_nonneg N.fast_positive.le _)
            _ = C * (N.majorant true (.right n) j m *
                N.fastRadius ^ additiveFastDegree m) := by ring
        have hRval : vR j (e μ) = C * (N.majorant true (.right n) j m *
            N.fastRadius ^ additiveFastDegree m) := by
          change vRswap j (n, m) = _
          simp [vRswap, C, hr]
        have hLnonneg : 0 ≤ vL j (e μ) := hvLnonneg j (e μ)
        change ‖if chargeRetained S K μ then
            N.transform j μ (projSlow z) * fastMonomial (projFast z) μ else 0‖ ≤ _
        rw [if_pos hret]
        calc
          ‖N.transform j μ (projSlow z) * fastMonomial (projFast z) μ‖ ≤
              C * (N.majorant true (.right n) j m *
                N.fastRadius ^ additiveFastDegree m) := hbase
          _ = vR j (e μ) := hRval.symm
          _ ≤ vL j (e μ) + vR j (e μ) := le_add_of_nonneg_left hLnonneg
      · have hnot : ¬ chargeRetained S K μ := by
          rw [layer_chargeRetained_iff]
          exact not_or.mpr ⟨hl, hr⟩
        have hu0 : u j μ = 0 := by
          change vL j (m, n) + vRswap j (n, m) = 0
          simp [vL, vRswap, C, hl, hr]
        change ‖if chargeRetained S K μ then
            N.transform j μ (projSlow z) * fastMonomial (projFast z) μ else 0‖ ≤ _
        rw [if_neg hnot]
        simpa [hu0]
  have hinner (j : ℕ) :
      AnalyticOnNhd ℂ (fun z : E => ∑' μ, term j μ z) D := by
    have hconv : TendstoUniformlyOn
        (fun s : Finset (LayerFastIndex S) => fun z : E => ∑ μ ∈ s, term j μ z)
        (fun z : E => ∑' μ, term j μ z) atTop D :=
      tendstoUniformlyOn_tsum (hu j) (fun μ z hz => htermBound j μ z hz)
    apply analyticOnNhd_uniformLimit_finiteDim hDopen ?_ hconv
    intro s
    apply Finset.analyticOnNhd_fun_sum s
    intro μ hμ
    exact hterm j μ
  have hfinite : AnalyticOnNhd ℂ
      (fun z : E => ∑ j ∈ Finset.range J,
        projClock z ^ j * (∑' μ, term j μ z)) D := by
    apply Finset.analyticOnNhd_fun_sum (Finset.range J)
    intro j hj
    exact ((hclockAll j).mono (Set.subset_univ D)).mul (hinner j)
  have htargetEq :
      (fun z : E => chargeTransform N K J z.1 z.2.1 z.2.2) =
        (fun z => ∑ j ∈ Finset.range J,
          projClock z ^ j * (∑' μ, term j μ z)) := by
    funext z
    have hslow : projSlow z = z.1 := by change z.1 = z.1; rfl
    have hfast : projFast z = z.2.1 := by change z.2.1 = z.2.1; rfl
    have hclock : projClock z = z.2.2 := by change z.2.2 = z.2.2; rfl
    simp [chargeTransform, term, hslow, hfast, hclock]
  rw [htargetEq]
  exact hfinite

end Hilbert16.OneRateLayers
