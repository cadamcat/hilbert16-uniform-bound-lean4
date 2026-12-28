import Hilbert16.AdditivePrimitives.PolydiscCauchy
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Dimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Index
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.AnalyticVolterra
import Hilbert16.OneRateLayers.Pending.ChargeTransformAnalytic
import Hilbert16.OneRateLayers.Pending.PureTransformSmall
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Analyticity and bounds of the truncated residual
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditivePrimitives.PolydiscCauchy
open scoped BigOperators Topology

/- Proof sketch. Take `δ` from `chargePureTransform_le` shrunk so that also `2 δ C ≤ 1/2` for the Gevrey constants of the finitely many retained requests (transform and drift). Analyticity in `(E, h)`: `chargeTransform`, `chargePureTransform`, `chargeMixedTransform`, `chargeFullDrift` are analytic on the 4-box times `‖E‖ < N.fastRadius` times all `h` (M-test, `UniformLimitAnalytic`, as in `ChargeTransformAnalytic.lean`); slow and state derivatives at a point of the 2-box are analytic in `(E, h)` (derivative of a jointly analytic function in one coordinate); the layer-flow derivative is the derivative at `τ = 0` of an analytic function of `(τ, E, h)` (`layerFlowFast` is entire in `τ`, and `‖layerFlowFast S τ E‖ < N.fastRadius` for small `τ`). `z ↦ iteratedDeriv i (fun z => R.field ((s, z, η), E)) z` is analytic jointly (iterated derivatives of `R.field_analytic`), evaluated at `y + Tp` with `‖Tp‖ ≤ N.stateRadius / 16`. Bounds, uniform in `J`: all truncated series are bounded on the slightly larger 3-box and fast disk by the Gevrey sums (`‖h‖ ^ j j! ≤ (2 δ) ^ j`), derivatives by Cauchy estimates on the remaining margins, `iteratedDeriv i` of the field by `R.bound` and Cauchy on a disk of radius `R.stateRadius / 2`. -/
set_option maxHeartbeats 0 in
private theorem truncated_uniformLimit_pi {ι : Type*} {l : Filter ι} [NeBot l]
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
private theorem truncated_uniformLimit_finiteDim {ι : Type*} {l : Filter ι} [NeBot l]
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
    truncated_uniformLimit_pi hU' hf' hfg'
  have heInv : AnalyticOnNhd ℂ (e.symm : E → (Fin (Module.finrank ℂ E) → ℂ)) Set.univ :=
    e.symm.toContinuousLinearMap.analyticOnNhd Set.univ
  have heInvU := heInv.mono (Set.subset_univ U)
  have hmap : Set.MapsTo e.symm U U' := by
    intro z hz
    exact Set.mem_preimage.mpr (by simpa [e] using hz)
  have h := hg'.comp heInvU hmap
  simpa [U', Function.comp_def] using h

set_option maxHeartbeats 0 in
private theorem truncated_iteratedDeriv_slice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set (E × ℂ)} (hW : IsOpen W) {G : E × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G W) (x : E) (hx : (x, 0) ∈ W) (j : ℕ) :
    iteratedDeriv j (fun v => G (x, v)) 0 =
      iteratedFDeriv ℂ j G (x, 0) (fun _ => (0, 1)) := by
  let a : E × ℂ := (x, 0)
  let S : Set (E × ℂ) := (fun z : E × ℂ => z + a) ⁻¹' W
  let L : ℂ →L[ℂ] E × ℂ := ContinuousLinearMap.inr ℂ E ℂ
  let T : E × ℂ → ℂ := fun z => G (z + a)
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
  have hTwithin : iteratedFDerivWithin ℂ j T S (0, 0) = iteratedFDeriv ℂ j T (0, 0) :=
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
      have heval := congrArg (fun f : ContinuousMultilinearMap ℂ (fun _ : Fin j => E × ℂ) ℂ =>
        f (fun _ : Fin j => (0, 1))) hshift
      simpa [T, a] using heval

set_option maxHeartbeats 0 in
/-- The state Taylor coefficients at zero of a jointly analytic function depend
analytically on the remaining variables. -/
private theorem truncated_analyticOnNhd_iteratedDeriv_snd {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set (E × ℂ)} (hW : IsOpen W) {G : E × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G W) (j : ℕ) :
    AnalyticOnNhd ℂ (fun x => iteratedDeriv j (fun v => G (x, v)) 0) {x | (x, 0) ∈ W} := by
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
  have hder : AnalyticOnNhd ℂ (fun y : E × ℂ => iteratedFDeriv ℂ j G y v) W := by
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
    exact (truncated_iteratedDeriv_slice hW hG x hx j).symm
  have hcomp' : AnalyticOnNhd ℂ (fun x : E => iteratedFDeriv ℂ j G (x, 0) v) A := by
    simpa [A, Function.comp_def] using hcomp
  exact AnalyticOnNhd.congr hAopen hcomp' hEq

private abbrev truncatedBox4 {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) : Set (OneRatePoint S.ordinaryDimension) :=
  oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius) (4 * N.stateRadius)
    (4 * N.parameterRadius)

private def truncatedLeftIndex {S : LayerSpec} (μ : LayerFastIndex S) : Fin S.left.count → ℕ :=
  fun i => μ (Fin.castAdd S.right.count i)

private def truncatedRightIndex {S : LayerSpec} (μ : LayerFastIndex S) : Fin S.right.count → ℕ :=
  fun i => μ (Fin.natAdd S.left.count i)

private def truncatedSideCharge (C : ChargeList) (m : Fin C.count → ℕ) : ℕ :=
  ∑ i, C.weight i * m i

private theorem truncatedSideExponent_le_charge (C : ChargeList)
    (m : Fin C.count → ℕ) (i : Fin C.count) : m i ≤ truncatedSideCharge C m := by
  unfold truncatedSideCharge
  calc
    m i = 1 * m i := by simp
    _ ≤ C.weight i * m i := Nat.mul_le_mul_right _ (C.positive i)
    _ ≤ ∑ j, C.weight j * m j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (C.weight j * m j)) (Finset.mem_univ i)

private def truncatedChargeIndices (C : ChargeList) (K : ℕ) :
    Finset (Fin C.count → ℕ) :=
  (Fintype.piFinset (fun _ : Fin C.count => Finset.range (K + 1))).filter
    (fun m => truncatedSideCharge C m ≤ K)

private theorem mem_truncatedChargeIndices (C : ChargeList) (K : ℕ)
    (m : Fin C.count → ℕ) :
    m ∈ truncatedChargeIndices C K ↔ truncatedSideCharge C m ≤ K := by
  simp only [truncatedChargeIndices, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    intro i
    exact Nat.lt_succ_of_le ((truncatedSideExponent_le_charge C m i).trans h)

private theorem truncated_chargeRetained_iff {S : LayerSpec} (K : ℕ) (μ : LayerFastIndex S) :
    chargeRetained S K μ ↔
      truncatedSideCharge S.left (truncatedLeftIndex (S := S) μ) ≤ K ∨
        truncatedSideCharge S.right (truncatedRightIndex (S := S) μ) ≤ K := by
  simp [chargeRetained, layerLeftCharge, layerRightCharge, truncatedLeftIndex,
    truncatedRightIndex, truncatedSideCharge]

private def truncatedFastIndexEquiv (S : LayerSpec) : LayerFastIndex S ≃
    (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) where
  toFun μ := (truncatedLeftIndex (S := S) μ, truncatedRightIndex (S := S) μ)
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

private theorem truncatedFastDegree_append {a b : ℕ} (m : Fin a → ℕ) (n : Fin b → ℕ) :
    additiveFastDegree (Fin.append m n) = additiveFastDegree m + additiveFastDegree n := by
  simp only [additiveFastDegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem truncatedDegree_le_sideCharge (C : ChargeList)
    (m : Fin C.count → ℕ) : additiveFastDegree m ≤ truncatedSideCharge C m := by
  unfold additiveFastDegree truncatedSideCharge
  apply Finset.sum_le_sum
  intro i hi
  simpa using Nat.mul_le_mul_right (m i) (C.positive i)

private theorem truncated_norm_fastMonomial_le {d : ℕ} (z : ComplexSpace d) (μ : Fin d → ℕ)
    {r : ℝ} (hz : ‖z‖ ≤ r) : ‖fastMonomial z μ‖ ≤ r ^ additiveFastDegree μ := by
  have hcoord (i : Fin d) : ‖z i‖ ≤ r := (norm_le_pi_norm z i).trans hz
  unfold fastMonomial additiveFastDegree
  calc
    ‖∏ i, z i ^ μ i‖ = ∏ i, ‖z i‖ ^ μ i := by simp
    _ ≤ ∏ i, r ^ μ i := by
      apply Finset.prod_le_prod₀
      · intro i hi; exact pow_nonneg (norm_nonneg _) _
      · intro i hi; exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _
    _ = r ^ ∑ i, μ i := Finset.prod_pow_eq_pow_sum Finset.univ μ r

private theorem truncated_analyticOnNhd_fastMonomial {d : ℕ} (μ : Fin d → ℕ) :
    AnalyticOnNhd ℂ (fun z : ComplexSpace d => fastMonomial z μ) Set.univ := by
  unfold fastMonomial
  apply Finset.analyticOnNhd_fun_prod Finset.univ
  intro i hi
  exact ((ContinuousLinearMap.proj (i := i) : ComplexSpace d →L[ℂ] ℂ).analyticOnNhd
    Set.univ).pow (μ i)

private theorem truncated_fixed_side_power_le {r : ℝ} (hr : 0 < r) {d K : ℕ} (hd : d ≤ K) :
    r ^ d ≤ (max 1 r) ^ K := by
  by_cases hr1 : r ≤ 1
  · calc
      r ^ d ≤ 1 := pow_le_one₀ hr.le hr1
      _ ≤ (max 1 r) ^ K := one_le_pow₀ (le_max_left 1 r)
  · have h1r : 1 ≤ r := le_of_not_ge hr1
    calc
      r ^ d ≤ r ^ K := pow_le_pow_right₀ h1r hd
      _ = (max 1 r) ^ K := by rw [max_eq_right h1r]

set_option maxHeartbeats 0 in
/-- A subseries of the retained transform (or drift) coefficients, truncated at
a slow order, is analytic in the fast arguments and the inverse clock. -/
private theorem analyticOnNhd_selected {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (kind : Bool) (K J : ℕ)
    (P : LayerFastIndex S → Prop) [DecidablePred P]
    (hP : ∀ μ, P μ → chargeRetained S K μ) (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ truncatedBox4 N) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      ∑ j ∈ Finset.range J, Z.2 ^ j * ∑' μ : LayerFastIndex S,
        if P μ then (if kind then N.transform j μ x else N.drift j μ x) *
          fastMonomial Z.1 μ else 0)
      (Metric.ball 0 N.fastRadius ×ˢ Set.univ) := by
  let F := ComplexSpace (layerFastDimension S) × ℂ
  let D : Set F := Metric.ball 0 N.fastRadius ×ˢ Set.univ
  have hDopen : IsOpen D := Metric.isOpen_ball.prod isOpen_univ
  let projFast : F →L[ℂ] ComplexSpace (layerFastDimension S) :=
    ContinuousLinearMap.fst ℂ (ComplexSpace (layerFastDimension S)) ℂ
  let projClock : F →L[ℂ] ℂ :=
    ContinuousLinearMap.snd ℂ (ComplexSpace (layerFastDimension S)) ℂ
  let a (j : ℕ) (μ : LayerFastIndex S) : ℂ :=
    if kind then N.transform j μ x else N.drift j μ x
  let term (j : ℕ) (μ : LayerFastIndex S) (Z : F) : ℂ :=
    if P μ then a j μ * fastMonomial (projFast Z) μ else 0
  have hterm (j : ℕ) (μ : LayerFastIndex S) : AnalyticOnNhd ℂ (term j μ) D := by
    by_cases hp : P μ
    · simp [term, hp]
      exact analyticOnNhd_const.mul
        ((truncated_analyticOnNhd_fastMonomial μ).compContinuousLinearMap
          (u := projFast) |>.mono (Set.subset_univ D))
    · simp [term, hp]
      exact analyticOnNhd_const
  let C : ℝ := (max 1 N.fastRadius) ^ K
  let vL (j : ℕ) : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ := fun p =>
    if truncatedSideCharge S.left p.1 ≤ K then
      C * (N.majorant kind (.left p.1) j p.2 * N.fastRadius ^ additiveFastDegree p.2)
    else 0
  let vRswap (j : ℕ) : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ) → ℝ := fun p =>
    if truncatedSideCharge S.right p.1 ≤ K then
      C * (N.majorant kind (.right p.1) j p.2 * N.fastRadius ^ additiveFastDegree p.2)
    else 0
  let vR (j : ℕ) : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ :=
    fun p => vRswap j (Equiv.prodComm _ _ p)
  let e := truncatedFastIndexEquiv S
  let u (j : ℕ) : LayerFastIndex S → ℝ := fun μ => vL j (e μ) + vR j (e μ)
  have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
  have hvLnonneg (j : ℕ) (p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ)) :
      0 ≤ vL j p := by
    dsimp [vL]
    split_ifs with hp
    · exact mul_nonneg hCnonneg (mul_nonneg
        (N.majorant_nonnegative kind (.left p.1) j p.2)
        (pow_nonneg N.fast_positive.le _))
    · exact le_rfl
  have hvRnonneg (j : ℕ) (p : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ)) :
      0 ≤ vRswap j p := by
    dsimp [vRswap]
    split_ifs with hp
    · exact mul_nonneg hCnonneg (mul_nonneg
        (N.majorant_nonnegative kind (.right p.1) j p.2)
        (pow_nonneg N.fast_positive.le _))
    · exact le_rfl
  have hvLrow (j : ℕ) (m : Fin S.left.count → ℕ) :
      Summable (fun n : Fin S.right.count → ℕ => vL j (m, n)) := by
    by_cases hm : truncatedSideCharge S.left m ≤ K
    · simpa [vL, hm, C, LayerTailRequest.dimension] using
        (N.summable kind (.left m) j).mul_left ((max 1 N.fastRadius) ^ K)
    · simp [vL, hm]
  have hvLouter (j : ℕ) : Summable (fun m : Fin S.left.count → ℕ => ∑' n, vL j (m, n)) := by
    apply summable_of_hasFiniteSupport
    refine (truncatedChargeIndices S.left K).finite_toSet.subset ?_
    intro m hm
    by_contra hmem
    have hlow : ¬ truncatedSideCharge S.left m ≤ K := by
      simpa [mem_truncatedChargeIndices] using hmem
    apply hm
    simp [vL, hlow]
  have hvLpair (j : ℕ) : Summable (vL j) :=
    (summable_prod_of_nonneg (hvLnonneg j)).2 ⟨hvLrow j, hvLouter j⟩
  have hvRrow (j : ℕ) (n : Fin S.right.count → ℕ) :
      Summable (fun m : Fin S.left.count → ℕ => vRswap j (n, m)) := by
    by_cases hn : truncatedSideCharge S.right n ≤ K
    · simpa [vRswap, hn, C, LayerTailRequest.dimension] using
        (N.summable kind (.right n) j).mul_left ((max 1 N.fastRadius) ^ K)
    · simp [vRswap, hn]
  have hvRouter (j : ℕ) : Summable (fun n : Fin S.right.count → ℕ => ∑' m, vRswap j (n, m)) := by
    apply summable_of_hasFiniteSupport
    refine (truncatedChargeIndices S.right K).finite_toSet.subset ?_
    intro n hn
    by_contra hmem
    have hlow : ¬ truncatedSideCharge S.right n ≤ K := by
      simpa [mem_truncatedChargeIndices] using hmem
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
  have htermBound (j : ℕ) (μ : LayerFastIndex S) (Z : F) (hZ : Z ∈ D) :
      ‖term j μ Z‖ ≤ u j μ := by
    let m := truncatedLeftIndex μ
    let n := truncatedRightIndex μ
    have hdecomp : Fin.append m n = μ := by
      dsimp [m, n, truncatedLeftIndex, truncatedRightIndex]
      exact Fin.append_castAdd_natAdd
    let hnTail : Fin (LayerTailRequest.left m).dimension → ℕ := n
    let hmTail : Fin (LayerTailRequest.right n).dimension → ℕ := m
    have hdegree : additiveFastDegree μ = additiveFastDegree m + additiveFastDegree n := by
      calc
        additiveFastDegree μ = additiveFastDegree (Fin.append m n) :=
          congrArg additiveFastDegree hdecomp.symm
        _ = additiveFastDegree m + additiveFastDegree n :=
          truncatedFastDegree_append m n
    have hEr : ‖Z.1‖ ≤ N.fastRadius := le_of_lt (by
      simpa only [Metric.mem_ball, dist_zero_right] using hZ.1)
    have hprojFast : projFast Z = Z.1 := by change Z.1 = Z.1; rfl
    have hmon : ‖fastMonomial (projFast Z) μ‖ ≤ N.fastRadius ^ additiveFastDegree μ := by
      rw [hprojFast]
      exact truncated_norm_fastMonomial_le Z.1 μ hEr
    by_cases hp : P μ
    · have hret : chargeRetained S K μ := hP μ hp
      rcases (truncated_chargeRetained_iff K μ).1 hret with hl | hr
      · have hcoeff : ‖a j μ‖ ≤ N.majorant kind (.left m) j n := by
          simpa [a, LayerTailRequest.index, hnTail, hdecomp] using
            N.majorizes kind (.left m) j hnTail x hx
        have hfixed : N.fastRadius ^ additiveFastDegree m ≤ C :=
          truncated_fixed_side_power_le N.fast_positive
            ((truncatedDegree_le_sideCharge S.left m).trans hl)
        have hbase : ‖a j μ * fastMonomial (projFast Z) μ‖ ≤
            C * (N.majorant kind (.left m) j n * N.fastRadius ^ additiveFastDegree n) := by
          rw [hprojFast, norm_mul]
          calc
            ‖a j μ‖ * ‖fastMonomial Z.1 μ‖ ≤
                N.majorant kind (.left m) j n * ‖fastMonomial Z.1 μ‖ :=
              mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
            _ ≤ N.majorant kind (.left m) j n * N.fastRadius ^ additiveFastDegree μ :=
              mul_le_mul_of_nonneg_left hmon
                (N.majorant_nonnegative kind (.left m) j n)
            _ = (N.majorant kind (.left m) j n * N.fastRadius ^ additiveFastDegree m) *
                N.fastRadius ^ additiveFastDegree n := by
              rw [hdegree, pow_add]; ring
            _ ≤ (N.majorant kind (.left m) j n * C) *
                N.fastRadius ^ additiveFastDegree n :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfixed
                  (N.majorant_nonnegative kind (.left m) j n))
                (pow_nonneg N.fast_positive.le _)
            _ = C * (N.majorant kind (.left m) j n *
                N.fastRadius ^ additiveFastDegree n) := by ring
        have hLval : vL j (e μ) = C * (N.majorant kind (.left m) j n *
            N.fastRadius ^ additiveFastDegree n) := by
          change (if truncatedSideCharge S.left m ≤ K then
            C * (N.majorant kind (.left m) j n * N.fastRadius ^ additiveFastDegree n)
            else 0) = _
          rw [if_pos hl]
        have hRnonneg : 0 ≤ vR j (e μ) :=
          hvRnonneg j (Equiv.prodComm _ _ (e μ))
        change ‖if P μ then a j μ * fastMonomial (projFast Z) μ else 0‖ ≤ _
        rw [if_pos hp]
        calc
          ‖a j μ * fastMonomial (projFast Z) μ‖ ≤
              C * (N.majorant kind (.left m) j n *
                N.fastRadius ^ additiveFastDegree n) := hbase
          _ = vL j (e μ) := hLval.symm
          _ ≤ vL j (e μ) + vR j (e μ) := le_add_of_nonneg_right hRnonneg
      · have hcoeff : ‖a j μ‖ ≤ N.majorant kind (.right n) j m := by
          simpa [a, LayerTailRequest.index, hmTail, hdecomp] using
            N.majorizes kind (.right n) j hmTail x hx
        have hfixed : N.fastRadius ^ additiveFastDegree n ≤ C :=
          truncated_fixed_side_power_le N.fast_positive
            ((truncatedDegree_le_sideCharge S.right n).trans hr)
        have hbase : ‖a j μ * fastMonomial (projFast Z) μ‖ ≤
            C * (N.majorant kind (.right n) j m * N.fastRadius ^ additiveFastDegree m) := by
          rw [hprojFast, norm_mul]
          calc
            ‖a j μ‖ * ‖fastMonomial Z.1 μ‖ ≤
                N.majorant kind (.right n) j m * ‖fastMonomial Z.1 μ‖ :=
              mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
            _ ≤ N.majorant kind (.right n) j m * N.fastRadius ^ additiveFastDegree μ :=
              mul_le_mul_of_nonneg_left hmon
                (N.majorant_nonnegative kind (.right n) j m)
            _ = (N.majorant kind (.right n) j m * N.fastRadius ^ additiveFastDegree n) *
                N.fastRadius ^ additiveFastDegree m := by
              rw [hdegree, pow_add]; ring
            _ ≤ (N.majorant kind (.right n) j m * C) *
                N.fastRadius ^ additiveFastDegree m :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfixed
                  (N.majorant_nonnegative kind (.right n) j m))
                (pow_nonneg N.fast_positive.le _)
            _ = C * (N.majorant kind (.right n) j m *
                N.fastRadius ^ additiveFastDegree m) := by ring
        have hRval : vR j (e μ) = C * (N.majorant kind (.right n) j m *
            N.fastRadius ^ additiveFastDegree m) := by
          change (if truncatedSideCharge S.right n ≤ K then
            C * (N.majorant kind (.right n) j m * N.fastRadius ^ additiveFastDegree m)
            else 0) = _
          rw [if_pos hr]
        have hLnonneg : 0 ≤ vL j (e μ) := hvLnonneg j (e μ)
        change ‖if P μ then a j μ * fastMonomial (projFast Z) μ else 0‖ ≤ _
        rw [if_pos hp]
        calc
          ‖a j μ * fastMonomial (projFast Z) μ‖ ≤
              C * (N.majorant kind (.right n) j m *
                N.fastRadius ^ additiveFastDegree m) := hbase
          _ = vR j (e μ) := hRval.symm
          _ ≤ vL j (e μ) + vR j (e μ) := le_add_of_nonneg_left hLnonneg
    · change ‖if P μ then a j μ * fastMonomial (projFast Z) μ else 0‖ ≤ _
      rw [if_neg hp]
      simpa [u, vR] using add_nonneg (hvLnonneg j (e μ)) (hvRnonneg j (Equiv.prodComm _ _ (e μ)))
  have hinner (j : ℕ) :
      AnalyticOnNhd ℂ (fun Z : F => ∑' μ, term j μ Z) D := by
    have hconv : TendstoUniformlyOn
        (fun s : Finset (LayerFastIndex S) => fun Z : F => ∑ μ ∈ s, term j μ Z)
        (fun Z : F => ∑' μ, term j μ Z) atTop D :=
      tendstoUniformlyOn_tsum (hu j) (fun μ Z hZ => htermBound j μ Z hZ)
    exact truncated_uniformLimit_finiteDim hDopen
      (fun s => Finset.analyticOnNhd_fun_sum s (fun μ _ => hterm j μ)) hconv
  have hfinite : AnalyticOnNhd ℂ
      (fun Z : F => ∑ j ∈ Finset.range J, projClock Z ^ j * (∑' μ, term j μ Z)) D := by
    apply Finset.analyticOnNhd_fun_sum
    intro j hj
    exact ((projClock.analyticOnNhd Set.univ).pow j |>.mono (Set.subset_univ D)).mul
      (hinner j)
  have htargetEq :
      (fun Z : F => ∑ j ∈ Finset.range J, Z.2 ^ j * ∑' μ : LayerFastIndex S,
        if P μ then (if kind then N.transform j μ x else N.drift j μ x) *
          fastMonomial Z.1 μ else 0) =
        (fun Z : F => ∑ j ∈ Finset.range J,
          projClock Z ^ j * (∑' μ, term j μ Z)) := by
    funext Z
    refine Finset.sum_congr rfl fun j hj => ?_
    change Z.2 ^ j * (∑' μ, if P μ then a j μ * fastMonomial Z.1 μ else 0) =
      Z.2 ^ j * (∑' μ, term j μ Z)
    rfl

  rw [htargetEq]
  exact hfinite

private theorem chargeRetained_of_pure {S : LayerSpec} (K : ℕ) {μ : LayerFastIndex S}
    (hμ : chargePure S μ) : chargeRetained S K μ := by
  rcases hμ with hleft | hright
  · exact (truncated_chargeRetained_iff K μ).2
      (Or.inl (by simp [truncatedSideCharge, truncatedLeftIndex, hleft]))
  · exact (truncated_chargeRetained_iff K μ).2
      (Or.inr (by simp [truncatedSideCharge, truncatedRightIndex, hright]))

private theorem analyticOnNhd_chargePureTransform'
    {S : LayerSpec} {R : LayerRectification S} (N : LayerFormalNormalization R)
    (K J : ℕ) (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox4 N) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      chargePureTransform N J x Z.1 Z.2) (Metric.ball 0 N.fastRadius ×ˢ Set.univ) := by
  simpa [chargePureTransform] using
    analyticOnNhd_selected N true K J (chargePure S) (fun μ hμ => chargeRetained_of_pure K hμ) x hx

private theorem analyticOnNhd_chargeMixedTransform'
    {S : LayerSpec} {R : LayerRectification S} (N : LayerFormalNormalization R)
    (K J : ℕ) (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox4 N) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      chargeMixedTransform N K J x Z.1 Z.2) (Metric.ball 0 N.fastRadius ×ˢ Set.univ) := by
  simpa [chargeMixedTransform] using
    analyticOnNhd_selected N true K J
      (fun μ => chargeRetained S K μ ∧ ¬ chargePure S μ)
      (fun μ hμ => hμ.1) x hx

private theorem analyticOnNhd_chargeFullDrift'
    {S : LayerSpec} {R : LayerRectification S} (N : LayerFormalNormalization R)
    (K J : ℕ) (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox4 N) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      chargeFullDrift N K J x Z.1 Z.2) (Metric.ball 0 N.fastRadius ×ˢ Set.univ) := by
  simpa [chargeFullDrift] using
    analyticOnNhd_selected N false K J
      (fun μ => chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ)
      (fun μ hμ => hμ.1) x hx

private abbrev truncatedBox2 {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) : Set (OneRatePoint S.ordinaryDimension) :=
  oneRateBox S.base.stateCenter S.base.parameterCenter (2 * N.timeRadius) (2 * N.stateRadius)
    (2 * N.parameterRadius)

private theorem truncatedBox2_subset_box4 {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) : truncatedBox2 N ⊆ truncatedBox4 N := by
  rintro x ⟨⟨s, hs, h1⟩, h2, h3⟩
  exact ⟨⟨s, hs, by linarith [N.time_positive]⟩, by linarith [N.state_positive],
    by linarith [N.parameter_positive]⟩

set_option maxHeartbeats 0 in
/-- The remaining-variable analyticity of an iterated state derivative of the
rectified field, evaluated at the purely transformed state. -/
private theorem analyticOnNhd_fieldTerm {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox2 N)
    {r : ℝ} (hr : 0 < r)
    (hpure : ∀ Z ∈ Metric.ball (0 : ComplexSpace (layerFastDimension S))
        (N.fastRadius / 4) ×ˢ Metric.ball (0 : ℂ) r,
      ‖chargePureTransform N J x Z.1 Z.2‖ ≤ N.stateRadius / 16)
    (i : ℕ) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      iteratedDeriv i (fun z => R.field ((x.1, z, x.2.2), Z.1))
        (x.2.1 + chargePureTransform N J x Z.1 Z.2))
      (Metric.ball (0 : ComplexSpace (layerFastDimension S)) (N.fastRadius / 4) ×ˢ
        Metric.ball (0 : ℂ) r) := by
  let d := layerFastDimension S
  let Fst := ComplexSpace d × ℂ
  let A : Set Fst := Metric.ball (0 : ComplexSpace d) (N.fastRadius / 4) ×ˢ
    Metric.ball (0 : ℂ) r
  let P : Fst → ℂ := fun Z => chargePureTransform N J x Z.1 Z.2
  let f : ℂ → Fst → ℂ := fun z Z => R.field ((x.1, z, x.2.2), Z.1)
  have hAopen : IsOpen A := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hx4 : x ∈ truncatedBox4 N := truncatedBox2_subset_box4 N hx
  have hP : AnalyticOnNhd ℂ P A := by
    refine (analyticOnNhd_chargePureTransform' N K J x hx4).mono ?_
    intro Z hZ
    refine ⟨mem_ball_zero_iff.mpr ?_, Set.mem_univ _⟩
    have hlt : ‖Z.1‖ < N.fastRadius / 4 := by
      simpa using mem_ball_zero_iff.mp hZ.1
    linarith [N.fast_positive]
  let V : Set (Fst × ℂ) := A ×ˢ Metric.ball (0 : ℂ) (N.stateRadius / 2)
  have hVopen : IsOpen V := hAopen.prod Metric.isOpen_ball
  have hPq : AnalyticOnNhd ℂ (fun q : Fst × ℂ => P q.1) V := by
    refine hP.comp ?_ ?_
    · exact (ContinuousLinearMap.fst ℂ Fst ℂ).analyticOnNhd V
    · intro q hq; exact hq.1
  have hq2 : AnalyticOnNhd ℂ (fun q : Fst × ℂ => q.2) V :=
    (ContinuousLinearMap.snd ℂ Fst ℂ).analyticOnNhd V
  have hz : AnalyticOnNhd ℂ (fun q : Fst × ℂ => x.2.1 + P q.1 + q.2) V :=
    (analyticOnNhd_const.add hPq).add hq2
  have hslow : AnalyticOnNhd ℂ (fun q : Fst × ℂ =>
      ((x.1, x.2.1 + P q.1 + q.2, x.2.2) : OneRatePoint S.ordinaryDimension)) V :=
    analyticOnNhd_const.prod (hz.prod analyticOnNhd_const)
  have hfast : AnalyticOnNhd ℂ (fun q : Fst × ℂ => q.1.1) V :=
    ((ContinuousLinearMap.fst ℂ (ComplexSpace d) ℂ).comp
      (ContinuousLinearMap.fst ℂ Fst ℂ)).analyticOnNhd V
  have hΦ : AnalyticOnNhd ℂ (fun q : Fst × ℂ =>
      (((x.1, x.2.1 + P q.1 + q.2, x.2.2) : OneRatePoint S.ordinaryDimension), q.1.1)) V :=
    hslow.prod hfast
  have hmap : Set.MapsTo (fun q : Fst × ℂ =>
      (((x.1, x.2.1 + P q.1 + q.2, x.2.2) : OneRatePoint S.ordinaryDimension), q.1.1)) V
      {y : OneRatePoint S.ordinaryDimension × ComplexSpace d |
        y.1 ∈ oneRateBox S.base.stateCenter S.base.parameterCenter R.timeRadius
          R.stateRadius R.parameterRadius ∧ ‖y.2‖ < R.fastRadius} := by
    rintro ⟨⟨E, h⟩, v⟩ ⟨⟨hE, hh⟩, hv⟩
    obtain ⟨⟨t, ht, h1⟩, h2, h3⟩ := hx
    have hE' : ‖E‖ < N.fastRadius / 4 := mem_ball_zero_iff.mp hE
    have hv' : ‖v‖ < N.stateRadius / 2 := mem_ball_zero_iff.mp hv
    have hp : ‖P (E, h)‖ ≤ N.stateRadius / 16 :=
      hpure (E, h) ⟨hE, hh⟩
    refine ⟨⟨⟨t, ht, ?_⟩, ?_, ?_⟩, ?_⟩
    · linarith [N.time_positive, N.time_inside]
    · have htri : ‖x.2.1 + P (E, h) + v - (S.base.stateCenter : ℂ)‖
          ≤ ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + ‖P (E, h)‖ + ‖v‖ := by
        have hsplit : x.2.1 + P (E, h) + v - (S.base.stateCenter : ℂ) =
            (x.2.1 - (S.base.stateCenter : ℂ)) + (P (E, h) + v) := by ring
        rw [hsplit]
        calc
          ‖(x.2.1 - (S.base.stateCenter : ℂ)) + (P (E, h) + v)‖
              ≤ ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + ‖P (E, h) + v‖ := norm_add_le _ _
          _ ≤ ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + (‖P (E, h)‖ + ‖v‖) := by
            have htri := norm_add_le (P (E, h)) v
            linarith
          _ = ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + ‖P (E, h)‖ + ‖v‖ := by ring
      calc
        ‖x.2.1 + P (E, h) + v - (S.base.stateCenter : ℂ)‖
            ≤ ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + ‖P (E, h)‖ + ‖v‖ := htri
        _ < 2 * N.stateRadius + N.stateRadius / 16 + N.stateRadius / 2 := by linarith
        _ < R.stateRadius := by linarith [N.state_inside, N.state_positive]
    · linarith [N.parameter_positive, N.parameter_inside]
    · calc ‖E‖ < N.fastRadius / 4 := hE'
        _ < R.fastRadius := by linarith [N.fast_inside, N.fast_positive]
  have hG : AnalyticOnNhd ℂ (fun q : Fst × ℂ =>
      R.field (((x.1, x.2.1 + P q.1 + q.2, x.2.2) : OneRatePoint S.ordinaryDimension), q.1.1)) V :=
    R.field_analytic.comp hΦ hmap
  have hiter := truncated_analyticOnNhd_iteratedDeriv_snd hVopen hG i
  have hVzero : {q : Fst | (q, 0) ∈ V} = A := by
    ext q
    simp [V, Metric.mem_ball, N.state_positive]
  rw [hVzero] at hiter
  refine hiter.congr hAopen ?_
  intro Z hZ
  change iteratedDeriv i (fun v : ℂ => R.field (((x.1, x.2.1 + P Z + v, x.2.2) :
    OneRatePoint S.ordinaryDimension), Z.1)) 0 =
    iteratedDeriv i (fun z => R.field ((x.1, z, x.2.2), Z.1))
      (x.2.1 + chargePureTransform N J x Z.1 Z.2)
  have hshift : (fun v : ℂ => R.field (((x.1, x.2.1 + P Z + v, x.2.2) :
      OneRatePoint S.ordinaryDimension), Z.1)) =
      (fun v => (fun z => R.field ((x.1, z, x.2.2), Z.1)) ((x.2.1 + P Z) + v)) := by
    funext v
    simp only [add_assoc]
  rw [hshift]
  simpa [P] using congrFun (iteratedDeriv_comp_const_add i
    (fun z => R.field ((x.1, z, x.2.2), Z.1)) (x.2.1 + P Z)) 0

set_option maxHeartbeats 0 in
/-- The remaining-variable analyticity of an iterated state derivative of the
rectified field, evaluated at the purely transformed state. -/
private theorem analyticOnNhd_fieldTerm' {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox2 N)
    {a r : ℝ} (ha : 0 < a) (har : a ≤ N.fastRadius) (hr : 0 < r)
    (hpure : ∀ Z ∈ Metric.ball (0 : ComplexSpace (layerFastDimension S))
        a ×ˢ Metric.ball (0 : ℂ) r,
      ‖chargePureTransform N J x Z.1 Z.2‖ ≤ N.stateRadius / 16)
    (i : ℕ) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      iteratedDeriv i (fun z => R.field ((x.1, z, x.2.2), Z.1))
        (x.2.1 + chargePureTransform N J x Z.1 Z.2))
      (Metric.ball (0 : ComplexSpace (layerFastDimension S)) a ×ˢ
        Metric.ball (0 : ℂ) r) := by
  let d := layerFastDimension S
  let Fst := ComplexSpace d × ℂ
  let A : Set Fst := Metric.ball (0 : ComplexSpace d) a ×ˢ
    Metric.ball (0 : ℂ) r
  let P : Fst → ℂ := fun Z => chargePureTransform N J x Z.1 Z.2
  let f : ℂ → Fst → ℂ := fun z Z => R.field ((x.1, z, x.2.2), Z.1)
  have hAopen : IsOpen A := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hx4 : x ∈ truncatedBox4 N := truncatedBox2_subset_box4 N hx
  have hP : AnalyticOnNhd ℂ P A := by
    refine (analyticOnNhd_chargePureTransform' N K J x hx4).mono ?_
    intro Z hZ
    refine ⟨mem_ball_zero_iff.mpr ?_, Set.mem_univ _⟩
    exact lt_of_lt_of_le (mem_ball_zero_iff.mp hZ.1) har
  let V : Set (Fst × ℂ) := A ×ˢ Metric.ball (0 : ℂ) (N.stateRadius / 2)
  have hVopen : IsOpen V := hAopen.prod Metric.isOpen_ball
  have hPq : AnalyticOnNhd ℂ (fun q : Fst × ℂ => P q.1) V := by
    refine hP.comp ?_ ?_
    · exact (ContinuousLinearMap.fst ℂ Fst ℂ).analyticOnNhd V
    · intro q hq; exact hq.1
  have hq2 : AnalyticOnNhd ℂ (fun q : Fst × ℂ => q.2) V :=
    (ContinuousLinearMap.snd ℂ Fst ℂ).analyticOnNhd V
  have hz : AnalyticOnNhd ℂ (fun q : Fst × ℂ => x.2.1 + P q.1 + q.2) V :=
    (analyticOnNhd_const.add hPq).add hq2
  have hslow : AnalyticOnNhd ℂ (fun q : Fst × ℂ =>
      ((x.1, x.2.1 + P q.1 + q.2, x.2.2) : OneRatePoint S.ordinaryDimension)) V :=
    analyticOnNhd_const.prod (hz.prod analyticOnNhd_const)
  have hfast : AnalyticOnNhd ℂ (fun q : Fst × ℂ => q.1.1) V :=
    ((ContinuousLinearMap.fst ℂ (ComplexSpace d) ℂ).comp
      (ContinuousLinearMap.fst ℂ Fst ℂ)).analyticOnNhd V
  have hΦ : AnalyticOnNhd ℂ (fun q : Fst × ℂ =>
      (((x.1, x.2.1 + P q.1 + q.2, x.2.2) : OneRatePoint S.ordinaryDimension), q.1.1)) V :=
    hslow.prod hfast
  have hmap : Set.MapsTo (fun q : Fst × ℂ =>
      (((x.1, x.2.1 + P q.1 + q.2, x.2.2) : OneRatePoint S.ordinaryDimension), q.1.1)) V
      {y : OneRatePoint S.ordinaryDimension × ComplexSpace d |
        y.1 ∈ oneRateBox S.base.stateCenter S.base.parameterCenter R.timeRadius
          R.stateRadius R.parameterRadius ∧ ‖y.2‖ < R.fastRadius} := by
    rintro ⟨⟨E, h⟩, v⟩ ⟨⟨hE, hh⟩, hv⟩
    obtain ⟨⟨t, ht, h1⟩, h2, h3⟩ := hx
    have hE' : ‖E‖ < a := mem_ball_zero_iff.mp hE
    have hv' : ‖v‖ < N.stateRadius / 2 := mem_ball_zero_iff.mp hv
    have hp : ‖P (E, h)‖ ≤ N.stateRadius / 16 :=
      hpure (E, h) ⟨hE, hh⟩
    refine ⟨⟨⟨t, ht, ?_⟩, ?_, ?_⟩, ?_⟩
    · linarith [N.time_positive, N.time_inside]
    · have htri : ‖x.2.1 + P (E, h) + v - (S.base.stateCenter : ℂ)‖
          ≤ ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + ‖P (E, h)‖ + ‖v‖ := by
        have hsplit : x.2.1 + P (E, h) + v - (S.base.stateCenter : ℂ) =
            (x.2.1 - (S.base.stateCenter : ℂ)) + (P (E, h) + v) := by ring
        rw [hsplit]
        calc
          ‖(x.2.1 - (S.base.stateCenter : ℂ)) + (P (E, h) + v)‖
              ≤ ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + ‖P (E, h) + v‖ := norm_add_le _ _
          _ ≤ ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + (‖P (E, h)‖ + ‖v‖) := by
            have htri := norm_add_le (P (E, h)) v
            linarith
          _ = ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + ‖P (E, h)‖ + ‖v‖ := by ring
      calc
        ‖x.2.1 + P (E, h) + v - (S.base.stateCenter : ℂ)‖
            ≤ ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + ‖P (E, h)‖ + ‖v‖ := htri
        _ < 2 * N.stateRadius + N.stateRadius / 16 + N.stateRadius / 2 := by linarith
        _ < R.stateRadius := by linarith [N.state_inside, N.state_positive]
    · linarith [N.parameter_positive, N.parameter_inside]
    · calc ‖E‖ < a := hE'
        _ ≤ N.fastRadius := har
        _ < R.fastRadius := by linarith [N.fast_inside, N.fast_positive]
  have hG : AnalyticOnNhd ℂ (fun q : Fst × ℂ =>
      R.field (((x.1, x.2.1 + P q.1 + q.2, x.2.2) : OneRatePoint S.ordinaryDimension), q.1.1)) V :=
    R.field_analytic.comp hΦ hmap
  have hiter := truncated_analyticOnNhd_iteratedDeriv_snd hVopen hG i
  have hVzero : {q : Fst | (q, 0) ∈ V} = A := by
    ext q
    simp [V, Metric.mem_ball, N.state_positive]
  rw [hVzero] at hiter
  refine hiter.congr hAopen ?_
  intro Z hZ
  change iteratedDeriv i (fun v : ℂ => R.field (((x.1, x.2.1 + P Z + v, x.2.2) :
    OneRatePoint S.ordinaryDimension), Z.1)) 0 =
    iteratedDeriv i (fun z => R.field ((x.1, z, x.2.2), Z.1))
      (x.2.1 + chargePureTransform N J x Z.1 Z.2)
  have hshift : (fun v : ℂ => R.field (((x.1, x.2.1 + P Z + v, x.2.2) :
      OneRatePoint S.ordinaryDimension), Z.1)) =
      (fun v => (fun z => R.field ((x.1, z, x.2.2), Z.1)) ((x.2.1 + P Z) + v)) := by
    funext v
    simp only [add_assoc]
  rw [hshift]
  simpa [P] using congrFun (iteratedDeriv_comp_const_add i
    (fun z => R.field ((x.1, z, x.2.2), Z.1)) (x.2.1 + P Z)) 0

set_option maxHeartbeats 0 in
/-- The derivative in the first variable of a jointly analytic function is
analytic in the remaining variables. -/
private theorem truncated_analyticOnNhd_deriv_param
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Set (ℂ × F)} (hV : IsOpen V) {f : ℂ × F → ℂ}
    (hf : AnalyticOnNhd ℂ f V) (s0 : ℂ) :
    AnalyticOnNhd ℂ (fun q : F => deriv (fun s => f (s, q)) s0) {q | (s0, q) ∈ V} := by
  let v : ℂ × F := (1, 0)
  have hF : AnalyticOnNhd ℂ (fun y : ℂ × F => fderiv ℂ f y) V :=
    hf.fderiv_of_isOpen hV
  have hEval : AnalyticOnNhd ℂ (fun y : ℂ × F => fderiv ℂ f y v) V := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℂ ℂ v).comp_analyticOnNhd hF)
  have hpair : AnalyticOnNhd ℂ (fun q : F => ((s0, q) : ℂ × F)) {q | (s0, q) ∈ V} :=
    analyticOnNhd_const.prod analyticOnNhd_id
  have hcomp := hEval.comp hpair (by intro q hq; exact hq)
  refine hcomp.congr ?_ ?_
  · exact hV.preimage (continuous_const.prodMk continuous_id)
  · intro q hq
    have hline : HasDerivAt (fun s : ℂ => ((s, q) : ℂ × F)) (1, 0) s0 := by
      simpa using (hasDerivAt_id s0).prodMk (hasDerivAt_const (x := s0) (c := q))
    have hderiv : deriv (fun s : ℂ => f (s, q)) s0 = fderiv ℂ f (s0, q) v := by
      rw [← fderiv_apply_one_eq_deriv]
      change (fderiv ℂ (f ∘ (fun s : ℂ => (s, q))) s0) 1 = _
      rw [fderiv_comp s0 ((hf (s0, q) hq).differentiableAt) hline.differentiableAt]
      rw [ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv, hline.deriv]
    exact hderiv.symm

/-- The slow derivative of the truncated transform is analytic in the fast
arguments and the inverse clock. -/
private theorem analyticOnNhd_slowDeriv {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox2 N) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      deriv (fun s => chargeTransform N K J (s, x.2.1, x.2.2) Z.1 Z.2) x.1)
      (Metric.ball 0 N.fastRadius ×ˢ Set.univ) := by
  let V : Set (ℂ × (ComplexSpace (layerFastDimension S) × ℂ)) :=
    Metric.ball x.1 N.timeRadius ×ˢ
      (Metric.ball 0 N.fastRadius ×ˢ Set.univ)
  have hVopen : IsOpen V := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod isOpen_univ)
  have hf : AnalyticOnNhd ℂ (fun p : ℂ × (ComplexSpace (layerFastDimension S) × ℂ) =>
      chargeTransform N K J (p.1, x.2.1, x.2.2) p.2.1 p.2.2) V := by
    have hΦ : AnalyticOnNhd ℂ (fun p : ℂ × (ComplexSpace (layerFastDimension S) × ℂ) =>
        (((p.1, x.2.1, x.2.2) : OneRatePoint S.ordinaryDimension), p.2)) V :=
      (((ContinuousLinearMap.fst ℂ ℂ (ComplexSpace (layerFastDimension S) × ℂ)).analyticOnNhd V).prod
        (analyticOnNhd_const.prod analyticOnNhd_const)).prod
        ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace (layerFastDimension S) × ℂ)).analyticOnNhd V)
    have hmap : Set.MapsTo (fun p : ℂ × (ComplexSpace (layerFastDimension S) × ℂ) =>
        (((p.1, x.2.1, x.2.2) : OneRatePoint S.ordinaryDimension), p.2)) V
        (truncatedBox4 N ×ˢ (Metric.ball 0 N.fastRadius ×ˢ Set.univ)) := by
      rintro ⟨s, ⟨E, h⟩⟩ ⟨hs, hE, hh⟩
      obtain ⟨⟨t, ht, h1⟩, h2, h3⟩ := hx
      refine ⟨⟨⟨t, ht, ?_⟩, ?_, ?_⟩, hE, hh⟩
      · have hs' : ‖s - x.1‖ < N.timeRadius := by
          simpa [Metric.mem_ball, dist_eq_norm] using hs
        have htri := norm_sub_le_norm_sub_add_norm_sub s x.1 (t : ℂ)
        linarith [N.time_positive]
      · linarith [N.state_positive]
      · linarith [N.parameter_positive]
    simpa [Function.comp_def] using (analyticOnNhd_chargeTransform N K J).comp hΦ hmap
  have h := truncated_analyticOnNhd_deriv_param hVopen hf x.1
  have hset : {q : ComplexSpace (layerFastDimension S) × ℂ | (x.1, q) ∈ V} =
      Metric.ball 0 N.fastRadius ×ˢ Set.univ := by
    ext q
    simp [V, Metric.mem_ball, N.time_positive]
  rw [hset] at h
  exact h

/-- The state derivative of the truncated transform is analytic in the fast
arguments and the inverse clock. -/
private theorem analyticOnNhd_stateDeriv {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox2 N) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      deriv (fun y => chargeTransform N K J (x.1, y, x.2.2) Z.1 Z.2) x.2.1)
      (Metric.ball 0 N.fastRadius ×ˢ Set.univ) := by
  let V : Set (ℂ × (ComplexSpace (layerFastDimension S) × ℂ)) :=
    Metric.ball x.2.1 N.stateRadius ×ˢ
      (Metric.ball 0 N.fastRadius ×ˢ Set.univ)
  have hVopen : IsOpen V := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod isOpen_univ)
  have hf : AnalyticOnNhd ℂ (fun p : ℂ × (ComplexSpace (layerFastDimension S) × ℂ) =>
      chargeTransform N K J (x.1, p.1, x.2.2) p.2.1 p.2.2) V := by
    have hΦ : AnalyticOnNhd ℂ (fun p : ℂ × (ComplexSpace (layerFastDimension S) × ℂ) =>
        (((x.1, p.1, x.2.2) : OneRatePoint S.ordinaryDimension), p.2)) V :=
      (analyticOnNhd_const.prod
        (((ContinuousLinearMap.fst ℂ ℂ (ComplexSpace (layerFastDimension S) × ℂ)).analyticOnNhd V).prod
          analyticOnNhd_const)).prod
        ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace (layerFastDimension S) × ℂ)).analyticOnNhd V)
    have hmap : Set.MapsTo (fun p : ℂ × (ComplexSpace (layerFastDimension S) × ℂ) =>
        (((x.1, p.1, x.2.2) : OneRatePoint S.ordinaryDimension), p.2)) V
        (truncatedBox4 N ×ˢ (Metric.ball 0 N.fastRadius ×ˢ Set.univ)) := by
      rintro ⟨y, ⟨E, h⟩⟩ ⟨hy, hE, hh⟩
      obtain ⟨⟨t, ht, h1⟩, h2, h3⟩ := hx
      refine ⟨⟨⟨t, ht, ?_⟩, ?_, ?_⟩, hE, hh⟩
      · linarith [N.time_positive]
      · have hy' : ‖y - x.2.1‖ < N.stateRadius := by
          simpa [Metric.mem_ball, dist_eq_norm] using hy
        have htri := norm_sub_le_norm_sub_add_norm_sub y x.2.1 (S.base.stateCenter : ℂ)
        linarith [N.state_positive]
      · linarith [N.parameter_positive]
    simpa [Function.comp_def] using (analyticOnNhd_chargeTransform N K J).comp hΦ hmap
  have h := truncated_analyticOnNhd_deriv_param hVopen hf x.2.1
  have hset : {q : ComplexSpace (layerFastDimension S) × ℂ | (x.2.1, q) ∈ V} =
      Metric.ball 0 N.fastRadius ×ˢ Set.univ := by
    ext q
    simp [V, Metric.mem_ball, N.state_positive]
  rw [hset] at h
  exact h


private theorem real_exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  norm_num at h
  linarith

private theorem analyticOnNhd_layerFlowFast {S : LayerSpec} :
    AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace (layerFastDimension S) =>
      layerFlowFast S p.1 p.2) Set.univ := by
  refine AnalyticOnNhd.pi (fun k => ?_)
  revert k
  show ∀ k : Fin (S.left.count + S.right.count), AnalyticOnNhd ℂ
    (fun p : ℂ × ComplexSpace (layerFastDimension S) =>
      layerFlowFast S p.1 p.2 k) Set.univ
  intro k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · have hcoord : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace (layerFastDimension S) =>
        p.2 (Fin.castAdd S.right.count i)) Set.univ :=
      ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin (layerFastDimension S) => ℂ)
        (Fin.castAdd S.right.count i)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace (layerFastDimension S)))).analyticOnNhd Set.univ
    have hconst : AnalyticOnNhd ℂ (fun _ : ℂ × ComplexSpace (layerFastDimension S) =>
        (-(S.left.weight i : ℂ))) Set.univ := analyticOnNhd_const
    have hfst : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace (layerFastDimension S) =>
        p.1) Set.univ := by
      simpa using (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace (layerFastDimension S))).analyticOnNhd
        Set.univ
    have harg : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace (layerFastDimension S) =>
        (-(S.left.weight i : ℂ)) * p.1) Set.univ := by
      simpa only [mul_comm] using hfst.mul hconst
    have hexp : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace (layerFastDimension S) =>
        Complex.exp (-(S.left.weight i : ℂ) * p.1)) Set.univ :=
      analyticOnNhd_cexp.comp harg (by intro x _; exact Set.mem_univ _)
    simpa only [layerFlowFast, Fin.append_left] using hcoord.mul hexp
  · have hcoord : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace (layerFastDimension S) =>
        p.2 (Fin.natAdd S.left.count i)) Set.univ :=
      ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin (layerFastDimension S) => ℂ)
        (Fin.natAdd S.left.count i)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace (layerFastDimension S)))).analyticOnNhd Set.univ
    have hconst : AnalyticOnNhd ℂ (fun _ : ℂ × ComplexSpace (layerFastDimension S) =>
        (S.right.weight i : ℂ)) Set.univ := analyticOnNhd_const
    have hfst : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace (layerFastDimension S) =>
        p.1) Set.univ := by
      simpa using (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace (layerFastDimension S))).analyticOnNhd
        Set.univ
    have harg : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace (layerFastDimension S) =>
        (S.right.weight i : ℂ) * p.1) Set.univ := by
      simpa only [mul_comm] using hfst.mul hconst
    have hexp : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace (layerFastDimension S) =>
        Complex.exp ((S.right.weight i : ℂ) * p.1)) Set.univ :=
      analyticOnNhd_cexp.comp harg (by intro x _; exact Set.mem_univ _)
    simpa only [layerFlowFast, Fin.append_right] using hcoord.mul hexp

private theorem norm_layerFlowFast_le {S : LayerSpec} (τ : ℂ)
    (E : ComplexSpace (layerFastDimension S)) {W : ℝ}
    (hleft : ∀ i, (S.left.weight i : ℝ) ≤ W)
    (hright : ∀ i, (S.right.weight i : ℝ) ≤ W)
    (hτ : W * ‖τ‖ ≤ 1) :
    ‖layerFlowFast S τ E‖ ≤ 3 * ‖E‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · rw [layerFlowFast, Fin.append_left]
    have hz : (-(S.left.weight i : ℂ) * τ).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_neg, Complex.norm_natCast]
      calc (S.left.weight i : ℝ) * ‖τ‖ ≤ W * ‖τ‖ :=
            mul_le_mul_of_nonneg_right (hleft i) (norm_nonneg τ)
        _ ≤ 1 := hτ
    calc ‖E (Fin.castAdd S.right.count i) * Complex.exp (-(S.left.weight i : ℂ) * τ)‖
        = ‖E (Fin.castAdd S.right.count i)‖ * ‖Complex.exp (-(S.left.weight i : ℂ) * τ)‖ :=
          norm_mul _ _
      _ = ‖E (Fin.castAdd S.right.count i)‖ *
          Real.exp (-(S.left.weight i : ℂ) * τ).re := by rw [Complex.norm_exp]
      _ ≤ ‖E‖ * Real.exp 1 := by
        refine mul_le_mul (norm_le_pi_norm E _) ?_ (by positivity) (norm_nonneg _)
        exact Real.exp_le_exp.mpr hz
      _ ≤ ‖E‖ * 3 := mul_le_mul_of_nonneg_left real_exp_one_le_three (norm_nonneg _)
      _ = 3 * ‖E‖ := by ring
  · rw [layerFlowFast, Fin.append_right]
    have hz : ((S.right.weight i : ℂ) * τ).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_natCast]
      calc (S.right.weight i : ℝ) * ‖τ‖ ≤ W * ‖τ‖ :=
            mul_le_mul_of_nonneg_right (hright i) (norm_nonneg τ)
        _ ≤ 1 := hτ
    calc ‖E (Fin.natAdd S.left.count i) * Complex.exp ((S.right.weight i : ℂ) * τ)‖
        = ‖E (Fin.natAdd S.left.count i)‖ * ‖Complex.exp ((S.right.weight i : ℂ) * τ)‖ :=
          norm_mul _ _
      _ = ‖E (Fin.natAdd S.left.count i)‖ *
          Real.exp ((S.right.weight i : ℂ) * τ).re := by rw [Complex.norm_exp]
      _ ≤ ‖E‖ * Real.exp 1 := by
        refine mul_le_mul (norm_le_pi_norm E _) ?_ (by positivity) (norm_nonneg _)
        exact Real.exp_le_exp.mpr hz
      _ ≤ ‖E‖ * 3 := mul_le_mul_of_nonneg_left real_exp_one_le_three (norm_nonneg _)
      _ = 3 * ‖E‖ := by ring

private theorem analyticOnNhd_flowTerm {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox2 N)
    {a : ℝ} (ha : 0 < a) (haN : 3 * a < N.fastRadius) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      deriv (fun τ => chargeTransform N K J x (layerFlowFast S τ Z.1) Z.2) 0)
      (Metric.ball 0 a ×ˢ Set.univ) := by
  have hx4 := truncatedBox2_subset_box4 N hx
  let W : ℝ := (∑ i : Fin S.left.count, (S.left.weight i : ℝ)) +
    (∑ i : Fin S.right.count, (S.right.weight i : ℝ)) + 1
  have hWpos : 0 < W := by
    have h1 : 0 ≤ (∑ i : Fin S.left.count, (S.left.weight i : ℝ)) :=
      Finset.sum_nonneg (fun i _ => by positivity)
    have h2 : 0 ≤ (∑ i : Fin S.right.count, (S.right.weight i : ℝ)) :=
      Finset.sum_nonneg (fun i _ => by positivity)
    dsimp [W]; linarith
  have hleft : ∀ i, (S.left.weight i : ℝ) ≤ W := by
    intro i
    have h1 : (S.left.weight i : ℝ) ≤ ∑ j : Fin S.left.count, (S.left.weight j : ℝ) :=
      Finset.single_le_sum (f := fun j : Fin S.left.count => (S.left.weight j : ℝ))
        (fun j _ => by positivity) (Finset.mem_univ i)
    have h2 : 0 ≤ (∑ j : Fin S.right.count, (S.right.weight j : ℝ)) :=
      Finset.sum_nonneg (fun j _ => by positivity)
    dsimp [W]; linarith
  have hright : ∀ i, (S.right.weight i : ℝ) ≤ W := by
    intro i
    have h1 : (S.right.weight i : ℝ) ≤ ∑ j : Fin S.right.count, (S.right.weight j : ℝ) :=
      Finset.single_le_sum (f := fun j : Fin S.right.count => (S.right.weight j : ℝ))
        (fun j _ => by positivity) (Finset.mem_univ i)
    have h2 : 0 ≤ (∑ j : Fin S.left.count, (S.left.weight j : ℝ)) :=
      Finset.sum_nonneg (fun j _ => by positivity)
    dsimp [W]; linarith
  let τr : ℝ := 1 / W
  have hτr : 0 < τr := by dsimp [τr]; positivity
  let V : Set (ℂ × (ComplexSpace (layerFastDimension S) × ℂ)) :=
    Metric.ball 0 τr ×ˢ (Metric.ball 0 a ×ˢ Set.univ)
  have hVopen : IsOpen V := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod isOpen_univ)
  have hflow : AnalyticOnNhd ℂ (fun p : ℂ × (ComplexSpace (layerFastDimension S) × ℂ) =>
      layerFlowFast S p.1 p.2.1) V := by
    have hproj : AnalyticOnNhd ℂ (fun p : ℂ × (ComplexSpace (layerFastDimension S) × ℂ) =>
        (p.1, p.2.1)) V :=
      ((ContinuousLinearMap.fst ℂ ℂ (ComplexSpace (layerFastDimension S) × ℂ)).analyticOnNhd V).prod
        (((ContinuousLinearMap.fst ℂ (ComplexSpace (layerFastDimension S)) ℂ).comp
          (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace (layerFastDimension S) × ℂ))).analyticOnNhd V)
    exact (analyticOnNhd_layerFlowFast (S := S)).comp hproj (by intro p _; exact Set.mem_univ _)
  have hf : AnalyticOnNhd ℂ (fun p : ℂ × (ComplexSpace (layerFastDimension S) × ℂ) =>
      chargeTransform N K J x (layerFlowFast S p.1 p.2.1) p.2.2) V := by
    have hΦ : AnalyticOnNhd ℂ (fun p : ℂ × (ComplexSpace (layerFastDimension S) × ℂ) =>
        (x, (layerFlowFast S p.1 p.2.1, p.2.2))) V :=
      (analyticOnNhd_const (v := x)).prod
        (hflow.prod (by
          have h1 : AnalyticOnNhd ℂ
              (fun q : ComplexSpace (layerFastDimension S) × ℂ => q.2) Set.univ := by
            simpa using (ContinuousLinearMap.snd ℂ
              (ComplexSpace (layerFastDimension S)) ℂ).analyticOnNhd Set.univ
          have h2 : AnalyticOnNhd ℂ
              (fun p : ℂ × (ComplexSpace (layerFastDimension S) × ℂ) => p.2) V := by
            simpa using (ContinuousLinearMap.snd ℂ ℂ
              (ComplexSpace (layerFastDimension S) × ℂ)).analyticOnNhd V
          exact h1.comp h2 (by intro p _; exact Set.mem_univ _)))
    have hmap : Set.MapsTo (fun p : ℂ × (ComplexSpace (layerFastDimension S) × ℂ) =>
        (x, (layerFlowFast S p.1 p.2.1, p.2.2))) V
        (truncatedBox4 N ×ˢ
          (Metric.ball 0 N.fastRadius ×ˢ (Set.univ : Set ℂ))) := by
      rintro ⟨τ, ⟨E, h⟩⟩ ⟨hτ, hE, hh⟩
      have hτ' : ‖τ‖ < τr := mem_ball_zero_iff.mp hτ
      have hE' : ‖E‖ < a := mem_ball_zero_iff.mp hE
      have hWτ : W * ‖τ‖ < 1 := by
        have hmul : W * ‖τ‖ < W * τr := mul_lt_mul_of_pos_left hτ' hWpos
        have hτr' : τr = 1 / W := rfl
        rw [hτr', mul_one_div, div_self hWpos.ne'] at hmul
        exact hmul
      have hflowle : ‖layerFlowFast S τ E‖ ≤ 3 * ‖E‖ :=
        norm_layerFlowFast_le (S := S) τ E hleft hright hWτ.le
      have hflt : ‖layerFlowFast S τ E‖ < N.fastRadius := by
        calc ‖layerFlowFast S τ E‖ ≤ 3 * ‖E‖ := hflowle
          _ < 3 * a := by linarith
          _ < N.fastRadius := haN
      exact ⟨hx4, mem_ball_zero_iff.mpr hflt, Set.mem_univ _⟩
    simpa [Function.comp_def] using (analyticOnNhd_chargeTransform N K J).comp hΦ hmap
  have h := truncated_analyticOnNhd_deriv_param hVopen hf (0 : ℂ)
  have hset : {q : ComplexSpace (layerFastDimension S) × ℂ | ((0 : ℂ), q) ∈ V} =
      Metric.ball 0 a ×ˢ Set.univ := by
    ext q
    simp [V, Metric.mem_ball, hτr]
  rw [hset] at h
  exact h


set_option maxHeartbeats 0 in
/-- The truncated residual is analytic on the amplitude disk and the small
inverse-clock disk. -/
private theorem analyticOnNhd_layerTruncatedResidual_ball {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (B : LayerLibrarySize N)
    (hB : B.amplitude ≤ layerChargeAmplitude N) (K J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox2 N)
    {δ : ℝ} (hδ : 0 < δ)
    (hpure : ∀ (E : ComplexSpace (layerFastDimension S)) (h : ℂ),
      ‖E‖ < 4 * B.amplitude → ‖h‖ < 2 * δ / (J + 1) →
        ‖chargePureTransform N J x E h‖ ≤ N.stateRadius / 16) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
        layerTruncatedResidual N K J x Z.1 Z.2)
      (Metric.ball 0 (4 * B.amplitude) ×ˢ Metric.ball 0 (2 * δ / ((J : ℝ) + 1))) := by
  let a : ℝ := 4 * B.amplitude
  let r : ℝ := 2 * δ / ((J : ℝ) + 1)
  have ha : 0 < a := by
    dsimp [a]
    exact mul_pos (by norm_num) B.amplitude_positive
  have hr : 0 < r := by
    dsimp [r]
    have hJ : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    exact div_pos (by linarith) hJ
  have hNfr : 16 * B.amplitude < N.fastRadius :=
    lt_of_lt_of_le B.amplitude_room
      (le_trans (min_le_right _ _) (min_le_right _ _))
  have haroom : a ≤ N.fastRadius := by dsimp [a]; linarith
  have h3a : 3 * a < N.fastRadius := by dsimp [a]; linarith
  have hx4 : x ∈ truncatedBox4 N := truncatedBox2_subset_box4 N hx
  have hsub : Metric.ball (0 : ComplexSpace (layerFastDimension S)) a ×ˢ
      Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 N.fastRadius ×ˢ Set.univ :=
    Set.prod_mono (Metric.ball_subset_ball haroom) (Set.subset_univ _)
  have hsubr : Metric.ball (0 : ComplexSpace (layerFastDimension S)) a ×ˢ
      Metric.ball (0 : ℂ) r ⊆
      Metric.ball (0 : ComplexSpace (layerFastDimension S)) a ×ˢ Set.univ :=
    Set.prod_mono (Subset.refl _) (Set.subset_univ _)
  have hpure' : ∀ Z ∈ Metric.ball (0 : ComplexSpace (layerFastDimension S)) a ×ˢ
      Metric.ball (0 : ℂ) r,
      ‖chargePureTransform N J x Z.1 Z.2‖ ≤ N.stateRadius / 16 := by
    rintro ⟨E, h⟩ ⟨hE, hh⟩
    exact hpure E h (mem_ball_zero_iff.mp hE) (mem_ball_zero_iff.mp hh)
  have hfield : ∀ i : ℕ, AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      iteratedDeriv i (fun z => R.field ((x.1, z, x.2.2), Z.1))
        (x.2.1 + chargePureTransform N J x Z.1 Z.2))
      (Metric.ball 0 a ×ˢ Metric.ball 0 r) :=
    fun i => analyticOnNhd_fieldTerm' N K J x hx ha haroom hr hpure' i
  have hmixed : AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      chargeMixedTransform N K J x Z.1 Z.2) (Metric.ball 0 a ×ˢ Metric.ball 0 r) :=
    (analyticOnNhd_chargeMixedTransform' N K J x hx4).mono hsub
  have hdrift : AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      chargeFullDrift N K J x Z.1 Z.2) (Metric.ball 0 a ×ˢ Metric.ball 0 r) :=
    (analyticOnNhd_chargeFullDrift' N K J x hx4).mono hsub
  have hslow : AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      deriv (fun s => chargeTransform N K J (s, x.2.1, x.2.2) Z.1 Z.2) x.1)
      (Metric.ball 0 a ×ˢ Metric.ball 0 r) :=
    (analyticOnNhd_slowDeriv N K J x hx).mono hsub
  have hstate : AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      deriv (fun y => chargeTransform N K J (x.1, y, x.2.2) Z.1 Z.2) x.2.1)
      (Metric.ball 0 a ×ˢ Metric.ball 0 r) :=
    (analyticOnNhd_stateDeriv N K J x hx).mono hsub
  have hflow : AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      deriv (fun τ => chargeTransform N K J x (layerFlowFast S τ Z.1) Z.2) 0)
      (Metric.ball 0 a ×ˢ Metric.ball 0 r) :=
    (analyticOnNhd_flowTerm N K J x hx ha h3a).mono hsubr
  have hfieldsum : AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
      ∑ i ∈ Finset.range (K + 1),
        iteratedDeriv i (fun z => R.field ((x.1, z, x.2.2), Z.1))
            (x.2.1 + chargePureTransform N J x Z.1 Z.2) *
          chargeMixedTransform N K J x Z.1 Z.2 ^ i / (i.factorial : ℂ))
      (Metric.ball 0 a ×ˢ Metric.ball 0 r) := by
    refine Finset.analyticOnNhd_fun_sum (Finset.range (K + 1)) (fun i hi => ?_)
    exact ((hfield i).mul (hmixed.pow i)).div_const
  have hsnd : AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ => Z.2)
      (Metric.ball 0 a ×ˢ Metric.ball 0 r) := by
    simpa using (ContinuousLinearMap.snd ℂ (ComplexSpace (layerFastDimension S)) ℂ).analyticOnNhd
      (Metric.ball 0 a ×ˢ Metric.ball 0 r)
  have hAB := hfieldsum.sub hdrift
  have hABC := hAB.sub (hsnd.mul hslow)
  have hABCD := hABC.sub (hstate.mul hdrift)
  have hABCDE := hABCD.sub hflow
  refine hABCDE.congr ?_ ?_
  · exact Metric.isOpen_ball.prod Metric.isOpen_ball
  · intro Z hZ
    simp [layerTruncatedResidual]

/-- The Gevrey constants of the finitely many fixed-side requests retained at
charge budget `K`, summed with one, dominate every such constant. -/
private def truncatedGevreyBase {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) : ℝ :=
  1 + (∑ m ∈ truncatedChargeIndices S.left K,
      (N.constant true (LayerTailRequest.left m) + N.constant false (LayerTailRequest.left m))) +
    ∑ n ∈ truncatedChargeIndices S.right K,
      (N.constant true (LayerTailRequest.right n) + N.constant false (LayerTailRequest.right n))

private theorem truncatedGevreyBase_one_le {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) : 1 ≤ truncatedGevreyBase N K := by
  have hL : 0 ≤ ∑ m ∈ truncatedChargeIndices S.left K,
      (N.constant true (LayerTailRequest.left m) + N.constant false (LayerTailRequest.left m)) :=
    Finset.sum_nonneg fun m _ =>
      add_nonneg (N.constant_positive true _).le (N.constant_positive false _).le
  have hR : 0 ≤ ∑ n ∈ truncatedChargeIndices S.right K,
      (N.constant true (LayerTailRequest.right n) + N.constant false (LayerTailRequest.right n)) :=
    Finset.sum_nonneg fun n _ =>
      add_nonneg (N.constant_positive true _).le (N.constant_positive false _).le
  unfold truncatedGevreyBase
  linarith

private theorem constant_left_le_truncatedGevreyBase {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) (kind : Bool) {m : Fin S.left.count → ℕ}
    (hm : m ∈ truncatedChargeIndices S.left K) :
    N.constant kind (LayerTailRequest.left m) ≤ truncatedGevreyBase N K := by
  have hsingle : N.constant true (LayerTailRequest.left m) +
      N.constant false (LayerTailRequest.left m) ≤
      ∑ m' ∈ truncatedChargeIndices S.left K,
        (N.constant true (LayerTailRequest.left m') + N.constant false (LayerTailRequest.left m')) :=
    Finset.single_le_sum (f := fun m' => N.constant true (LayerTailRequest.left m') +
        N.constant false (LayerTailRequest.left m'))
      (fun m' _ => add_nonneg (N.constant_positive true _).le (N.constant_positive false _).le) hm
  have hR : 0 ≤ ∑ n ∈ truncatedChargeIndices S.right K,
      (N.constant true (LayerTailRequest.right n) + N.constant false (LayerTailRequest.right n)) :=
    Finset.sum_nonneg fun n _ =>
      add_nonneg (N.constant_positive true _).le (N.constant_positive false _).le
  have hk : N.constant kind (LayerTailRequest.left m) ≤
      N.constant true (LayerTailRequest.left m) + N.constant false (LayerTailRequest.left m) := by
    cases kind <;> linarith [N.constant_positive true (LayerTailRequest.left m),
      N.constant_positive false (LayerTailRequest.left m)]
  unfold truncatedGevreyBase
  linarith

private theorem constant_right_le_truncatedGevreyBase {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) (kind : Bool) {n : Fin S.right.count → ℕ}
    (hn : n ∈ truncatedChargeIndices S.right K) :
    N.constant kind (LayerTailRequest.right n) ≤ truncatedGevreyBase N K := by
  have hsingle : N.constant true (LayerTailRequest.right n) +
      N.constant false (LayerTailRequest.right n) ≤
      ∑ n' ∈ truncatedChargeIndices S.right K,
        (N.constant true (LayerTailRequest.right n') + N.constant false (LayerTailRequest.right n')) :=
    Finset.single_le_sum (f := fun n' => N.constant true (LayerTailRequest.right n') +
        N.constant false (LayerTailRequest.right n'))
      (fun n' _ => add_nonneg (N.constant_positive true _).le (N.constant_positive false _).le) hn
  have hL : 0 ≤ ∑ m ∈ truncatedChargeIndices S.left K,
      (N.constant true (LayerTailRequest.left m) + N.constant false (LayerTailRequest.left m)) :=
    Finset.sum_nonneg fun m _ =>
      add_nonneg (N.constant_positive true _).le (N.constant_positive false _).le
  have hk : N.constant kind (LayerTailRequest.right n) ≤
      N.constant true (LayerTailRequest.right n) + N.constant false (LayerTailRequest.right n) := by
    cases kind <;> linarith [N.constant_positive true (LayerTailRequest.right n),
      N.constant_positive false (LayerTailRequest.right n)]
  unfold truncatedGevreyBase
  linarith

/-- The uniform bound on a retained truncated sum at slow order `J`, in terms of the
finitely many fixed-side tails at charge budget `K` (the sum is over `j < J`, and
`‖h‖ ^ j * j! ≤ (2 δ) ^ j` on the inverse-clock scale). -/
private def truncatedBoundConst {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) : ℝ :=
  2 * (max 1 N.fastRadius) ^ K *
    (((truncatedChargeIndices S.left K).card + (truncatedChargeIndices S.right K).card : ℕ) : ℝ) *
    truncatedGevreyBase N K

set_option maxHeartbeats 0 in
/-- A retained truncated sum (over a subseries of the transform or the drift) is bounded
uniformly in the slow point, the fast arguments in the closed fast disk, the inverse clock
of size `1 / (J + 1)`, and the slow order. -/
private theorem truncated_selected_bound {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (kind : Bool) (K J : ℕ)
    (P : LayerFastIndex S → Prop) [DecidablePred P]
    (hP : ∀ μ, P μ → chargeRetained S K μ) (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ truncatedBox4 N) (E : ComplexSpace (layerFastDimension S))
    (hE : ‖E‖ ≤ N.fastRadius) {δ : ℝ} (hδ : 4 * δ * truncatedGevreyBase N K ≤ 1)
    (h : ℂ) (hh : ‖h‖ * ((J : ℝ) + 1) ≤ 2 * δ) :
    ‖∑ j ∈ Finset.range J, h ^ j * ∑' μ : LayerFastIndex S,
        if P μ then (if kind then N.transform j μ x else N.drift j μ x) *
          fastMonomial E μ else 0‖ ≤ truncatedBoundConst N K := by
  set C : ℝ := (max 1 N.fastRadius) ^ K with hCdef
  set Q : ℝ := truncatedGevreyBase N K with hQdef
  have hC : 0 ≤ C := by
    rw [hCdef]
    exact pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have hQ1 : 1 ≤ Q := truncatedGevreyBase_one_le N K
  have hQ0 : 0 ≤ Q := by linarith
  have hδ0' : 0 ≤ δ := by
    have := mul_nonneg (norm_nonneg h) (by positivity : (0 : ℝ) ≤ (J : ℝ) + 1)
    linarith
  let a (j : ℕ) (μ : LayerFastIndex S) : ℂ := if kind then N.transform j μ x else N.drift j μ x
  let vL (j : ℕ) : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ := fun p =>
    if truncatedSideCharge S.left p.1 ≤ K then
      C * (N.majorant kind (.left p.1) j p.2 * N.fastRadius ^ additiveFastDegree p.2)
    else 0
  let vRswap (j : ℕ) : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ) → ℝ := fun p =>
    if truncatedSideCharge S.right p.1 ≤ K then
      C * (N.majorant kind (.right p.1) j p.2 * N.fastRadius ^ additiveFastDegree p.2)
    else 0
  let vR (j : ℕ) : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ :=
    fun p => vRswap j (Equiv.prodComm _ _ p)
  let e := truncatedFastIndexEquiv S
  let u (j : ℕ) : LayerFastIndex S → ℝ := fun μ => vL j (e μ) + vR j (e μ)
  have hvLnonneg (j : ℕ) (p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ)) :
      0 ≤ vL j p := by
    dsimp [vL]
    split_ifs with hp
    · exact mul_nonneg hC (mul_nonneg
        (N.majorant_nonnegative kind (.left p.1) j p.2)
        (pow_nonneg N.fast_positive.le _))
    · exact le_rfl
  have hvRnonneg (j : ℕ) (p : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ)) :
      0 ≤ vRswap j p := by
    dsimp [vRswap]
    split_ifs with hp
    · exact mul_nonneg hC (mul_nonneg
        (N.majorant_nonnegative kind (.right p.1) j p.2)
        (pow_nonneg N.fast_positive.le _))
    · exact le_rfl
  have hvLrow (j : ℕ) (m : Fin S.left.count → ℕ) :
      Summable (fun n : Fin S.right.count → ℕ => vL j (m, n)) := by
    by_cases hm : truncatedSideCharge S.left m ≤ K
    · simpa [vL, hm, C, LayerTailRequest.dimension] using
        (N.summable kind (.left m) j).mul_left ((max 1 N.fastRadius) ^ K)
    · simp [vL, hm]
  have hvLouter (j : ℕ) : Summable (fun m : Fin S.left.count → ℕ => ∑' n, vL j (m, n)) := by
    apply summable_of_hasFiniteSupport
    refine (truncatedChargeIndices S.left K).finite_toSet.subset ?_
    intro m hm
    by_contra hmem
    have hlow : ¬ truncatedSideCharge S.left m ≤ K := by
      simpa [mem_truncatedChargeIndices] using hmem
    apply hm
    simp [vL, hlow]
  have hvLpair (j : ℕ) : Summable (vL j) :=
    (summable_prod_of_nonneg (hvLnonneg j)).2 ⟨hvLrow j, hvLouter j⟩
  have hvRrow (j : ℕ) (n : Fin S.right.count → ℕ) :
      Summable (fun m : Fin S.left.count → ℕ => vRswap j (n, m)) := by
    by_cases hn : truncatedSideCharge S.right n ≤ K
    · simpa [vRswap, hn, C, LayerTailRequest.dimension] using
        (N.summable kind (.right n) j).mul_left ((max 1 N.fastRadius) ^ K)
    · simp [vRswap, hn]
  have hvRouter (j : ℕ) : Summable (fun n : Fin S.right.count → ℕ => ∑' m, vRswap j (n, m)) := by
    apply summable_of_hasFiniteSupport
    refine (truncatedChargeIndices S.right K).finite_toSet.subset ?_
    intro n hn
    by_contra hmem
    have hlow : ¬ truncatedSideCharge S.right n ≤ K := by
      simpa [mem_truncatedChargeIndices] using hmem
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
  have htermBound (j : ℕ) (μ : LayerFastIndex S) :
      ‖if P μ then a j μ * fastMonomial E μ else 0‖ ≤ u j μ := by
    let m := truncatedLeftIndex μ
    let n := truncatedRightIndex μ
    have hdecomp : Fin.append m n = μ := by
      dsimp [m, n, truncatedLeftIndex, truncatedRightIndex]
      exact Fin.append_castAdd_natAdd
    let hnTail : Fin (LayerTailRequest.left m).dimension → ℕ := n
    let hmTail : Fin (LayerTailRequest.right n).dimension → ℕ := m
    have hdegree : additiveFastDegree μ = additiveFastDegree m + additiveFastDegree n := by
      calc
        additiveFastDegree μ = additiveFastDegree (Fin.append m n) :=
          congrArg additiveFastDegree hdecomp.symm
        _ = additiveFastDegree m + additiveFastDegree n :=
          truncatedFastDegree_append m n
    have hmon : ‖fastMonomial E μ‖ ≤ N.fastRadius ^ additiveFastDegree μ :=
      truncated_norm_fastMonomial_le E μ hE
    by_cases hp : P μ
    · have hret : chargeRetained S K μ := hP μ hp
      rcases (truncated_chargeRetained_iff K μ).1 hret with hl | hr
      · have hcoeff : ‖a j μ‖ ≤ N.majorant kind (.left m) j n := by
          simpa [a, LayerTailRequest.index, hnTail, hdecomp] using
            N.majorizes kind (.left m) j hnTail x hx
        have hfixed : N.fastRadius ^ additiveFastDegree m ≤ C :=
          truncated_fixed_side_power_le N.fast_positive
            ((truncatedDegree_le_sideCharge S.left m).trans hl)
        have hbase : ‖a j μ * fastMonomial E μ‖ ≤
            C * (N.majorant kind (.left m) j n * N.fastRadius ^ additiveFastDegree n) := by
          rw [norm_mul]
          calc
            ‖a j μ‖ * ‖fastMonomial E μ‖ ≤
                N.majorant kind (.left m) j n * ‖fastMonomial E μ‖ :=
              mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
            _ ≤ N.majorant kind (.left m) j n * N.fastRadius ^ additiveFastDegree μ :=
              mul_le_mul_of_nonneg_left hmon
                (N.majorant_nonnegative kind (.left m) j n)
            _ = (N.majorant kind (.left m) j n * N.fastRadius ^ additiveFastDegree m) *
                N.fastRadius ^ additiveFastDegree n := by
              rw [hdegree, pow_add]; ring
            _ ≤ (N.majorant kind (.left m) j n * C) *
                N.fastRadius ^ additiveFastDegree n :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfixed
                  (N.majorant_nonnegative kind (.left m) j n))
                (pow_nonneg N.fast_positive.le _)
            _ = C * (N.majorant kind (.left m) j n *
                N.fastRadius ^ additiveFastDegree n) := by ring
        have hLval : vL j (e μ) = C * (N.majorant kind (.left m) j n *
            N.fastRadius ^ additiveFastDegree n) := by
          change (if truncatedSideCharge S.left m ≤ K then
            C * (N.majorant kind (.left m) j n * N.fastRadius ^ additiveFastDegree n)
            else 0) = _
          rw [if_pos hl]
        have hRnonneg : 0 ≤ vR j (e μ) :=
          hvRnonneg j (Equiv.prodComm _ _ (e μ))
        change ‖if P μ then a j μ * fastMonomial E μ else 0‖ ≤ _
        rw [if_pos hp]
        calc
          ‖a j μ * fastMonomial E μ‖ ≤
              C * (N.majorant kind (.left m) j n *
                N.fastRadius ^ additiveFastDegree n) := hbase
          _ = vL j (e μ) := hLval.symm
          _ ≤ vL j (e μ) + vR j (e μ) := le_add_of_nonneg_right hRnonneg
      · have hcoeff : ‖a j μ‖ ≤ N.majorant kind (.right n) j m := by
          simpa [a, LayerTailRequest.index, hmTail, hdecomp] using
            N.majorizes kind (.right n) j hmTail x hx
        have hfixed : N.fastRadius ^ additiveFastDegree n ≤ C :=
          truncated_fixed_side_power_le N.fast_positive
            ((truncatedDegree_le_sideCharge S.right n).trans hr)
        have hbase : ‖a j μ * fastMonomial E μ‖ ≤
            C * (N.majorant kind (.right n) j m * N.fastRadius ^ additiveFastDegree m) := by
          rw [norm_mul]
          calc
            ‖a j μ‖ * ‖fastMonomial E μ‖ ≤
                N.majorant kind (.right n) j m * ‖fastMonomial E μ‖ :=
              mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
            _ ≤ N.majorant kind (.right n) j m * N.fastRadius ^ additiveFastDegree μ :=
              mul_le_mul_of_nonneg_left hmon
                (N.majorant_nonnegative kind (.right n) j m)
            _ = (N.majorant kind (.right n) j m * N.fastRadius ^ additiveFastDegree n) *
                N.fastRadius ^ additiveFastDegree m := by
              rw [hdegree, pow_add]; ring
            _ ≤ (N.majorant kind (.right n) j m * C) *
                N.fastRadius ^ additiveFastDegree m :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfixed
                  (N.majorant_nonnegative kind (.right n) j m))
                (pow_nonneg N.fast_positive.le _)
            _ = C * (N.majorant kind (.right n) j m *
                N.fastRadius ^ additiveFastDegree m) := by ring
        have hRval : vR j (e μ) = C * (N.majorant kind (.right n) j m *
            N.fastRadius ^ additiveFastDegree m) := by
          change (if truncatedSideCharge S.right n ≤ K then
            C * (N.majorant kind (.right n) j m * N.fastRadius ^ additiveFastDegree m)
            else 0) = _
          rw [if_pos hr]
        have hLnonneg : 0 ≤ vL j (e μ) := hvLnonneg j (e μ)
        change ‖if P μ then a j μ * fastMonomial E μ else 0‖ ≤ _
        rw [if_pos hp]
        calc
          ‖a j μ * fastMonomial E μ‖ ≤
              C * (N.majorant kind (.right n) j m *
                N.fastRadius ^ additiveFastDegree m) := hbase
          _ = vR j (e μ) := hRval.symm
          _ ≤ vL j (e μ) + vR j (e μ) := le_add_of_nonneg_left hLnonneg
    · change ‖if P μ then a j μ * fastMonomial E μ else 0‖ ≤ _
      rw [if_neg hp]
      simpa [u, vR] using add_nonneg (hvLnonneg j (e μ)) (hvRnonneg j (Equiv.prodComm _ _ (e μ)))
  -- Row bounds: each fixed side tail is controlled by its Gevrey constant.
  have hrowBoundL (j : ℕ) (m : Fin S.left.count → ℕ)
      (hm : m ∈ truncatedChargeIndices S.left K) :
      ∑' n, vL j (m, n) ≤ C * (Q ^ (j + 1) * (j.factorial : ℝ)) := by
    have hm' : truncatedSideCharge S.left m ≤ K := (mem_truncatedChargeIndices S.left K m).1 hm
    have hpow : N.constant kind (LayerTailRequest.left m) ^ (j + 1) ≤ Q ^ (j + 1) :=
      pow_le_pow_left₀ (N.constant_positive kind _).le
        (constant_left_le_truncatedGevreyBase N K kind hm) _
    calc ∑' n, vL j (m, n)
        = C * ∑' n : Fin S.right.count → ℕ,
            (N.majorant kind (LayerTailRequest.left m) j n * N.fastRadius ^ additiveFastDegree n) :=
          (tsum_congr fun n => if_pos hm').trans tsum_mul_left
      _ ≤ C * (N.constant kind (LayerTailRequest.left m) ^ (j + 1) * (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (N.gevrey kind (.left m) j) hC
      _ ≤ C * (Q ^ (j + 1) * (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) hC
  have hrowBoundR (j : ℕ) (n : Fin S.right.count → ℕ)
      (hn : n ∈ truncatedChargeIndices S.right K) :
      ∑' m, vRswap j (n, m) ≤ C * (Q ^ (j + 1) * (j.factorial : ℝ)) := by
    have hn' : truncatedSideCharge S.right n ≤ K := (mem_truncatedChargeIndices S.right K n).1 hn
    have hpow : N.constant kind (LayerTailRequest.right n) ^ (j + 1) ≤ Q ^ (j + 1) :=
      pow_le_pow_left₀ (N.constant_positive kind _).le
        (constant_right_le_truncatedGevreyBase N K kind hn) _
    calc ∑' m, vRswap j (n, m)
        = C * ∑' m : Fin S.left.count → ℕ,
            (N.majorant kind (LayerTailRequest.right n) j m * N.fastRadius ^ additiveFastDegree m) :=
          (tsum_congr fun m => if_pos hn').trans tsum_mul_left
      _ ≤ C * (N.constant kind (LayerTailRequest.right n) ^ (j + 1) * (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (N.gevrey kind (.right n) j) hC
      _ ≤ C * (Q ^ (j + 1) * (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) hC
  -- Column totals.
  have hLbound (j : ℕ) : ∑' p, vL j p ≤
      ((truncatedChargeIndices S.left K).card : ℝ) * (C * (Q ^ (j + 1) * (j.factorial : ℝ))) := by
    have hzero : ∀ m ∉ truncatedChargeIndices S.left K, ∑' n, vL j (m, n) = 0 := by
      intro m hm
      have hm' : ¬ truncatedSideCharge S.left m ≤ K := fun hle =>
        hm ((mem_truncatedChargeIndices S.left K m).2 hle)
      simp [vL, hm']
    rw [Summable.tsum_prod' (hvLpair j) (hvLrow j), tsum_eq_sum hzero]
    calc ∑ m ∈ truncatedChargeIndices S.left K, ∑' n, vL j (m, n)
        ≤ ∑ m ∈ truncatedChargeIndices S.left K, (C * (Q ^ (j + 1) * (j.factorial : ℝ))) :=
          Finset.sum_le_sum fun m hm => hrowBoundL j m hm
      _ = ((truncatedChargeIndices S.left K).card : ℝ) *
          (C * (Q ^ (j + 1) * (j.factorial : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hRbound (j : ℕ) : ∑' p, vR j p ≤
      ((truncatedChargeIndices S.right K).card : ℝ) * (C * (Q ^ (j + 1) * (j.factorial : ℝ))) := by
    have hzero : ∀ n ∉ truncatedChargeIndices S.right K, ∑' m, vRswap j (n, m) = 0 := by
      intro n hn
      have hn' : ¬ truncatedSideCharge S.right n ≤ K := fun hle =>
        hn ((mem_truncatedChargeIndices S.right K n).2 hle)
      simp [vRswap, hn']
    have hswap : ∑' p, vR j p = ∑' q, vRswap j q :=
      Equiv.tsum_eq (Equiv.prodComm _ _) (vRswap j)
    rw [hswap, Summable.tsum_prod' (hvRswap j) (hvRrow j), tsum_eq_sum hzero]
    calc ∑ n ∈ truncatedChargeIndices S.right K, ∑' m, vRswap j (n, m)
        ≤ ∑ n ∈ truncatedChargeIndices S.right K, (C * (Q ^ (j + 1) * (j.factorial : ℝ))) :=
          Finset.sum_le_sum fun n hn => hrowBoundR j n hn
      _ = ((truncatedChargeIndices S.right K).card : ℝ) *
          (C * (Q ^ (j + 1) * (j.factorial : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Total mass of the dominating family at slow order `j`.
  have htotal (j : ℕ) : ∑' μ, u j μ ≤
      (((truncatedChargeIndices S.left K).card : ℝ) +
        ((truncatedChargeIndices S.right K).card : ℝ)) * (C * (Q ^ (j + 1) * (j.factorial : ℝ))) := by
    have hsplit : ∑' μ, u j μ = ∑' p, vL j p + ∑' p, vR j p := by
      have h1 : ∑' μ, u j μ = ∑' p, (vL j p + vR j p) :=
        Equiv.tsum_eq e (fun p => vL j p + vR j p)
      rw [h1, Summable.tsum_add (hvLpair j) (hvR j)]
    rw [hsplit]
    linarith [hLbound j, hRbound j,
      show (((truncatedChargeIndices S.left K).card : ℝ) +
        ((truncatedChargeIndices S.right K).card : ℝ)) * (C * (Q ^ (j + 1) * (j.factorial : ℝ))) =
        ((truncatedChargeIndices S.left K).card : ℝ) * (C * (Q ^ (j + 1) * (j.factorial : ℝ))) +
        ((truncatedChargeIndices S.right K).card : ℝ) * (C * (Q ^ (j + 1) * (j.factorial : ℝ))) by ring]
  -- Each slow order: the retained sum is bounded by its dominating family.
  have hslow (j : ℕ) : ‖∑' μ : LayerFastIndex S, if P μ then a j μ * fastMonomial E μ else 0‖ ≤
      (((truncatedChargeIndices S.left K).card : ℝ) +
        ((truncatedChargeIndices S.right K).card : ℝ)) * (C * (Q ^ (j + 1) * (j.factorial : ℝ))) := by
    have hnorm : Summable fun μ => ‖if P μ then a j μ * fastMonomial E μ else 0‖ :=
      Summable.of_nonneg_of_le (fun μ => norm_nonneg _) (fun μ => htermBound j μ) (hu j)
    calc ‖∑' μ : LayerFastIndex S, if P μ then a j μ * fastMonomial E μ else 0‖
        ≤ ∑' μ : LayerFastIndex S, ‖if P μ then a j μ * fastMonomial E μ else 0‖ :=
          norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' μ, u j μ := Summable.tsum_le_tsum (fun μ => htermBound j μ) hnorm (hu j)
      _ ≤ _ := htotal j
  -- Summation in the slow order, using `j! ≤ (J + 1) ^ j` on the scale `1 / (J + 1)`.
  have hfac (j : ℕ) (hj : j ∈ Finset.range J) : ‖h‖ ^ j * (j.factorial : ℝ) ≤ (2 * δ) ^ j := by
    have hjJ : j ≤ J := (Finset.mem_range.1 hj).le
    have hfact : (j.factorial : ℝ) ≤ ((J : ℝ) + 1) ^ j := by
      have hn : j.factorial ≤ (J + 1) ^ j :=
        (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left (by omega) j)
      exact_mod_cast hn
    calc ‖h‖ ^ j * (j.factorial : ℝ) ≤ ‖h‖ ^ j * ((J : ℝ) + 1) ^ j :=
          mul_le_mul_of_nonneg_left hfact (pow_nonneg (norm_nonneg _) _)
      _ = (‖h‖ * ((J : ℝ) + 1)) ^ j := by rw [mul_pow]
      _ ≤ (2 * δ) ^ j :=
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (by positivity)) hh j
  have hgeom (j : ℕ) (hj : j ∈ Finset.range J) :
      ‖h ^ j * ∑' μ : LayerFastIndex S, if P μ then a j μ * fastMonomial E μ else 0‖ ≤
        ((((truncatedChargeIndices S.left K).card : ℝ) +
          ((truncatedChargeIndices S.right K).card : ℝ)) * C * Q) * (1 / 2) ^ j := by
    rw [norm_mul, norm_pow]
    calc ‖h‖ ^ j * ‖∑' μ : LayerFastIndex S, if P μ then a j μ * fastMonomial E μ else 0‖
        ≤ ‖h‖ ^ j * ((((truncatedChargeIndices S.left K).card : ℝ) +
          ((truncatedChargeIndices S.right K).card : ℝ)) * (C * (Q ^ (j + 1) * (j.factorial : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hslow j) (pow_nonneg (norm_nonneg _) _)
      _ = ((((truncatedChargeIndices S.left K).card : ℝ) +
          ((truncatedChargeIndices S.right K).card : ℝ)) * C * Q) *
          (Q ^ j * (‖h‖ ^ j * (j.factorial : ℝ))) := by ring
      _ ≤ ((((truncatedChargeIndices S.left K).card : ℝ) +
          ((truncatedChargeIndices S.right K).card : ℝ)) * C * Q) * (1 / 2) ^ j := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg
            (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC) hQ0)
          calc Q ^ j * (‖h‖ ^ j * (j.factorial : ℝ)) ≤ Q ^ j * (2 * δ) ^ j :=
                mul_le_mul_of_nonneg_left (hfac j hj) (pow_nonneg hQ0 j)
            _ = (2 * δ * Q) ^ j := by rw [← mul_pow]; congr 1; ring
            _ ≤ (1 / 2) ^ j :=
                pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) hδ0') hQ0) (by linarith) j
  calc ‖∑ j ∈ Finset.range J, h ^ j * ∑' μ : LayerFastIndex S,
        if P μ then (if kind then N.transform j μ x else N.drift j μ x) * fastMonomial E μ else 0‖
      ≤ ∑ j ∈ Finset.range J, ‖h ^ j * ∑' μ : LayerFastIndex S,
        if P μ then a j μ * fastMonomial E μ else 0‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range J, ((((truncatedChargeIndices S.left K).card : ℝ) +
          ((truncatedChargeIndices S.right K).card : ℝ)) * C * Q) * (1 / 2) ^ j :=
          Finset.sum_le_sum fun j hj => hgeom j hj
    _ = ((((truncatedChargeIndices S.left K).card : ℝ) +
          ((truncatedChargeIndices S.right K).card : ℝ)) * C * Q) *
          ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ ((((truncatedChargeIndices S.left K).card : ℝ) +
          ((truncatedChargeIndices S.right K).card : ℝ)) * C * Q) * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le J)
            (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC) hQ0)
    _ = truncatedBoundConst N K := by
          unfold truncatedBoundConst
          rw [hCdef, hQdef, Nat.cast_add]
          ring

/-- Cauchy's estimate for the derivative of a function analytic near a closed disc. -/
private theorem truncated_norm_deriv_le {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) {z : ℂ} {R M : ℝ} (hR : 0 < R)
    (hball : Metric.closedBall z R ⊆ U) (hM : ∀ w ∈ Metric.closedBall z R, ‖f w‖ ≤ M) :
    ‖deriv f z‖ ≤ M / R := by
  have hd : DiffContOnCl ℂ f (Metric.ball z R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hR.ne']
    exact fun w hw => (hf w (hball hw)).differentiableAt.differentiableWithinAt
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd
    (fun w hw => hM w (Metric.sphere_subset_closedBall hw))

/-- Cauchy's estimate for the iterated derivatives of a function analytic near a closed disc. -/
private theorem truncated_norm_iteratedDeriv_le {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) {z : ℂ} {R M : ℝ} (hR : 0 < R)
    (hball : Metric.closedBall z R ⊆ U) (hM : ∀ w ∈ Metric.closedBall z R, ‖f w‖ ≤ M)
    (k : ℕ) : ‖iteratedDeriv k f z‖ ≤ k.factorial * M / R ^ k := by
  have hd : DiffContOnCl ℂ f (Metric.ball z R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hR.ne']
    exact fun w hw => (hf w (hball hw)).differentiableAt.differentiableWithinAt
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hd
    (fun w hw => hM w (Metric.sphere_subset_closedBall hw))

/-- The truncated transform is holomorphic along a holomorphic curve in the slow point, the
fast arguments and the inverse clock, as long as the curve stays in the normalization box and
the fast disk. -/
private theorem analyticOnNhd_chargeTransform_comp {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) {V : Set ℂ}
    {Ψ : ℂ → OneRatePoint S.ordinaryDimension × ComplexSpace (layerFastDimension S) × ℂ}
    (hΨ : AnalyticOnNhd ℂ Ψ V)
    (hmap : ∀ w ∈ V, (Ψ w).1 ∈ truncatedBox4 N ∧ ‖(Ψ w).2.1‖ < N.fastRadius) :
    AnalyticOnNhd ℂ (fun w => chargeTransform N K J (Ψ w).1 (Ψ w).2.1 (Ψ w).2.2) V :=
  (analyticOnNhd_chargeTransform N K J).comp hΨ (fun w hw =>
    ⟨(hmap w hw).1, mem_ball_zero_iff.mpr (hmap w hw).2, Set.mem_univ _⟩)

/-- The three retained sums, at a point of the normalization box and a fast argument in the
fast disk, are bounded by the uniform constant. -/
private theorem chargeTransform_norm_le {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) {δ : ℝ}
    (hδ : 4 * δ * truncatedGevreyBase N K ≤ 1) (J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox4 N)
    (E : ComplexSpace (layerFastDimension S)) (hE : ‖E‖ ≤ N.fastRadius)
    (h : ℂ) (hh : ‖h‖ * ((J : ℝ) + 1) ≤ 2 * δ) :
    ‖chargeTransform N K J x E h‖ ≤ truncatedBoundConst N K := by
  have := truncated_selected_bound N true K J (fun μ => chargeRetained S K μ)
    (fun μ hμ => hμ) x hx E hE hδ h hh
  simpa [chargeTransform] using this

private theorem chargeMixedTransform_norm_le {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) {δ : ℝ}
    (hδ : 4 * δ * truncatedGevreyBase N K ≤ 1) (J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox4 N)
    (E : ComplexSpace (layerFastDimension S)) (hE : ‖E‖ ≤ N.fastRadius)
    (h : ℂ) (hh : ‖h‖ * ((J : ℝ) + 1) ≤ 2 * δ) :
    ‖chargeMixedTransform N K J x E h‖ ≤ truncatedBoundConst N K := by
  have := truncated_selected_bound N true K J (fun μ => chargeRetained S K μ ∧ ¬ chargePure S μ)
    (fun μ hμ => hμ.1) x hx E hE hδ h hh
  simpa [chargeMixedTransform] using this

private theorem chargeFullDrift_norm_le {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) {δ : ℝ}
    (hδ : 4 * δ * truncatedGevreyBase N K ≤ 1) (J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox4 N)
    (E : ComplexSpace (layerFastDimension S)) (hE : ‖E‖ ≤ N.fastRadius)
    (h : ℂ) (hh : ‖h‖ * ((J : ℝ) + 1) ≤ 2 * δ) :
    ‖chargeFullDrift N K J x E h‖ ≤ truncatedBoundConst N K := by
  have := truncated_selected_bound N false K J
    (fun μ => chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ)
    (fun μ hμ => hμ.1) x hx E hE hδ h hh
  simpa [chargeFullDrift] using this

/-- Positive weight bound for the layer flow: every weight is at most `W`. -/
private theorem exists_flow_weight (S : LayerSpec) :
    ∃ W : ℝ, 0 < W ∧ (∀ i, (S.left.weight i : ℝ) ≤ W) ∧ (∀ i, (S.right.weight i : ℝ) ≤ W) := by
  have h1 : 0 ≤ ∑ i : Fin S.left.count, (S.left.weight i : ℝ) :=
    Finset.sum_nonneg (fun i _ => by positivity)
  have h2 : 0 ≤ ∑ i : Fin S.right.count, (S.right.weight i : ℝ) :=
    Finset.sum_nonneg (fun i _ => by positivity)
  refine ⟨(∑ i : Fin S.left.count, (S.left.weight i : ℝ)) +
    (∑ i : Fin S.right.count, (S.right.weight i : ℝ)) + 1, by linarith, fun i => ?_, fun i => ?_⟩
  · have : (S.left.weight i : ℝ) ≤ ∑ j : Fin S.left.count, (S.left.weight j : ℝ) :=
      Finset.single_le_sum (f := fun j : Fin S.left.count => (S.left.weight j : ℝ))
        (fun j _ => by positivity) (Finset.mem_univ i)
    linarith
  · have : (S.right.weight i : ℝ) ≤ ∑ j : Fin S.right.count, (S.right.weight j : ℝ) :=
      Finset.single_le_sum (f := fun j : Fin S.right.count => (S.right.weight j : ℝ))
        (fun j _ => by positivity) (Finset.mem_univ i)
    linarith

private theorem truncatedBoundConst_nonneg {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) : 0 ≤ truncatedBoundConst N K := by
  unfold truncatedBoundConst
  have hQ := truncatedGevreyBase_one_le N K
  have hC : (0 : ℝ) ≤ (max 1 N.fastRadius) ^ K := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have hcard : (0 : ℝ) ≤ (((truncatedChargeIndices S.left K).card +
      (truncatedChargeIndices S.right K).card : ℕ) : ℝ) := Nat.cast_nonneg _
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hcard) (by linarith)

/-- The slow derivative of the retained transform at the slow point, by Cauchy's estimate on
the disc of radius `N.timeRadius` inside the time room of the normalization box. -/
private theorem slowDeriv_norm_le {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) {δ : ℝ}
    (hδ : 4 * δ * truncatedGevreyBase N K ≤ 1)
    (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox2 N)
    (E : ComplexSpace (layerFastDimension S)) (hE : ‖E‖ < N.fastRadius)
    (h : ℂ) (hh : ‖h‖ * ((J : ℝ) + 1) ≤ 2 * δ) :
    ‖deriv (fun s => chargeTransform N K J (s, x.2.1, x.2.2) E h) x.1‖ ≤
      truncatedBoundConst N K / N.timeRadius := by
  obtain ⟨⟨t0, ht0, hxt⟩, hy, hη⟩ := hx
  have htR := N.time_positive
  have hΨ : AnalyticOnNhd ℂ (fun s : ℂ => ((s, x.2.1, x.2.2), E, h))
      (Metric.ball x.1 (2 * N.timeRadius)) :=
    (analyticOnNhd_id.prod (analyticOnNhd_const (v := (x.2.1, x.2.2)))).prod
      (analyticOnNhd_const (v := (E, h)))
  have hbox : ∀ s : ℂ, ‖s - x.1‖ < 2 * N.timeRadius → (s, x.2.1, x.2.2) ∈ truncatedBox4 N := by
    intro s hs
    have htri : ‖s - (t0 : ℂ)‖ ≤ ‖s - x.1‖ + ‖x.1 - (t0 : ℂ)‖ := by
      rw [← sub_add_sub_cancel s x.1 (t0 : ℂ)]
      exact norm_add_le _ _
    refine ⟨⟨t0, ht0, ?_⟩, ?_, ?_⟩
    · show ‖s - (t0 : ℂ)‖ < 4 * N.timeRadius
      linarith
    · show ‖x.2.1 - (S.base.stateCenter : ℂ)‖ < 4 * N.stateRadius
      linarith [N.state_positive]
    · show ‖x.2.2 - complexify S.base.parameterCenter‖ < 4 * N.parameterRadius
      linarith [N.parameter_positive]
  have hf : AnalyticOnNhd ℂ (fun s : ℂ => chargeTransform N K J (s, x.2.1, x.2.2) E h)
      (Metric.ball x.1 (2 * N.timeRadius)) :=
    analyticOnNhd_chargeTransform_comp N K J hΨ (fun w hw =>
      ⟨hbox w (mem_ball_iff_norm.mp hw), hE⟩)
  have hball : Metric.closedBall x.1 N.timeRadius ⊆ Metric.ball x.1 (2 * N.timeRadius) :=
    Metric.closedBall_subset_ball (by linarith)
  have hM : ∀ w ∈ Metric.closedBall x.1 N.timeRadius,
      ‖chargeTransform N K J (w, x.2.1, x.2.2) E h‖ ≤ truncatedBoundConst N K := by
    intro w hw
    have hw' : ‖w - x.1‖ ≤ N.timeRadius := by simpa [dist_eq_norm] using hw
    exact chargeTransform_norm_le N K hδ J (w, x.2.1, x.2.2) (hbox w (by linarith)) E hE.le h hh
  exact truncated_norm_deriv_le hf htR hball hM

/-- The state derivative of the retained transform at the state point, by Cauchy's estimate on
the disc of radius `N.stateRadius` inside the state room of the normalization box. -/
private theorem stateDeriv_norm_le {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) {δ : ℝ}
    (hδ : 4 * δ * truncatedGevreyBase N K ≤ 1)
    (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox2 N)
    (E : ComplexSpace (layerFastDimension S)) (hE : ‖E‖ < N.fastRadius)
    (h : ℂ) (hh : ‖h‖ * ((J : ℝ) + 1) ≤ 2 * δ) :
    ‖deriv (fun y => chargeTransform N K J (x.1, y, x.2.2) E h) x.2.1‖ ≤
      truncatedBoundConst N K / N.stateRadius := by
  obtain ⟨⟨t0, ht0, hxt⟩, hy, hη⟩ := hx
  have hsR := N.state_positive
  have hΨ : AnalyticOnNhd ℂ (fun y : ℂ => ((x.1, y, x.2.2), E, h))
      (Metric.ball x.2.1 (2 * N.stateRadius)) :=
    ((analyticOnNhd_const (v := x.1)).prod
      (analyticOnNhd_id.prod (analyticOnNhd_const (v := x.2.2)))).prod
      (analyticOnNhd_const (v := (E, h)))
  have hbox : ∀ y : ℂ, ‖y - x.2.1‖ < 2 * N.stateRadius → (x.1, y, x.2.2) ∈ truncatedBox4 N := by
    intro y hy'
    have htri : ‖y - (S.base.stateCenter : ℂ)‖ ≤
        ‖y - x.2.1‖ + ‖x.2.1 - (S.base.stateCenter : ℂ)‖ := by
      rw [← sub_add_sub_cancel y x.2.1 (S.base.stateCenter : ℂ)]
      exact norm_add_le _ _
    refine ⟨⟨t0, ht0, ?_⟩, ?_, ?_⟩
    · show ‖x.1 - (t0 : ℂ)‖ < 4 * N.timeRadius
      linarith [N.time_positive]
    · show ‖y - (S.base.stateCenter : ℂ)‖ < 4 * N.stateRadius
      linarith
    · show ‖x.2.2 - complexify S.base.parameterCenter‖ < 4 * N.parameterRadius
      linarith [N.parameter_positive]
  have hf : AnalyticOnNhd ℂ (fun y : ℂ => chargeTransform N K J (x.1, y, x.2.2) E h)
      (Metric.ball x.2.1 (2 * N.stateRadius)) :=
    analyticOnNhd_chargeTransform_comp N K J hΨ (fun w hw =>
      ⟨hbox w (mem_ball_iff_norm.mp hw), hE⟩)
  have hball : Metric.closedBall x.2.1 N.stateRadius ⊆
      Metric.ball x.2.1 (2 * N.stateRadius) :=
    Metric.closedBall_subset_ball (by linarith)
  have hM : ∀ w ∈ Metric.closedBall x.2.1 N.stateRadius,
      ‖chargeTransform N K J (x.1, w, x.2.2) E h‖ ≤ truncatedBoundConst N K := by
    intro w hw
    have hw' : ‖w - x.2.1‖ ≤ N.stateRadius := by simpa [dist_eq_norm] using hw
    exact chargeTransform_norm_le N K hδ J (x.1, w, x.2.2) (hbox w (by linarith)) E hE.le h hh
  exact truncated_norm_deriv_le hf hsR hball hM

/-- The layer-flow derivative of the retained transform at zero, by Cauchy's estimate on the
disc of radius `1 / (2 W)` inside the disc of radius `1 / W`, where the flow keeps the fast
arguments in the fast disk. -/
private theorem flowDeriv_norm_le {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) {δ W : ℝ}
    (hδ : 4 * δ * truncatedGevreyBase N K ≤ 1) (hWpos : 0 < W)
    (hleft : ∀ i, (S.left.weight i : ℝ) ≤ W) (hright : ∀ i, (S.right.weight i : ℝ) ≤ W)
    (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox2 N)
    (E : ComplexSpace (layerFastDimension S)) (h3 : 3 * ‖E‖ < N.fastRadius)
    (h : ℂ) (hh : ‖h‖ * ((J : ℝ) + 1) ≤ 2 * δ) :
    ‖deriv (fun τ => chargeTransform N K J x (layerFlowFast S τ E) h) 0‖ ≤
      truncatedBoundConst N K / (1 / (2 * W)) := by
  have hx4 := truncatedBox2_subset_box4 N hx
  have hflowτ : AnalyticOnNhd ℂ (fun τ : ℂ => layerFlowFast S τ E) (Metric.ball 0 (1 / W)) :=
    (analyticOnNhd_layerFlowFast (S := S)).comp
      (analyticOnNhd_id.prod (analyticOnNhd_const (v := E))) (fun τ _ => Set.mem_univ _)
  have hΨ : AnalyticOnNhd ℂ (fun τ : ℂ => (x, layerFlowFast S τ E, h))
      (Metric.ball 0 (1 / W)) :=
    (analyticOnNhd_const (v := x)).prod (hflowτ.prod (analyticOnNhd_const (v := h)))
  have hWτ : ∀ τ ∈ Metric.ball (0 : ℂ) (1 / W), W * ‖τ‖ ≤ 1 := by
    intro τ hτ
    have hτ' : ‖τ‖ < 1 / W := by simpa using hτ
    have hW0 : W ≠ 0 := hWpos.ne'
    have h1 : ‖τ‖ * W < 1 := (lt_div_iff₀ hWpos).mp hτ'
    linarith [mul_comm W ‖τ‖]
  have hf : AnalyticOnNhd ℂ (fun τ : ℂ => chargeTransform N K J x (layerFlowFast S τ E) h)
      (Metric.ball 0 (1 / W)) :=
    analyticOnNhd_chargeTransform_comp N K J hΨ (fun τ hτ =>
      ⟨hx4, lt_of_le_of_lt (norm_layerFlowFast_le τ E hleft hright (hWτ τ hτ)) h3⟩)
  have hball : Metric.closedBall (0 : ℂ) (1 / (2 * W)) ⊆ Metric.ball 0 (1 / W) :=
    Metric.closedBall_subset_ball (one_div_lt_one_div_of_lt hWpos (by linarith))
  have hM : ∀ τ ∈ Metric.closedBall (0 : ℂ) (1 / (2 * W)),
      ‖chargeTransform N K J x (layerFlowFast S τ E) h‖ ≤ truncatedBoundConst N K := by
    intro τ hτ
    have hτ' : ‖τ‖ ≤ 1 / (2 * W) := by simpa using hτ
    have hW0 : W ≠ 0 := hWpos.ne'
    have hWτ' : W * ‖τ‖ ≤ 1 := by
      have h1 : W * ‖τ‖ ≤ W * (1 / (2 * W)) := mul_le_mul_of_nonneg_left hτ' hWpos.le
      have h2 : W * (1 / (2 * W)) = 1 / 2 := by field_simp
      linarith
    have hflow : ‖layerFlowFast S τ E‖ ≤ N.fastRadius :=
      le_of_lt (lt_of_le_of_lt (norm_layerFlowFast_le τ E hleft hright hWτ') h3)
    exact chargeTransform_norm_le N K hδ J x hx4 (layerFlowFast S τ E) hflow h hh
  exact truncated_norm_deriv_le hf (one_div_pos.mpr (by linarith)) hball hM

/-- The field term of the truncated residual, by Cauchy's estimates for the iterated state
derivatives of the rectified field on the state disc of radius `N.stateRadius` about the
purely transformed state. -/
private theorem field_sum_norm_le {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) {δ : ℝ}
    (hδ : 4 * δ * truncatedGevreyBase N K ≤ 1)
    (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox2 N)
    (E : ComplexSpace (layerFastDimension S)) (hE : ‖E‖ < N.fastRadius) (h : ℂ)
    (hh : ‖h‖ * ((J : ℝ) + 1) ≤ 2 * δ)
    (hP : ‖chargePureTransform N J x E h‖ ≤ N.stateRadius / 16) :
    ‖∑ i ∈ Finset.range (K + 1), iteratedDeriv i (fun z => R.field ((x.1, z, x.2.2), E))
        (x.2.1 + chargePureTransform N J x E h) *
          chargeMixedTransform N K J x E h ^ i / (i.factorial : ℂ)‖ ≤
      R.bound * ∑ i ∈ Finset.range (K + 1), (truncatedBoundConst N K / N.stateRadius) ^ i := by
  have hx4 := truncatedBox2_subset_box4 N hx
  have hA := chargeMixedTransform_norm_le N K hδ J x hx4 E hE.le h hh
  have hA0 := truncatedBoundConst_nonneg N K
  have hsR := N.state_positive
  have hEF : ‖E‖ < R.fastRadius := lt_trans hE (by linarith [N.fast_inside, N.fast_positive])
  obtain ⟨⟨t0, ht0, hxt⟩, hy, hη⟩ := hx
  have hΦ : AnalyticOnNhd ℂ (fun z : ℂ => ((x.1, z, x.2.2), E))
      (Metric.ball (S.base.stateCenter : ℂ) R.stateRadius) :=
    ((analyticOnNhd_const (v := x.1)).prod
      (analyticOnNhd_id.prod (analyticOnNhd_const (v := x.2.2)))).prod
      (analyticOnNhd_const (v := E))
  have hmapΦ : Set.MapsTo (fun z : ℂ => ((x.1, z, x.2.2), E))
      (Metric.ball (S.base.stateCenter : ℂ) R.stateRadius)
      {y | y.1 ∈ oneRateBox S.base.stateCenter S.base.parameterCenter R.timeRadius
        R.stateRadius R.parameterRadius ∧ ‖y.2‖ < R.fastRadius} := by
    intro z hz
    have hz' : ‖z - (S.base.stateCenter : ℂ)‖ < R.stateRadius := mem_ball_iff_norm.mp hz
    refine ⟨⟨⟨t0, ht0, ?_⟩, ?_, ?_⟩, hEF⟩
    · show ‖x.1 - (t0 : ℂ)‖ < R.timeRadius
      linarith [N.time_inside, N.time_positive]
    · exact hz'
    · show ‖x.2.2 - complexify S.base.parameterCenter‖ < R.parameterRadius
      linarith [N.parameter_inside, N.parameter_positive]
  have hfield : AnalyticOnNhd ℂ (fun z : ℂ => R.field ((x.1, z, x.2.2), E))
      (Metric.ball (S.base.stateCenter : ℂ) R.stateRadius) :=
    R.field_analytic.comp hΦ hmapΦ
  set z0 : ℂ := x.2.1 + chargePureTransform N J x E h with hz0
  have hball : Metric.closedBall z0 N.stateRadius ⊆
      Metric.ball (S.base.stateCenter : ℂ) R.stateRadius := by
    intro w hw
    have hw' : ‖w - z0‖ ≤ N.stateRadius := by simpa [dist_eq_norm] using hw
    rw [mem_ball_iff_norm]
    have htri : ‖w - (S.base.stateCenter : ℂ)‖ ≤
        ‖w - z0‖ + ‖z0 - (S.base.stateCenter : ℂ)‖ := by
      rw [← sub_add_sub_cancel w z0 (S.base.stateCenter : ℂ)]
      exact norm_add_le _ _
    have htri2 : ‖z0 - (S.base.stateCenter : ℂ)‖ ≤
        ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + ‖chargePureTransform N J x E h‖ := by
      have e : z0 - (S.base.stateCenter : ℂ) =
          (x.2.1 - (S.base.stateCenter : ℂ)) + chargePureTransform N J x E h := by
        rw [hz0]; ring
      rw [e]
      exact norm_add_le _ _
    linarith [N.state_inside, N.state_positive]
  have hbd : ∀ w ∈ Metric.closedBall z0 N.stateRadius,
      ‖R.field ((x.1, w, x.2.2), E)‖ ≤ R.bound := by
    intro w hw
    exact R.bounded (x.1, w, x.2.2) E (hmapΦ (hball hw)).1 (hmapΦ (hball hw)).2
  have hterm (i : ℕ) : ‖iteratedDeriv i (fun z => R.field ((x.1, z, x.2.2), E)) z0 *
      chargeMixedTransform N K J x E h ^ i / (i.factorial : ℂ)‖ ≤
        R.bound * (truncatedBoundConst N K / N.stateRadius) ^ i := by
    have hc := truncated_norm_iteratedDeriv_le hfield hsR hball hbd i
    have hfac : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
    have hs0 : N.stateRadius ≠ 0 := hsR.ne'
    have hfac0 : (i.factorial : ℝ) ≠ 0 := hfac.ne'
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    calc ‖iteratedDeriv i (fun z => R.field ((x.1, z, x.2.2), E)) z0‖ *
          ‖chargeMixedTransform N K J x E h‖ ^ i / (i.factorial : ℝ)
        ≤ ((i.factorial : ℝ) * R.bound / N.stateRadius ^ i) * truncatedBoundConst N K ^ i /
            (i.factorial : ℝ) := by
          apply div_le_div_of_nonneg_right _ hfac.le
          exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) hA i)
            (pow_nonneg (norm_nonneg _) _)
            (div_nonneg (mul_nonneg (Nat.cast_nonneg _) R.bound_positive.le)
              (pow_nonneg hsR.le _))
      _ = R.bound * (truncatedBoundConst N K / N.stateRadius) ^ i := by
          have e1 : ((i.factorial : ℝ) * R.bound / N.stateRadius ^ i) *
              truncatedBoundConst N K ^ i =
                (i.factorial : ℝ) * (R.bound * truncatedBoundConst N K ^ i / N.stateRadius ^ i) := by
            ring
          rw [e1, mul_div_cancel_left₀ _ hfac0]
          ring
  refine (norm_sum_le _ _).trans (le_of_le_of_eq (Finset.sum_le_sum fun i _ => hterm i) ?_)
  rw [Finset.mul_sum]

/-- The truncated residual is bounded uniformly in the slow order, the slow point of the
doubled box, the fast arguments in the fast disk and the inverse clock of size `1 / (J + 1)`:
the five summands of the residual are bounded separately. -/
private theorem layerTruncatedResidual_norm_le {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) {δ W : ℝ} (hδ0 : 0 < δ)
    (hδ : 4 * δ * truncatedGevreyBase N K ≤ 1) (hWpos : 0 < W)
    (hleft : ∀ i, (S.left.weight i : ℝ) ≤ W) (hright : ∀ i, (S.right.weight i : ℝ) ≤ W)
    (J : ℕ) (x : OneRatePoint S.ordinaryDimension) (hx : x ∈ truncatedBox2 N)
    (E : ComplexSpace (layerFastDimension S)) (h : ℂ) (hE : ‖E‖ < N.fastRadius)
    (h3 : 3 * ‖E‖ < N.fastRadius) (hh : ‖h‖ * ((J : ℝ) + 1) ≤ 2 * δ)
    (hP : ‖chargePureTransform N J x E h‖ ≤ N.stateRadius / 16) :
    ‖layerTruncatedResidual N K J x E h‖ ≤
      R.bound * (∑ i ∈ Finset.range (K + 1), (truncatedBoundConst N K / N.stateRadius) ^ i) +
        truncatedBoundConst N K + 2 * δ * (truncatedBoundConst N K / N.timeRadius) +
        truncatedBoundConst N K / N.stateRadius * truncatedBoundConst N K +
        truncatedBoundConst N K / (1 / (2 * W)) := by
  have hx4 := truncatedBox2_subset_box4 N hx
  have hA0 := truncatedBoundConst_nonneg N K
  have hsR := N.state_positive
  have htR := N.time_positive
  have hS1 := field_sum_norm_le N K J hδ x hx E hE h hh hP
  have hF2 := chargeFullDrift_norm_le N K hδ J x hx4 E hE.le h hh
  have hD1 := slowDeriv_norm_le N K J hδ x hx E hE h hh
  have hD2 := stateDeriv_norm_le N K J hδ x hx E hE h hh
  have hD3 := flowDeriv_norm_le N K J hδ hWpos hleft hright x hx E h3 h hh
  have hh2 : ‖h‖ ≤ 2 * δ := by
    have hJ : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
    have := le_mul_of_one_le_right (norm_nonneg h) hJ
    linarith
  unfold layerTruncatedResidual
  set S1 := ∑ i ∈ Finset.range (K + 1), iteratedDeriv i (fun z => R.field ((x.1, z, x.2.2), E))
    (x.2.1 + chargePureTransform N J x E h) * chargeMixedTransform N K J x E h ^ i /
      (i.factorial : ℂ) with hS1def
  set F2 := chargeFullDrift N K J x E h with hF2def
  set D1 := deriv (fun s => chargeTransform N K J (s, x.2.1, x.2.2) E h) x.1 with hD1def
  set D2 := deriv (fun y => chargeTransform N K J (x.1, y, x.2.2) E h) x.2.1 with hD2def
  set D3 := deriv (fun τ => chargeTransform N K J x (layerFlowFast S τ E) h) 0 with hD3def
  have e1 := norm_sub_le (S1 - F2 - h * D1 - D2 * F2) D3
  have e2 := norm_sub_le (S1 - F2 - h * D1) (D2 * F2)
  have e3 := norm_sub_le (S1 - F2) (h * D1)
  have e4 := norm_sub_le S1 F2
  have m1 : ‖h * D1‖ ≤ 2 * δ * (truncatedBoundConst N K / N.timeRadius) := by
    rw [norm_mul]
    exact mul_le_mul hh2 hD1 (norm_nonneg _) (by linarith)
  have m2 : ‖D2 * F2‖ ≤ truncatedBoundConst N K / N.stateRadius * truncatedBoundConst N K := by
    rw [norm_mul]
    exact mul_le_mul hD2 hF2 (norm_nonneg _) (div_nonneg hA0 hsR.le)
  linarith

/-- For inverse clocks of size proportional to the inverse slow order, the truncated residual is holomorphic in the fast arguments and the inverse clock on four times the library amplitude, with a bound independent of the slow order. -/
theorem layerTruncatedResidual_analytic_bounded {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (hB : B.amplitude ≤ layerChargeAmplitude N) (K : ℕ) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ (J : ℕ) (x : OneRatePoint S.ordinaryDimension),
      x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (2 * N.timeRadius)
        (2 * N.stateRadius) (2 * N.parameterRadius) →
      AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S) × ℂ =>
          layerTruncatedResidual N K J x Z.1 Z.2)
        (Metric.ball 0 (4 * B.amplitude) ×ˢ Metric.ball 0 (2 * δ / (J + 1))) ∧
      ∀ (E : ComplexSpace (layerFastDimension S)) (h : ℂ), ‖E‖ < 4 * B.amplitude →
        ‖h‖ < 2 * δ / (J + 1) → ‖layerTruncatedResidual N K J x E h‖ ≤ M := by
  obtain ⟨δp, hδp, hpure⟩ := chargePureTransform_le B hB
  obtain ⟨W, hWpos, hleft, hright⟩ := exists_flow_weight S
  have hB16 : 16 * B.amplitude < N.fastRadius :=
    lt_of_lt_of_le B.amplitude_room (le_trans (min_le_right _ _) (min_le_right _ _))
  have hQ := truncatedGevreyBase_one_le N K
  have hq0 : 0 < truncatedGevreyBase N K := by linarith
  have hQne : truncatedGevreyBase N K ≠ 0 := hq0.ne'
  obtain ⟨δ, hδ0, hδle, hδQ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ min δp 1 ∧
      4 * δ * truncatedGevreyBase N K ≤ 1 := by
    have hm : 0 < 1 / (4 * truncatedGevreyBase N K) := one_div_pos.mpr (by linarith)
    refine ⟨min (min δp 1) (1 / (4 * truncatedGevreyBase N K)),
      lt_min (lt_min hδp one_pos) hm, min_le_left _ _, ?_⟩
    calc 4 * min (min δp 1) (1 / (4 * truncatedGevreyBase N K)) * truncatedGevreyBase N K
        ≤ 4 * (1 / (4 * truncatedGevreyBase N K)) * truncatedGevreyBase N K := by
          apply mul_le_mul_of_nonneg_right _ hq0.le
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = 1 := by field_simp
  refine ⟨δ, R.bound * (∑ i ∈ Finset.range (K + 1), (truncatedBoundConst N K / N.stateRadius) ^ i) +
    truncatedBoundConst N K + 2 * δ * (truncatedBoundConst N K / N.timeRadius) +
    truncatedBoundConst N K / N.stateRadius * truncatedBoundConst N K +
    truncatedBoundConst N K / (1 / (2 * W)), hδ0, ?_⟩
  intro J x hx
  have hJ : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hp : ∀ (E : ComplexSpace (layerFastDimension S)) (h : ℂ),
      ‖E‖ < 4 * B.amplitude → ‖h‖ < 2 * δ / ((J : ℝ) + 1) →
        ‖chargePureTransform N J x E h‖ ≤ N.stateRadius / 16 := by
    intro E h hE hh
    refine hpure J x E h (truncatedBox2_subset_box4 N hx) hE ?_
    have hmul : ‖h‖ * ((J : ℝ) + 1) < 2 * δ := (lt_div_iff₀ hJ).mp hh
    linarith [min_le_left δp 1]
  refine ⟨analyticOnNhd_layerTruncatedResidual_ball N B hB K J x hx hδ0 hp, ?_⟩
  intro E h hE hh
  have hE' : ‖E‖ < N.fastRadius := by linarith [B.amplitude_positive]
  have h3 : 3 * ‖E‖ < N.fastRadius := by linarith [B.amplitude_positive]
  exact layerTruncatedResidual_norm_le N K hδ0 hδQ hWpos hleft hright J x hx E h hE' h3
    ((lt_div_iff₀ hJ).mp hh).le (hp E h hE hh)

end Hilbert16.OneRateLayers
