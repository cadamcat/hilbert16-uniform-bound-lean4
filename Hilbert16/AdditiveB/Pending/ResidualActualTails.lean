import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Hilbert16.AdditiveB.FormalParts
import Hilbert16.AdditiveB.Pending.DerivDoubledBall
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Actual
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # State derivatives of the actual fixed-side tails -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Metric
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem norm_fastMonomial_le {n : ℕ} (v : ComplexSpace n) (μ : Fin n → ℕ) :
    ‖fastMonomial v μ‖ ≤ ‖v‖ ^ additiveFastDegree μ := by
  simp only [fastMonomial, norm_prod, norm_pow, additiveFastDegree]
  calc
    ∏ i, ‖v i‖ ^ μ i ≤ ∏ i, ‖v‖ ^ μ i := Finset.prod_le_prod₀
      (fun i hi => pow_nonneg (norm_nonneg _) _)
      (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _)
    _ = ‖v‖ ^ ∑ i, μ i := Finset.prod_pow_eq_pow_sum Finset.univ μ ‖v‖

private theorem norm_sub_triangle (a b c : ℂ) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  calc
    ‖a - c‖ = ‖(a - b) + (b - c)‖ := by congr 1 <;> ring
    _ ≤ ‖a - b‖ + ‖b - c‖ := norm_add_le _ _

private theorem hasSum_iteratedDeriv_of_uniform_cauchy {ι : Type*} {c x : ℂ} {R : ℝ}
    (hR : 0 < R) (hcx : ‖x - c‖ < R / 8) (g : ι → ℂ → ℂ) (b : ι → ℂ)
    (B W : ι → ℝ) (hB : ∀ i, 0 ≤ B i) (hW : ∀ i, 0 ≤ W i)
    (hsum : Summable (fun i => B i * W i))
    (hb : ∀ i, ‖b i‖ ≤ W i)
    (hdiff : ∀ i, DifferentiableOn ℂ (g i) (ball c R))
    (hbound : ∀ i z, z ∈ ball c R → ‖g i z‖ ≤ B i)
    (d : ℕ) (tail : ℂ → ℂ)
    (hpoint : ∀ z, z ∈ ball x (R / 4) → HasSum (fun i => g i z * b i) (tail z))
    (hanalytic : ∀ i z, z ∈ ball x (R / 4) →
      AnalyticAt ℂ (fun y => g i y * b i) z) :
    HasSum (fun i => iteratedDeriv d (fun z => g i z * b i) x) (iteratedDeriv d tail x) := by
  let U : Set ℂ := ball x (R / 4)
  let A : ℕ → ℝ := fun k => (k.factorial : ℝ) / (R / 4) ^ k
  have hU : IsOpen U := Metric.isOpen_ball
  have hxU : x ∈ U := Metric.mem_ball_self (by positivity)
  have huCenter : ∀ u, u ∈ U → ‖u - c‖ < 3 * R / 8 := by
    intro u hu
    have hu' : ‖u - x‖ < R / 4 := by
      simpa [U, dist_eq_norm] using Metric.mem_ball.mp hu
    calc
      ‖u - c‖ ≤ ‖u - x‖ + ‖x - c‖ := norm_sub_triangle u x c
      _ < R / 4 + R / 8 := add_lt_add hu' hcx
      _ = 3 * R / 8 := by ring
  have hsub : ∀ u, u ∈ U → closedBall u (R / 4) ⊆ ball c R := by
    intro u hu z hz
    apply Metric.mem_ball.mpr
    have hz' : ‖z - u‖ ≤ R / 4 := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    have hz'' : ‖z - c‖ < R := by
      calc
        ‖z - c‖ ≤ ‖z - u‖ + ‖u - c‖ := norm_sub_triangle z u c
        _ ≤ R / 4 + ‖u - c‖ := add_le_add hz' le_rfl
        _ < R := by nlinarith [huCenter u hu, hR]
    simpa [dist_eq_norm] using hz''
  have htermBound (k : ℕ) (i : ι) (u : ℂ) (hu : u ∈ U) :
      ‖iteratedDerivWithin k (fun z => g i z * b i) U u‖ ≤ A k * (B i * W i) := by
    have hδ : 0 < R / 4 := by positivity
    have hCauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hδ
      ((hdiff i).diffContOnCl_ball (hsub u hu))
      (fun z hz => hbound i z ((hsub u hu) (sphere_subset_closedBall hz)))
    have hwithin : iteratedDerivWithin k (fun z => g i z * b i) U u =
        iteratedDeriv k (fun z => g i z * b i) u :=
      (iteratedDerivWithin_of_isOpen (s := U) (f := fun z => g i z * b i) hU) hu
    rw [hwithin, iteratedDeriv_mul_const_field]
    calc
      ‖iteratedDeriv k (g i) u * b i‖ ≤ ‖iteratedDeriv k (g i) u‖ * ‖b i‖ := norm_mul_le _ _
      _ ≤ ((k.factorial : ℝ) * B i / (R / 4) ^ k) * W i :=
        mul_le_mul hCauchy (hb i) (norm_nonneg _) (by positivity [hB i])
      _ = A k * (B i * W i) := by dsimp [A]; ring
  have hlocal : ∀ k, 1 ≤ k → k ≤ d →
      SummableLocallyUniformlyOn (fun i => iteratedDerivWithin k
        (fun z => g i z * b i) U) U := by
    intro k hk1 hkd
    apply SummableLocallyUniformlyOn.of_locally_bounded_eventually hU
    intro K hKU hK
    refine ⟨fun i => A k * (B i * W i), hsum.mul_left (A k), ?_⟩
    apply Filter.Eventually.of_forall
    intro i u hu
    exact htermBound k i u (hKU hu)
  have hregular : ∀ i k u, k ≤ d → u ∈ U →
      DifferentiableAt ℂ (iteratedDerivWithin k (fun z => g i z * b i) U) u := by
    intro i k u hkd hu
    have hglobal : DifferentiableAt ℂ (iteratedDeriv k (fun z => g i z * b i)) u := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hanalytic i u hu).iterated_deriv k).differentiableAt
    have hevent : iteratedDerivWithin k (fun z => g i z * b i) U =ᶠ[𝓝 u]
        iteratedDeriv k (fun z => g i z * b i) := by
      filter_upwards [hU.mem_nhds hu] with z hz
      exact (iteratedDerivWithin_of_isOpen (s := U)
        (f := fun z => g i z * b i) hU) hz
    exact hglobal.congr_of_eventuallyEq hevent
  have hsumAt : ∀ z, z ∈ U → Summable (fun i => g i z * b i) := fun z hz =>
    (hpoint z hz).summable
  have hEqOn : EqOn (fun z => ∑' i, g i z * b i) tail U := by
    intro z hz
    exact (hpoint z hz).tsum_eq
  by_cases hd : d = 0
  · subst d
    simpa only [iteratedDeriv_zero] using hpoint x hxU
  · have hsumWithin : Summable (fun i => iteratedDerivWithin d
        (fun z => g i z * b i) U x) := (hlocal d (by omega) le_rfl).summable hxU
    have hterm (i : ι) : iteratedDerivWithin d (fun z => g i z * b i) U x =
        iteratedDeriv d (fun z => g i z * b i) x :=
      (iteratedDerivWithin_of_isOpen (s := U) (f := fun z => g i z * b i) hU) hxU
    have htail : iteratedDeriv d tail x =
        ∑' i, iteratedDerivWithin d (fun z => g i z * b i) U x := by
      calc
        iteratedDeriv d tail x = iteratedDerivWithin d tail U x :=
          (iteratedDerivWithin_of_isOpen (s := U) (f := tail) hU) hxU |>.symm
        _ = iteratedDerivWithin d (fun z => ∑' i, g i z * b i) U x := by
          exact (iteratedDerivWithin_congr (n := d) hEqOn) hxU |>.symm
        _ = ∑' i, iteratedDerivWithin d (fun z => g i z * b i) U x :=
          iteratedDerivWithin_tsum d hU hxU hsumAt hlocal hregular
    have hsumOrd : Summable (fun i => iteratedDeriv d (fun z => g i z * b i) x) :=
      hsumWithin.congr fun i => hterm i
    have hsumEq : (∑' i, iteratedDeriv d (fun z => g i z * b i) x) =
        iteratedDeriv d tail x := by
      calc
        _ = ∑' i, iteratedDerivWithin d (fun z => g i z * b i) U x :=
          tsum_congr fun i => (hterm i).symm
        _ = iteratedDeriv d tail x := htail.symm
    exact hsumOrd.hasSum_iff.mpr hsumEq

/- Proof sketch. Fix a slow working point; put `x := additiveBSlowPoint S qArg w z`. The working
point gives `x ∈ additiveBParameterDomain …` with the radii of `T`, and its state lies within
`o < T.stateRadius / 8` of `S.stateCenter` (the ordinary box of `z` has radius `o` around
`additiveBSlowCenter S`, sup norm). For `u` in the ball `B := ball x.2 (T.stateRadius / 2)` the
point `(x.1, u)` stays in the domain. Row request `.left m` (the column one is symmetric with
`right_tail_sum`, `columns_summable`): the terms
`F n u := (if kind then T.transformCoefficient … (Fin.append m n) else T.driftCoefficient …) (x.1, u)
* fastMonomial v n` are analytic on `B` (`transform_analytic`, `drift_analytic`), bounded by
`T.majorant m n * f ^ |n|` (`T.majorizes`, `‖v‖ < f`, `fastMonomial` bound), summable since
`f < T.fastRadius` (`rows_summable`); their sum is `T.leftTail kind m … (x.1, u) v`
(`left_tail_sum`). Differentiate `d` times under the sum: `hasSum_deriv_of_summable_norm`
iterated, with Cauchy bounds for the derivatives on the half ball (`norm_deriv_le_of_doubled_ball`
style, factor `d! (4 / T.stateRadius)^d`), or `iteratedDerivWithin_tsum` on the open ball (with `iteratedDerivWithin_of_isOpen`);
`hasSum_deriv_of_summable_norm` / `differentiableOn_tsum_of_summable_norm` give one step at a time,
and `norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` the Cauchy bounds. The
`d`-th derivative of the term is `T.entry ⟨kind, Fin.append m n, d⟩ … x * fastMonomial v n`
(`AdditiveBTailRequest.index`, `AdditiveBResidualTransformation.entry`), and of the sum it is
`r.actual T kind d … x v` (`AdditiveBTailRequest.actual`). -/
/-- At slow working points of rooms that are an eighth of the rooms of the transformation, with
a fast radius below half of its own, every actual fixed-side tail after any state derivative is
the sum of the state derivatives of its terms. Source: `06-additive.tex:285–316,381–389`. -/
theorem residual_actual_tails {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    {ρ o f : ℝ} (hρ : 0 < ρ) (hρT : 8 * ρ < T.profileRadius) (ho : 0 < o)
    (hoT : 8 * o < min T.parameterRadius T.stateRadius) (hf : 0 < f)
    (hfT : 2 * f < T.fastRadius) : ResidualActualTails T ρ o f := by
  intro kind r d upper q R qArg w z v hq hR hwork hv
  let x : AdditiveBPoint S := additiveBSlowPoint S qArg w z
  have hxDomain : x ∈ additiveBParameterDomain T.geometry S T.profileRadius
      T.parameterRadius T.stateRadius upper q R := hwork.1
  have hzBox : z ∈ radialProfileBox S.slow (additiveBSlowCenter S) ρ o R := hwork.2.1
  change _ ∧ ‖(fun i : Fin (1 + S.ordinaryDimension) =>
    z (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ < o at hzBox
  have hordinaryBox := hzBox.2
  let ordinary : ComplexSpace (1 + S.ordinaryDimension) := fun i =>
    z (Fin.natAdd (S.slow.count + 1) i)
  have hxState : ‖x.2 - (S.stateCenter : ℂ)‖ ≤
      ‖ordinary - additiveBSlowCenter S‖ := by
    have hcoord := norm_le_pi_norm (ordinary - additiveBSlowCenter S)
      (Fin.castAdd S.ordinaryDimension (0 : Fin 1))
    simpa [ordinary, x, additiveBSlowPoint, additiveBSlowCenter] using hcoord
  have hstateSmall : ‖x.2 - (S.stateCenter : ℂ)‖ < T.stateRadius / 8 := by
    have hoState : o < T.stateRadius / 8 := by
      have h := lt_of_lt_of_le hoT (min_le_right T.parameterRadius T.stateRadius)
      linarith
    exact hxState.trans_lt (hordinaryBox.trans hoState)
  have hxDomain' := hxDomain
  change x.1.1 ∈ T.geometry.innerRoom upper q R ∧
      x.1.2.1 ∈ T.geometry.domain upper q R ∧
      x.1.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        T.profileRadius T.parameterRadius R ∧
      ‖x.2 - (S.stateCenter : ℂ)‖ < T.stateRadius at hxDomain'
  rcases hxDomain' with ⟨hxInner, hxPolygon, hxSlow, hxCurrentState⟩
  have hdomainState (u : ℂ) (hu : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius) :
      (x.1, u) ∈ additiveBParameterDomain T.geometry S T.profileRadius
        T.parameterRadius T.stateRadius upper q R := by
    exact ⟨hxInner, hxPolygon, hxSlow, hu⟩
  have hvT : ‖v‖ < T.fastRadius := by linarith
  have hfSmall : f < T.fastRadius := by linarith
  cases r with
  | left m =>
      let index : (Fin S.right.count → ℕ) → AdditiveFastIndex S := fun ν => Fin.append m ν
      let majorant : (Fin S.right.count → ℕ) → ℝ := fun ν => T.majorant m ν
      let weight : (Fin S.right.count → ℕ) → ℝ := fun ν => f ^ (∑ i, ν i)
      let coeff : (Fin S.right.count → ℕ) → AdditiveBPoint S → ℂ := fun ν y =>
        if kind then T.transformCoefficient upper q R (index ν) y
        else T.driftCoefficient upper q R (index ν) y
      let g : (Fin S.right.count → ℕ) → ℂ → ℂ := fun ν u => coeff ν (x.1, u)
      let b : (Fin S.right.count → ℕ) → ℂ := fun ν => fastMonomial v ν
      have hsum : Summable (fun ν : Fin S.right.count → ℕ => majorant ν * weight ν) := by
        apply Summable.of_nonneg_of_le
        · intro ν
          exact mul_nonneg (T.majorant_nonnegative m ν) (pow_nonneg hf.le _)
        · intro ν
          calc
            majorant ν * weight ν ≤ majorant ν * T.fastRadius ^ (∑ i, ν i) := by
              dsimp [majorant, weight]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hf.le hfSmall.le _) (T.majorant_nonnegative m ν)
            _ = T.fastRadius ^ (∑ i, ν i) * majorant ν := by ring
        · simpa [majorant] using T.rows_summable m
      have hB : ∀ ν, 0 ≤ majorant ν := fun ν => T.majorant_nonnegative m ν
      have hW : ∀ ν, 0 ≤ weight ν := fun ν => pow_nonneg hf.le _
      have hb : ∀ ν, ‖b ν‖ ≤ weight ν := by
        intro ν
        dsimp [b, weight]
        exact (norm_fastMonomial_le v ν).trans
          (pow_le_pow_left₀ (norm_nonneg _) hv.le _)
      have hcoeffAnalytic : ∀ ν, AnalyticOnNhd ℂ (coeff ν)
          (additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
            T.stateRadius upper q R) := by
        intro ν
        cases kind with
        | false => simpa [coeff, index] using T.drift_analytic upper q R (index ν) hq hR
        | true => simpa [coeff, index] using T.transform_analytic upper q R (index ν) hq hR
      have hdiff : ∀ ν, DifferentiableOn ℂ (g ν)
          (ball (S.stateCenter : ℂ) T.stateRadius) := by
        intro ν u hu
        have hu' : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp hu
        have hmem := hdomainState u hu'
        have hmap : AnalyticAt ℂ (fun u : ℂ => (x.1, u)) u :=
          analyticAt_const.prod analyticAt_id
        have hcomp := (hcoeffAnalytic ν (x.1, u) hmem).comp hmap
        exact hcomp.differentiableAt.differentiableWithinAt
      have hbound : ∀ ν u, u ∈ ball (S.stateCenter : ℂ) T.stateRadius →
          ‖g ν u‖ ≤ majorant ν := by
        intro ν u hu
        have hu' : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp hu
        have hmem := hdomainState u hu'
        have hmaj := T.majorizes upper q R m ν (x.1, u) hq hR hmem
        dsimp [g, coeff, index]
        cases kind with
        | false => exact (le_add_of_nonneg_left (norm_nonneg _)).trans hmaj
        | true => exact (le_add_of_nonneg_right (norm_nonneg _)).trans hmaj
      have hpoint : ∀ u, u ∈ ball x.2 (T.stateRadius / 4) →
          HasSum (fun ν => g ν u * b ν) (T.leftTail kind m upper q R (x.1, u) v) := by
        intro u hu
        have huCenter : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
          have hu' : ‖u - x.2‖ < T.stateRadius / 4 := by
            simpa [dist_eq_norm] using Metric.mem_ball.mp hu
          calc
            ‖u - (S.stateCenter : ℂ)‖ ≤ ‖u - x.2‖ + ‖x.2 - (S.stateCenter : ℂ)‖ :=
              norm_sub_triangle u x.2 (S.stateCenter : ℂ)
            _ < T.stateRadius / 4 + T.stateRadius / 8 := add_lt_add hu' hstateSmall
            _ < T.stateRadius := by nlinarith [T.stateRadius_positive]
        have hmem := hdomainState u huCenter
        change HasSum (fun ν =>
          (if kind then T.transformCoefficient upper q R (Fin.append m ν) (x.1, u)
            else T.driftCoefficient upper q R (Fin.append m ν) (x.1, u)) *
              fastMonomial v ν) (T.leftTail kind m upper q R (x.1, u) v)
        exact T.left_tail_sum kind m upper q R (x.1, u) v hq hR hmem hvT
      have hanalytic : ∀ ν u, u ∈ ball x.2 (T.stateRadius / 4) →
          AnalyticAt ℂ (fun y => g ν y * b ν) u := by
        intro ν u hu
        have huCenter : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
          have hu' : ‖u - x.2‖ < T.stateRadius / 4 := by
            simpa [dist_eq_norm] using Metric.mem_ball.mp hu
          calc
            ‖u - (S.stateCenter : ℂ)‖ ≤ ‖u - x.2‖ + ‖x.2 - (S.stateCenter : ℂ)‖ :=
              norm_sub_triangle u x.2 (S.stateCenter : ℂ)
            _ < T.stateRadius / 4 + T.stateRadius / 8 := add_lt_add hu' hstateSmall
            _ < T.stateRadius := by nlinarith [T.stateRadius_positive]
        have hmem := hdomainState u huCenter
        have hmap : AnalyticAt ℂ (fun y : ℂ => (x.1, y)) u :=
          analyticAt_const.prod analyticAt_id
        have hcomp := (hcoeffAnalytic ν (x.1, u) hmem).comp hmap
        exact hcomp.mul analyticAt_const
      have htermEq (ν : Fin S.right.count → ℕ) :
          iteratedDeriv d (fun u => g ν u * b ν) x.2 =
            T.entry ⟨kind, Fin.append m ν, d⟩ upper q R x * fastMonomial v ν := by
        dsimp [g, b, coeff, index, AdditiveBResidualTransformation.entry]
        rw [iteratedDeriv_mul_const_field]
      have hmain := hasSum_iteratedDeriv_of_uniform_cauchy
        (c := (S.stateCenter : ℂ)) (x := x.2) (R := T.stateRadius)
        T.stateRadius_positive hstateSmall g b majorant weight hB hW hsum hb hdiff hbound
        d (fun u => T.leftTail kind m upper q R (x.1, u) v) hpoint hanalytic
      have hmain' : HasSum (fun ν =>
          T.entry ⟨kind, Fin.append m ν, d⟩ upper q R x * fastMonomial v ν)
          (iteratedDeriv d (fun u => T.leftTail kind m upper q R (x.1, u) v) x.2) :=
        HasSum.congr_fun hmain (fun ν => (htermEq ν).symm)
      simpa [AdditiveBTailRequest.actual, AdditiveBTailRequest.index,
        AdditiveBTailRequest.dimension, x] using hmain'
  | right n =>
      let index : (Fin S.left.count → ℕ) → AdditiveFastIndex S := fun μ => Fin.append μ n
      let majorant : (Fin S.left.count → ℕ) → ℝ := fun μ => T.majorant μ n
      let weight : (Fin S.left.count → ℕ) → ℝ := fun μ => f ^ (∑ i, μ i)
      let coeff : (Fin S.left.count → ℕ) → AdditiveBPoint S → ℂ := fun μ y =>
        if kind then T.transformCoefficient upper q R (index μ) y
        else T.driftCoefficient upper q R (index μ) y
      let g : (Fin S.left.count → ℕ) → ℂ → ℂ := fun μ u => coeff μ (x.1, u)
      let b : (Fin S.left.count → ℕ) → ℂ := fun μ => fastMonomial v μ
      have hsum : Summable (fun μ : Fin S.left.count → ℕ => majorant μ * weight μ) := by
        apply Summable.of_nonneg_of_le
        · intro μ
          exact mul_nonneg (T.majorant_nonnegative μ n) (pow_nonneg hf.le _)
        · intro μ
          calc
            majorant μ * weight μ ≤ majorant μ * T.fastRadius ^ (∑ i, μ i) := by
              dsimp [majorant, weight]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hf.le hfSmall.le _) (T.majorant_nonnegative μ n)
            _ = T.fastRadius ^ (∑ i, μ i) * majorant μ := by ring
        · simpa [majorant] using T.columns_summable n
      have hB : ∀ μ, 0 ≤ majorant μ := fun μ => T.majorant_nonnegative μ n
      have hW : ∀ μ, 0 ≤ weight μ := fun μ => pow_nonneg hf.le _
      have hb : ∀ μ, ‖b μ‖ ≤ weight μ := by
        intro μ
        dsimp [b, weight]
        exact (norm_fastMonomial_le v μ).trans
          (pow_le_pow_left₀ (norm_nonneg _) hv.le _)
      have hcoeffAnalytic : ∀ μ, AnalyticOnNhd ℂ (coeff μ)
          (additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
            T.stateRadius upper q R) := by
        intro μ
        cases kind with
        | false => simpa [coeff, index] using T.drift_analytic upper q R (index μ) hq hR
        | true => simpa [coeff, index] using T.transform_analytic upper q R (index μ) hq hR
      have hdiff : ∀ μ, DifferentiableOn ℂ (g μ)
          (ball (S.stateCenter : ℂ) T.stateRadius) := by
        intro μ u hu
        have hu' : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp hu
        have hmem := hdomainState u hu'
        have hmap : AnalyticAt ℂ (fun u : ℂ => (x.1, u)) u :=
          analyticAt_const.prod analyticAt_id
        have hcomp := (hcoeffAnalytic μ (x.1, u) hmem).comp hmap
        exact hcomp.differentiableAt.differentiableWithinAt
      have hbound : ∀ μ u, u ∈ ball (S.stateCenter : ℂ) T.stateRadius →
          ‖g μ u‖ ≤ majorant μ := by
        intro μ u hu
        have hu' : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp hu
        have hmem := hdomainState u hu'
        have hmaj := T.majorizes upper q R μ n (x.1, u) hq hR hmem
        dsimp [g, coeff, index]
        cases kind with
        | false => exact (le_add_of_nonneg_left (norm_nonneg _)).trans hmaj
        | true => exact (le_add_of_nonneg_right (norm_nonneg _)).trans hmaj
      have hpoint : ∀ u, u ∈ ball x.2 (T.stateRadius / 4) →
          HasSum (fun μ => g μ u * b μ) (T.rightTail kind n upper q R (x.1, u) v) := by
        intro u hu
        have huCenter : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
          have hu' : ‖u - x.2‖ < T.stateRadius / 4 := by
            simpa [dist_eq_norm] using Metric.mem_ball.mp hu
          calc
            ‖u - (S.stateCenter : ℂ)‖ ≤ ‖u - x.2‖ + ‖x.2 - (S.stateCenter : ℂ)‖ :=
              norm_sub_triangle u x.2 (S.stateCenter : ℂ)
            _ < T.stateRadius / 4 + T.stateRadius / 8 := add_lt_add hu' hstateSmall
            _ < T.stateRadius := by nlinarith [T.stateRadius_positive]
        have hmem := hdomainState u huCenter
        change HasSum (fun μ =>
          (if kind then T.transformCoefficient upper q R (Fin.append μ n) (x.1, u)
            else T.driftCoefficient upper q R (Fin.append μ n) (x.1, u)) *
              fastMonomial v μ) (T.rightTail kind n upper q R (x.1, u) v)
        exact T.right_tail_sum kind n upper q R (x.1, u) v hq hR hmem hvT
      have hanalytic : ∀ μ u, u ∈ ball x.2 (T.stateRadius / 4) →
          AnalyticAt ℂ (fun y => g μ y * b μ) u := by
        intro μ u hu
        have huCenter : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
          have hu' : ‖u - x.2‖ < T.stateRadius / 4 := by
            simpa [dist_eq_norm] using Metric.mem_ball.mp hu
          calc
            ‖u - (S.stateCenter : ℂ)‖ ≤ ‖u - x.2‖ + ‖x.2 - (S.stateCenter : ℂ)‖ :=
              norm_sub_triangle u x.2 (S.stateCenter : ℂ)
            _ < T.stateRadius / 4 + T.stateRadius / 8 := add_lt_add hu' hstateSmall
            _ < T.stateRadius := by nlinarith [T.stateRadius_positive]
        have hmem := hdomainState u huCenter
        have hmap : AnalyticAt ℂ (fun y : ℂ => (x.1, y)) u :=
          analyticAt_const.prod analyticAt_id
        have hcomp := (hcoeffAnalytic μ (x.1, u) hmem).comp hmap
        exact hcomp.mul analyticAt_const
      have htermEq (μ : Fin S.left.count → ℕ) :
          iteratedDeriv d (fun u => g μ u * b μ) x.2 =
            T.entry ⟨kind, Fin.append μ n, d⟩ upper q R x * fastMonomial v μ := by
        dsimp [g, b, coeff, index, AdditiveBResidualTransformation.entry]
        rw [iteratedDeriv_mul_const_field]
      have hmain := hasSum_iteratedDeriv_of_uniform_cauchy
        (c := (S.stateCenter : ℂ)) (x := x.2) (R := T.stateRadius)
        T.stateRadius_positive hstateSmall g b majorant weight hB hW hsum hb hdiff hbound
        d (fun u => T.rightTail kind n upper q R (x.1, u) v) hpoint hanalytic
      have hmain' : HasSum (fun μ =>
          T.entry ⟨kind, Fin.append μ n, d⟩ upper q R x * fastMonomial v μ)
          (iteratedDeriv d (fun u => T.rightTail kind n upper q R (x.1, u) v) x.2) :=
        HasSum.congr_fun hmain (fun μ => (htermEq μ).symm)
      simpa [AdditiveBTailRequest.actual, AdditiveBTailRequest.index,
        AdditiveBTailRequest.dimension, x] using hmain'

end Hilbert16.AdditiveB
