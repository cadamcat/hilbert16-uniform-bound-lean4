import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.LateralParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The inverse of the lateral fiber change -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Classical

private def lateralInverseFun (S : AdditiveASpec) (stateRadius : ℝ)
    (transform : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ → ℂ)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (v : ℂ) : ℂ :=
  if h : ∃ u : ℂ, ‖u‖ ≤ 5 * stateRadius / 16 ∧ transform upper q R x u = v
  then Classical.choose h
  else 0

private theorem lateralInverseFun_spec (S : AdditiveASpec) (stateRadius : ℝ)
    (transform : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ → ℂ)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (v : ℂ)
    (h : ∃ u : ℂ, ‖u‖ ≤ 5 * stateRadius / 16 ∧ transform upper q R x u = v) :
    ‖lateralInverseFun S stateRadius transform upper q R x v‖ ≤ 5 * stateRadius / 16 ∧
    transform upper q R x (lateralInverseFun S stateRadius transform upper q R x v) = v := by
  dsimp [lateralInverseFun]
  split_ifs with h'
  · exact Classical.choose_spec h'
  · contradiction

private theorem transform_zero {S : AdditiveASpec} {G : AdditiveLateralGeometry}
    {profileRadius parameterRadius stateRadius : ℝ}
    {graph : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ}
    (Φ : LateralFiber S G profileRadius parameterRadius stateRadius graph)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S)
    (hq : G.threshold < q) (hR : 4 * q < R)
    (hx : x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R) :
    Φ.transform upper q R x 0 = graph upper q R x := by
  have h := Φ.taylor_coefficient upper q R x 0 hq hR hx
  simpa only [Function.iterate_zero_apply, Nat.factorial_zero, Nat.cast_one, div_one,
    Φ.zero_coefficient] using h.symm

private theorem transform_differentiableAt {S : AdditiveASpec} {G : AdditiveLateralGeometry}
    {profileRadius parameterRadius stateRadius : ℝ}
    {graph : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ}
    (Φ : LateralFiber S G profileRadius parameterRadius stateRadius graph)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (u : ℂ)
    (hq : G.threshold < q) (hR : 4 * q < R)
    (hx : x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R)
    (hu : ‖u‖ < stateRadius) :
    DifferentiableAt ℂ (Φ.transform upper q R x) u := by
  have han : AnalyticAt ℂ (fun y : AdditiveLateralPoint S × ℂ => Φ.transform upper q R y.1 y.2) (x, u) := by
    apply Φ.transform_analytic upper q R hq hR (x, u)
    exact ⟨hx, hu⟩
  have hslice : AnalyticAt ℂ (fun w : ℂ => (x, w)) u :=
    analyticAt_const.prod analyticAt_id
  exact (han.comp hslice).differentiableAt

private theorem transform_sub_id_lipschitz {S : AdditiveASpec} {G : AdditiveLateralGeometry}
    {profileRadius parameterRadius stateRadius : ℝ}
    {graph : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ}
    (Φ : LateralFiber S G profileRadius parameterRadius stateRadius graph)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S)
    (hq : G.threshold < q) (hR : 4 * q < R)
    (hx : x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R)
    (u₁ u₂ : ℂ) (hu₁ : ‖u₁‖ < stateRadius) (hu₂ : ‖u₂‖ < stateRadius) :
    ‖(u₁ - Φ.transform upper q R x u₁) - (u₂ - Φ.transform upper q R x u₂)‖ ≤ (1 / 4) * ‖u₁ - u₂‖ := by
  let g := fun u : ℂ => u - Φ.transform upper q R x u
  have hdiff : ∀ u ∈ Metric.ball (0 : ℂ) stateRadius, DifferentiableAt ℂ g u := by
    intro u hu
    have hu' : ‖u‖ < stateRadius := by simpa [mem_ball, dist_zero_right] using hu
    exact differentiableAt_id.sub (transform_differentiableAt Φ upper q R x u hq hR hx hu')
  have hderiv : ∀ u ∈ Metric.ball (0 : ℂ) stateRadius, ‖deriv g u‖ ≤ 1 / 4 := by
    intro u hu
    have hu' : ‖u‖ < stateRadius := by simpa [mem_ball, dist_zero_right] using hu
    have hTdiff := transform_differentiableAt Φ upper q R x u hq hR hx hu'
    have hgderiv : deriv g u = 1 - deriv (Φ.transform upper q R x) u := by
      change deriv (id - Φ.transform upper q R x) u = 1 - deriv (Φ.transform upper q R x) u
      rw [deriv_sub differentiableAt_id hTdiff, deriv_id]
    rw [hgderiv]
    have hreg := Φ.regular upper q R x u hq hR hx hu'
    calc ‖1 - deriv (Φ.transform upper q R x) u‖
      _ = ‖-(deriv (Φ.transform upper q R x) u - 1)‖ := by ring_nf
      _ = ‖deriv (Φ.transform upper q R x) u - 1‖ := norm_neg _
      _ ≤ 1 / 4 := hreg
  have hconv : Convex ℝ (Metric.ball (0 : ℂ) stateRadius) := convex_ball 0 stateRadius
  have hu₁' : u₁ ∈ Metric.ball (0 : ℂ) stateRadius := by simpa [mem_ball, dist_zero_right] using hu₁
  have hu₂' : u₂ ∈ Metric.ball (0 : ℂ) stateRadius := by simpa [mem_ball, dist_zero_right] using hu₂
  exact Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv hconv hu₂' hu₁'

private theorem transform_unique {S : AdditiveASpec} {G : AdditiveLateralGeometry}
    {profileRadius parameterRadius stateRadius : ℝ}
    {graph : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ}
    (Φ : LateralFiber S G profileRadius parameterRadius stateRadius graph)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S)
    (hq : G.threshold < q) (hR : 4 * q < R)
    (hx : x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R)
    (u₁ u₂ : ℂ) (hu₁ : ‖u₁‖ < stateRadius) (hu₂ : ‖u₂‖ < stateRadius)
    (heq : Φ.transform upper q R x u₁ = Φ.transform upper q R x u₂) :
    u₁ = u₂ := by
  have hlip := transform_sub_id_lipschitz Φ upper q R x hq hR hx u₁ u₂ hu₁ hu₂
  rw [heq] at hlip
  have hdiff_ring : (u₁ - Φ.transform upper q R x u₂) - (u₂ - Φ.transform upper q R x u₂) = u₁ - u₂ := by ring
  rw [hdiff_ring] at hlip
  have : (3 / 4 : ℝ) * ‖u₁ - u₂‖ ≤ 0 := by linarith
  have hzero : ‖u₁ - u₂‖ = 0 := by nlinarith [norm_nonneg (u₁ - u₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private theorem exists_fiber_inverse_point {S : AdditiveASpec} {G : AdditiveLateralGeometry}
    {profileRadius parameterRadius stateRadius : ℝ} (hstate : 0 < stateRadius)
    (Γ : LateralGraph S G profileRadius parameterRadius stateRadius)
    (Φ : LateralFiber S G profileRadius parameterRadius stateRadius Γ.graph)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (v : ℂ)
    (hq : G.threshold < q) (hR : 4 * q < R)
    (hx : x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R)
    (hv : ‖v‖ < stateRadius / 8) :
    ∃ u : ℂ, ‖u‖ ≤ 5 * stateRadius / 16 ∧ Φ.transform upper q R x u = v := by
  let K := Metric.closedBall (0 : ℂ) (5 * stateRadius / 16)
  have hK_nonempty : (0 : ℂ) ∈ K := by
    simpa [K, mem_closedBall, dist_zero_right] using by linarith
  have hK_complete : IsComplete K := isClosed_closedBall.isComplete
  let F_v := fun u : ℂ => u - Φ.transform upper q R x u + v
  have hT0 : Φ.transform upper q R x 0 = Γ.graph upper q R x :=
    transform_zero Φ upper q R x hq hR hx
  have hgraph_small := Γ.graph_small upper q R x hq hR hx
  have hT0_norm : ‖Φ.transform upper q R x 0‖ ≤ stateRadius / 16 := by
    rw [hT0]
    exact hgraph_small
  have hK_sub : ∀ u ∈ K, ‖u‖ < stateRadius := by
    intro u hu
    have hu' : ‖u‖ ≤ 5 * stateRadius / 16 := by
      simpa [K, mem_closedBall, dist_zero_right] using hu
    linarith
  have hmaps : MapsTo F_v K K := by
    intro u hu
    have hu_lt := hK_sub u hu
    have h0_lt : ‖(0 : ℂ)‖ < stateRadius := by simpa using hstate
    have hlip := transform_sub_id_lipschitz Φ upper q R x hq hR hx u 0 hu_lt h0_lt
    simp only [sub_zero] at hlip
    have hu_le : ‖u‖ ≤ 5 * stateRadius / 16 := by
      simpa [K, mem_closedBall, dist_zero_right] using hu
    have hdecomp : F_v u = (u - Φ.transform upper q R x u - (0 - Φ.transform upper q R x 0)) -
        Φ.transform upper q R x 0 + v := by
      dsimp [F_v]
      ring
    have hnorm : ‖F_v u‖ ≤ ‖(u - Φ.transform upper q R x u) - (0 - Φ.transform upper q R x 0)‖ +
        ‖Φ.transform upper q R x 0‖ + ‖v‖ := by
      rw [hdecomp]
      have h1 := norm_add_le (u - Φ.transform upper q R x u - (0 - Φ.transform upper q R x 0) -
        Φ.transform upper q R x 0) v
      have h2 := norm_sub_le (u - Φ.transform upper q R x u - (0 - Φ.transform upper q R x 0))
        (Φ.transform upper q R x 0)
      linarith
    have hbound : ‖F_v u‖ ≤ 5 * stateRadius / 16 := by
      calc ‖F_v u‖ ≤ (1 / 4) * ‖u‖ + stateRadius / 16 + stateRadius / 8 := by linarith
        _ ≤ (1 / 4) * (5 * stateRadius / 16) + stateRadius / 16 + stateRadius / 8 := by
          nlinarith
        _ = (17 / 64) * stateRadius := by ring
        _ ≤ 5 * stateRadius / 16 := by linarith
    simpa [K, mem_closedBall, dist_zero_right] using hbound
  let K_lip : NNReal := 1 / 4
  have hcontr : ContractingWith K_lip (hmaps.restrict F_v K K) := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    have hu₁_lt := hK_sub u₁ hu₁
    have hu₂_lt := hK_sub u₂ hu₂
    have hlip := transform_sub_id_lipschitz Φ upper q R x hq hR hx u₁ u₂ hu₁_lt hu₂_lt
    have hdiff_eq : F_v u₁ - F_v u₂ = (u₁ - Φ.transform upper q R x u₁) -
        (u₂ - Φ.transform upper q R x u₂) := by
      dsimp [F_v]; ring
    change dist (F_v u₁) (F_v u₂) ≤ (K_lip : ℝ) * dist u₁ u₂
    rw [dist_eq_norm, dist_eq_norm, hdiff_eq]
    exact hlip
  obtain ⟨u_fix, hu_fix_mem, hu_fix_pt, -⟩ :=
    hcontr.exists_fixedPoint' hK_complete hmaps hK_nonempty (edist_ne_top _ _)
  refine ⟨u_fix, by simpa [K, mem_closedBall, dist_zero_right] using hu_fix_mem, ?_⟩
  have h_eq : u_fix - Φ.transform upper q R x u_fix + v = u_fix := hu_fix_pt
  linear_combination -h_eq

private theorem transform_fderiv_slice {S : AdditiveASpec} {G : AdditiveLateralGeometry}
    {profileRadius parameterRadius stateRadius : ℝ}
    {graph : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ}
    (Φ : LateralFiber S G profileRadius parameterRadius stateRadius graph)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (u : ℂ)
    (hq : G.threshold < q) (hR : 4 * q < R)
    (hx : x ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R)
    (hu : ‖u‖ < stateRadius) (du : ℂ) :
    fderiv ℂ (fun y : AdditiveLateralPoint S × ℂ => Φ.transform upper q R y.1 y.2) (x, u) (0, du) =
      deriv (Φ.transform upper q R x) u * du := by
  let T := fun y : AdditiveLateralPoint S × ℂ => Φ.transform upper q R y.1 y.2
  have han : AnalyticAt ℂ T (x, u) := by
    apply Φ.transform_analytic upper q R hq hR (x, u)
    exact ⟨hx, hu⟩
  have hT : HasFDerivAt T (fderiv ℂ T (x, u)) (x, u) := han.differentiableAt.hasFDerivAt
  have hι : HasFDerivAt (fun w : ℂ => (x, w))
      ((0 : ℂ →L[ℂ] AdditiveLateralPoint S).prod (ContinuousLinearMap.id ℂ ℂ)) u :=
    (hasFDerivAt_const x u).prodMk (hasFDerivAt_id u)
  have hcomp : HasFDerivAt (Φ.transform upper q R x)
      ((fderiv ℂ T (x, u)).comp ((0 : ℂ →L[ℂ] AdditiveLateralPoint S).prod (ContinuousLinearMap.id ℂ ℂ))) u :=
    hT.comp u hι
  have hdiff : DifferentiableAt ℂ (Φ.transform upper q R x) u :=
    transform_differentiableAt Φ upper q R x u hq hR hx hu
  have heq := hcomp.unique hdiff.hasDerivAt.hasFDerivAt
  have heq_app : ((fderiv ℂ T (x, u)).comp ((0 : ℂ →L[ℂ] AdditiveLateralPoint S).prod (ContinuousLinearMap.id ℂ ℂ))) du =
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv (Φ.transform upper q R x) u)) du := by
    rw [heq]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at heq_app
  rw [heq_app, mul_comm]

private theorem analytic_inverse_at {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (f : E → F) (c : E) (hf : AnalyticAt 𝕜 f c)
    (i : E ≃L[𝕜] F) (hi : fderiv 𝕜 f c = i.toContinuousLinearMap) :
    ∃ g : F → E, AnalyticAt 𝕜 g (f c) ∧ g (f c) = c ∧
      (∀ᶠ x in 𝓝 c, g (f x) = x) ∧ (∀ᶠ y in 𝓝 (f c), f (g y) = y) := by
  have hd : HasStrictFDerivAt f i.toContinuousLinearMap c := by
    rw [← hi]
    exact hf.hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph f
  have hc : c ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨p, hp⟩ := hf
  have hcoeff : p 1 = (continuousMultilinearCurryFin1 𝕜 E F).symm i.toContinuousLinearMap := by
    apply (continuousMultilinearCurryFin1 𝕜 E F).injective
    rw [(continuousMultilinearCurryFin1 𝕜 E F).apply_symm_apply]
    exact hp.fderiv_eq.symm.trans hi
  have hg : AnalyticAt 𝕜 R.symm (f c) :=
    (R.hasFPowerSeriesAt_symm hc hp hcoeff).analyticAt
  refine ⟨R.symm, hg, ?_, ?_, ?_⟩
  · exact R.left_inv hc
  · exact R.eventually_left_inverse hc
  · exact R.eventually_right_inverse' hc

private def lateralSliceEquiv (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : X × ℂ →L[ℂ] ℂ) (c : ℂ) (hc : c ≠ 0)
    (hslice : ∀ u : ℂ, L (0, u) = c * u) :
    (X × ℂ) ≃L[ℂ] (X × ℂ) := by
  let F : (X × ℂ) →L[ℂ] (X × ℂ) := (ContinuousLinearMap.fst ℂ X ℂ).prod L
  let L_inv : (X × ℂ) →L[ℂ] ℂ :=
    c⁻¹ • (ContinuousLinearMap.snd ℂ X ℂ - L.comp ((ContinuousLinearMap.fst ℂ X ℂ).prod 0))
  let G : (X × ℂ) →L[ℂ] (X × ℂ) := (ContinuousLinearMap.fst ℂ X ℂ).prod L_inv
  have h_add : ∀ (p : X × ℂ), (p.1, (0 : ℂ)) + (0, p.2) = p := by
    intro p
    ext <;> simp
  have hL_split : ∀ (p : X × ℂ), L p = L (p.1, 0) + c * p.2 := by
    intro p
    have h1 : L p = L ((p.1, (0 : ℂ)) + (0, p.2)) := by rw [h_add]
    rw [h1, map_add, hslice]
  have hL_inv_apply : ∀ (q : X × ℂ), L_inv q = c⁻¹ * (q.2 - L (q.1, 0)) := by
    intro q
    change (c⁻¹ • (ContinuousLinearMap.snd ℂ X ℂ - L.comp ((ContinuousLinearMap.fst ℂ X ℂ).prod 0))) q =
      c⁻¹ * (q.2 - L (q.1, 0))
    rw [smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    rfl
  have hleft : Function.LeftInverse G F := by
    intro p
    apply Prod.ext
    · rfl
    · change L_inv (p.1, L p) = p.2
      rw [hL_inv_apply (p.1, L p), hL_split p]
      have : L (p.1, 0) + c * p.2 - L (p.1, 0) = c * p.2 := by ring
      rw [this, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hright : Function.RightInverse G F := by
    intro p
    apply Prod.ext
    · rfl
    · change L (p.1, L_inv p) = p.2
      rw [hL_inv_apply p]
      rw [hL_split (p.1, c⁻¹ * (p.2 - L (p.1, 0)))]
      have : c * (c⁻¹ * (p.2 - L (p.1, 0))) = (c * c⁻¹) * (p.2 - L (p.1, 0)) := by ring
      rw [this, mul_inv_cancel₀ hc, one_mul]
      ring
  exact ContinuousLinearEquiv.equivOfInverse F G hleft hright

private lemma isOpen_additivePolygon (factor slope obstacle tilt q R : ℝ) (upper : Bool) :
    IsOpen (additivePolygon factor slope obstacle tilt q R upper) := by
  dsimp [additivePolygon]
  have h1 : IsOpen {w : ℂ | -factor * R < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {w : ℂ | w.re < factor * R} :=
    isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {w : ℂ | |w.im| < slope * (factor * R - |w.re|)} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im)
      (continuous_const.mul (continuous_const.sub (continuous_abs.comp Complex.continuous_re)))
  have h4 : IsOpen {w : ℂ | obstacle * q - tilt * |w.re| < (if upper then w.im else -w.im)} := by
    apply isOpen_lt (continuous_const.sub (continuous_const.mul (continuous_abs.comp Complex.continuous_re)))
    split_ifs <;> [exact Complex.continuous_im; exact Complex.continuous_im.neg]
  have heq : {w : ℂ | -factor * R < w.re ∧ w.re < factor * R ∧
      |w.im| < slope * (factor * R - |w.re|) ∧
      obstacle * q - tilt * |w.re| < (if upper then w.im else -w.im)} =
    {w | -factor * R < w.re} ∩ ({w | w.re < factor * R} ∩
      ({w | |w.im| < slope * (factor * R - |w.re|)} ∩
       {w | obstacle * q - tilt * |w.re| < (if upper then w.im else -w.im)})) := by
    ext w; rfl
  rw [heq]
  exact h1.inter (h2.inter (h3.inter h4))

private lemma isOpen_innerRoom (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) :
    IsOpen (G.innerRoom upper q R) := by
  dsimp [AdditiveLateralGeometry.innerRoom]
  have h1 : IsOpen {z : ℂ | z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper} :=
    isOpen_additivePolygon G.factor G.slope G.obstacle G.tilt q R upper
  have h2 : IsOpen {z : ℂ | q / 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have h3 : IsOpen {z : ℂ | ‖z‖ < 2 * q} := isOpen_lt continuous_norm continuous_const
  have heq : {z : ℂ | z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
      q / 2 < ‖z‖ ∧ ‖z‖ < 2 * q} =
    {z | z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper} ∩
      ({z | q / 2 < ‖z‖} ∩ {z | ‖z‖ < 2 * q}) := by
    ext z; rfl
  rw [heq]
  exact h1.inter (h2.inter h3)

private lemma isOpen_radialProfileBox (S : SlowProfileList) {p : ℕ} (η : ComplexSpace p)
    (profileRadius parameterRadius R : ℝ) :
    IsOpen (radialProfileBox S η profileRadius parameterRadius R) := by
  have hcont1 : Continuous (fun z : ComplexSpace (S.count + 1 + p) =>
      fun i : Fin (S.count + 1) => z (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)) := by
    apply continuous_pi
    intro i
    exact (continuous_apply (Fin.castAdd p i)).mul continuous_const
  have hcont2 : Continuous (fun z : ComplexSpace (S.count + 1 + p) =>
      (fun i : Fin p => z (Fin.natAdd (S.count + 1) i)) - η) := by
    apply Continuous.sub
    · apply continuous_pi
      intro i
      exact continuous_apply (Fin.natAdd (S.count + 1) i)
    · exact continuous_const
  have h1 : IsOpen {z : ComplexSpace (S.count + 1 + p) |
      ‖fun i : Fin (S.count + 1) => z (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ < profileRadius} :=
    isOpen_lt (continuous_norm.comp hcont1) continuous_const
  have h2 : IsOpen {z : ComplexSpace (S.count + 1 + p) |
      ‖(fun i : Fin p => z (Fin.natAdd (S.count + 1) i)) - η‖ < parameterRadius} :=
    isOpen_lt (continuous_norm.comp hcont2) continuous_const
  have heq : radialProfileBox S η profileRadius parameterRadius R =
    {z | ‖fun i : Fin (S.count + 1) => z (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ < profileRadius} ∩
    {z | ‖(fun i : Fin p => z (Fin.natAdd (S.count + 1) i)) - η‖ < parameterRadius} := by
    ext z; simp only [radialProfileBox, mem_inter_iff]
    rfl
  rw [heq]
  exact h1.inter h2

private lemma isOpen_additiveAParameterDomain (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    (profileRadius parameterRadius : ℝ) (upper : Bool) (q R : ℝ) :
    IsOpen (additiveAParameterDomain G S profileRadius parameterRadius upper q R) := by
  have h1 : IsOpen {x : AdditiveLateralPoint S | x.1 ∈ G.innerRoom upper q R} :=
    (isOpen_innerRoom G upper q R).preimage continuous_fst
  have h2_dom : IsOpen (G.domain upper q R) := by
    dsimp [AdditiveLateralGeometry.domain, additiveExtendedPolygon]
    exact ((isOpen_additivePolygon G.factor G.slope G.obstacle G.tilt q R upper).union isOpen_ball).union isOpen_ball
  have h2 : IsOpen {x : AdditiveLateralPoint S | x.2.1 ∈ G.domain upper q R} :=
    h2_dom.preimage (continuous_fst.comp continuous_snd)
  have h3 : IsOpen {x : AdditiveLateralPoint S | x.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R} :=
    (isOpen_radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R).preimage
      (continuous_snd.comp continuous_snd)
  have heq : additiveAParameterDomain G S profileRadius parameterRadius upper q R =
    {x | x.1 ∈ G.innerRoom upper q R} ∩ ({x | x.2.1 ∈ G.domain upper q R} ∩
      {x | x.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter) profileRadius parameterRadius R}) := by
    ext x; simp only [additiveAParameterDomain, mem_inter_iff]
    rfl
  rw [heq]
  exact h1.inter (h2.inter h3)

/- Proof sketch. `T x 0 = Γ.graph x` (from `Φ.taylor_coefficient … 0` and
`Φ.zero_coefficient`), so `‖T x 0‖ ≤ r / 16`. By `Φ.regular` and the mean value
inequality, `u ↦ u - T x u` is `1/4`-Lipschitz on `‖u‖ < r`; hence for
`‖v‖ < r / 8` the map `u ↦ u - T x u + v` sends the closed ball of radius
`5 r / 16` into itself and is a contraction: define `inverse x v` as its unique
fixed point (`‖inverse x v‖ ≤ 5 r / 16 < r / 2`, and `T x (inverse x v) = v`).
Outside the domain set it to `0`. Analyticity in `(x, v)`: the map
`(x, u) ↦ (x, T x u)` is analytic with invertible derivative (`T_u ≠ 0` by
`regular`), so its local inverse is analytic (analytic inverse function
theorem, e.g. via `ContDiff ℂ ω` and `HasStrictFDerivAt.to_localInverse`); by
uniqueness of the fixed point it agrees with `(x, v) ↦ (x, inverse x v)` near
each point. -/
/-- A regular convergent fiber change close to the identity has an analytic
inverse on the smaller state disk, with values in half the state disk.
Source: `06-additive.tex:362–364`. -/
theorem exists_lateral_inverse (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (hstate : 0 < stateRadius)
    (Γ : LateralGraph S G profileRadius parameterRadius stateRadius)
    (Φ : LateralFiber S G profileRadius parameterRadius stateRadius Γ.graph) :
    Nonempty (LateralInverse S G profileRadius parameterRadius stateRadius Φ.transform) := by
  refine ⟨⟨lateralInverseFun S stateRadius Φ.transform, ?_, ?_, ?_⟩⟩
  · intro upper q R hq hR p₀ hp₀
    obtain ⟨hx₀, hv₀⟩ := hp₀
    obtain ⟨u₀, hu₀_le, hu₀_eq⟩ := exists_fiber_inverse_point hstate Γ Φ upper q R p₀.1 p₀.2 hq hR hx₀ hv₀
    have hu₀ : ‖u₀‖ < stateRadius := by linarith
    let T := fun y : AdditiveLateralPoint S × ℂ => Φ.transform upper q R y.1 y.2
    have han : AnalyticAt ℂ T (p₀.1, u₀) := Φ.transform_analytic upper q R hq hR (p₀.1, u₀) ⟨hx₀, hu₀⟩
    let F := fun y : AdditiveLateralPoint S × ℂ => (y.1, T y)
    have hF_an : AnalyticAt ℂ F (p₀.1, u₀) := analyticAt_fst.prod han
    let L := fderiv ℂ T (p₀.1, u₀)
    have hF_deriv : fderiv ℂ F (p₀.1, u₀) = (ContinuousLinearMap.fst ℂ (AdditiveLateralPoint S) ℂ).prod L := by
      have h := ((ContinuousLinearMap.fst ℂ (AdditiveLateralPoint S) ℂ).differentiableAt).fderiv_prodMk han.differentiableAt
      rw [ContinuousLinearMap.fderiv] at h
      exact h
    let c := deriv (Φ.transform upper q R p₀.1) u₀
    have hc : c ≠ 0 := by
      intro hc0
      have hreg := Φ.regular upper q R p₀.1 u₀ hq hR hx₀ hu₀
      have hc_val : deriv (Φ.transform upper q R p₀.1) u₀ = 0 := hc0
      rw [hc_val] at hreg
      simp only [zero_sub, norm_neg, norm_one] at hreg
      linarith
    have hslice : ∀ du : ℂ, L (0, du) = c * du := by
      intro du
      exact transform_fderiv_slice Φ upper q R p₀.1 u₀ hq hR hx₀ hu₀ du
    let i := lateralSliceEquiv (AdditiveLateralPoint S) L c hc hslice
    have hi : fderiv ℂ F (p₀.1, u₀) = i.toContinuousLinearMap := hF_deriv
    obtain ⟨g, hg_an, hg_val, hg_left, hg_right⟩ := analytic_inverse_at F (p₀.1, u₀) hF_an i hi
    have hF_p₀ : F (p₀.1, u₀) = p₀ := by
      apply Prod.ext
      · rfl
      · exact hu₀_eq
    rw [hF_p₀] at hg_an hg_val hg_right
    have hg_val2 : (g p₀).2 = u₀ := congrArg Prod.snd hg_val
    let U := {y : AdditiveLateralPoint S × ℂ | y.1 ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R ∧ ‖y.2‖ < stateRadius / 8}
    have hU : IsOpen U := by
      have h1 : IsOpen {y : AdditiveLateralPoint S × ℂ | y.1 ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R} :=
        (isOpen_additiveAParameterDomain G S profileRadius parameterRadius upper q R).preimage continuous_fst
      have h2 : IsOpen {y : AdditiveLateralPoint S × ℂ | ‖y.2‖ < stateRadius / 8} :=
        isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
      have heq : U = {y | y.1 ∈ additiveAParameterDomain G S profileRadius parameterRadius upper q R} ∩ {y | ‖y.2‖ < stateRadius / 8} := by
        ext y; simp only [U, mem_inter_iff]
        rfl
      rw [heq]
      exact h1.inter h2
    have hmemU : U ∈ 𝓝 p₀ := hU.mem_nhds ⟨hx₀, hv₀⟩
    have hg_cont : ContinuousAt (fun p => (g p).2) p₀ := (analyticAt_snd.comp hg_an).continuousAt
    have hball : Metric.ball (0 : ℂ) stateRadius ∈ 𝓝 ((g p₀).2) := by
      rw [hg_val2]
      exact isOpen_ball.mem_nhds (by simpa [mem_ball, dist_zero_right] using hu₀)
    have hg_radius : ∀ᶠ p in 𝓝 p₀, ‖(g p).2‖ < stateRadius := by
      have hpre := hg_cont.preimage_mem_nhds hball
      filter_upwards [hpre] with p hp
      simpa [mem_ball, dist_zero_right] using hp
    have hevent : (fun p => lateralInverseFun S stateRadius Φ.transform upper q R p.1 p.2) =ᶠ[𝓝 p₀] (fun p => (g p).2) := by
      filter_upwards [hmemU, hg_right, hg_radius] with p hpU hp_right hp_rad
      obtain ⟨hx, hv⟩ := hpU
      have hF_eq : (g p).1 = p.1 ∧ Φ.transform upper q R p.1 (g p).2 = p.2 := by
        have h1 : (F (g p)).1 = p.1 := congrArg Prod.fst hp_right
        have h2 : (F (g p)).2 = p.2 := congrArg Prod.snd hp_right
        dsimp [F, T] at h1 h2
        rw [h1] at h2
        exact ⟨h1, h2⟩
      have hex := exists_fiber_inverse_point hstate Γ Φ upper q R p.1 p.2 hq hR hx hv
      have hspec := lateralInverseFun_spec S stateRadius Φ.transform upper q R p.1 p.2 hex
      have hinv_rad : ‖lateralInverseFun S stateRadius Φ.transform upper q R p.1 p.2‖ < stateRadius := by
        linarith [hspec.1]
      have huniq := transform_unique Φ upper q R p.1 hq hR hx (lateralInverseFun S stateRadius Φ.transform upper q R p.1 p.2) (g p).2
        hinv_rad hp_rad (by rw [hspec.2, hF_eq.2])
      exact huniq
    exact (analyticAt_snd.comp hg_an).congr hevent.symm
  · intro upper q R x v hq hR hx hv
    have hex := exists_fiber_inverse_point hstate Γ Φ upper q R x v hq hR hx hv
    have hspec := lateralInverseFun_spec S stateRadius Φ.transform upper q R x v hex
    have : ‖lateralInverseFun S stateRadius Φ.transform upper q R x v‖ ≤ 5 * stateRadius / 16 := hspec.1
    linarith
  · intro upper q R x v hq hR hx hv
    have hex := exists_fiber_inverse_point hstate Γ Φ upper q R x v hq hR hx hv
    have hspec := lateralInverseFun_spec S stateRadius Φ.transform upper q R x v hex
    exact hspec.2

end Hilbert16.AdditiveA
