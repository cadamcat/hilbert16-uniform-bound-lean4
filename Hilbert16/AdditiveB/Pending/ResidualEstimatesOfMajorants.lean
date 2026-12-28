import Hilbert16.AdditiveB.Pending.DerivDoubledBall
import Hilbert16.AdditiveB.Pending.FastSeriesAnalytic
import Hilbert16.AdditiveB.Pending.FastSeriesBound
import Hilbert16.AdditiveB.Pending.ResidualDomainOpen
import Hilbert16.AdditiveB.Pending.ResidualFieldRoom
import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The residual estimates from fixed-side majorants -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem additiveBParameterDomain_mono {G : AdditiveLateralGeometry} {S : AdditiveBSpec}
    {profileRadius parameterRadius r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {upper : Bool} {q R : ℝ} :
    additiveBParameterDomain G S profileRadius parameterRadius r₁ upper q R ⊆
      additiveBParameterDomain G S profileRadius parameterRadius r₂ upper q R := by
  intro x hx
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.trans_le hr⟩

private theorem term_norm_le_majorant_two (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius fastRadius : ℝ)
    (C : ResidualCoefficients S G profileRadius parameterRadius (2 * stateRadius))
    (M : ResidualMajorants S G profileRadius parameterRadius stateRadius fastRadius
      C.transformCoefficient C.driftCoefficient)
    (kind : Bool) (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ)
    (x : AdditiveBPoint S)
    (hx : x ∈ additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R) :
    ‖(if kind then C.transformCoefficient upper q R (Fin.append m n) x
      else C.driftCoefficient upper q R (Fin.append m n) x)‖ ≤ M.majorant m n := by
  have hmaj := M.majorizes upper q R m n x hq hR hx
  cases kind
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans hmaj
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans hmaj

private theorem term_norm_le_majorant (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius fastRadius : ℝ)
    (hr : 0 < stateRadius)
    (C : ResidualCoefficients S G profileRadius parameterRadius (2 * stateRadius))
    (M : ResidualMajorants S G profileRadius parameterRadius stateRadius fastRadius
      C.transformCoefficient C.driftCoefficient)
    (kind : Bool) (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ)
    (x : AdditiveBPoint S)
    (hx : x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R) :
    ‖(if kind then C.transformCoefficient upper q R (Fin.append m n) x
      else C.driftCoefficient upper q R (Fin.append m n) x)‖ ≤ M.majorant m n := by
  have h2r : stateRadius ≤ 2 * stateRadius := by linarith
  exact term_norm_le_majorant_two S G profileRadius parameterRadius stateRadius fastRadius
    C M kind upper q R hq hR m n x (additiveBParameterDomain_mono h2r hx)

private theorem pure_left_small_deriv (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius fastRadius : ℝ)
    (hr : 0 < stateRadius)
    (C : ResidualCoefficients S G profileRadius parameterRadius (2 * stateRadius))
    (M : ResidualMajorants S G profileRadius parameterRadius stateRadius fastRadius
      C.transformCoefficient C.driftCoefficient)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (x : AdditiveBPoint S)
    (hx : x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R)
    (E : ComplexSpace S.left.count) (hE : ‖E‖ < fastRadius) :
    ‖deriv (fun u => residualRightTail C.transformCoefficient C.driftCoefficient true 0 upper q R (x.1, u) E) x.2‖ ≤ 1 / 8 := by
  let g : ℂ → ℂ := fun u =>
    residualRightTail C.transformCoefficient C.driftCoefficient true 0 upper q R (x.1, u) E
  have hu : x.2 ∈ Metric.ball (S.stateCenter : ℂ) stateRadius := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx.2.2.2
  have hB : ∀ u ∈ Metric.ball (S.stateCenter : ℂ) (2 * stateRadius), ‖g u‖ ≤ stateRadius / 8 := by
    intro u hu'
    have hu_lt : ‖u - (S.stateCenter : ℂ)‖ < 2 * stateRadius := by
      rw [Metric.mem_ball, dist_eq_norm] at hu'
      exact hu'
    have hxu : ((x.1.1, x.1.2.1, x.1.2.2), u) ∈
        additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R :=
      ⟨hx.1, hx.2.1, hx.2.2.1, hu_lt⟩
    have hbound_u : ∀ m, ‖C.transformCoefficient upper q R (Fin.append m 0) (x.1, u)‖ ≤ M.majorant m 0 := by
      intro m
      exact term_norm_le_majorant_two S G profileRadius parameterRadius stateRadius fastRadius
        C M true upper q R hq hR m 0 (x.1, u) hxu
    have hsum_u := fastSeries_bound (fun m => C.transformCoefficient upper q R (Fin.append m 0) (x.1, u))
      (fun m => M.majorant m 0) fastRadius hbound_u (M.columns_summable 0) E hE
    change ‖∑' m, C.transformCoefficient upper q R (Fin.append m 0) (x.1, u) * fastMonomial E m‖ ≤ stateRadius / 8
    exact hsum_u.2.trans M.left_pure_small
  have hU₂_open : IsOpen (additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R) :=
    isOpen_additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R
  have hf_ana : ∀ m, AnalyticOnNhd ℂ (fun y => C.transformCoefficient upper q R (Fin.append m 0) y)
      (additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R) :=
    fun m => C.transform_analytic upper q R (Fin.append m 0) hq hR
  have hM₂ : ∀ m y, y ∈ additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R →
      ‖C.transformCoefficient upper q R (Fin.append m 0) y‖ ≤ M.majorant m 0 := by
    intro m y hy
    exact term_norm_le_majorant_two S G profileRadius parameterRadius stateRadius fastRadius
      C M true upper q R hq hR m 0 y hy
  have hF_ana := fastSeries_analytic hU₂_open (fun m y => C.transformCoefficient upper q R (Fin.append m 0) y)
    hf_ana (fun m => M.majorant m 0) fastRadius hM₂ (M.columns_summable 0)
  have hg : DifferentiableOn ℂ g (Metric.ball (S.stateCenter : ℂ) (2 * stateRadius)) := by
    intro u hu'
    have hu_lt : ‖u - (S.stateCenter : ℂ)‖ < 2 * stateRadius := by
      rw [Metric.mem_ball, dist_eq_norm] at hu'
      exact hu'
    have hxu : (x.1, u) ∈
        additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R :=
      ⟨hx.1, hx.2.1, hx.2.2.1, hu_lt⟩
    have hmem : ((x.1, u), E) ∈ {y : AdditiveBPoint S × ComplexSpace S.left.count |
        y.1 ∈ additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R ∧
        ‖y.2‖ < fastRadius} := ⟨hxu, hE⟩
    have hF_at := hF_ana ((x.1, u), E) hmem
    have hψ_ana : AnalyticAt ℂ (fun w : ℂ => ((x.1, w), E)) u :=
      (analyticAt_const.prod analyticAt_id).prod analyticAt_const
    have hg_ana : AnalyticAt ℂ g u := AnalyticAt.comp_of_eq hF_at hψ_ana rfl
    exact hg_ana.differentiableAt.differentiableWithinAt
  have hderiv := norm_deriv_le_of_doubled_ball hr hg hB hu
  have hr_div : (stateRadius / 8) / stateRadius = 1 / 8 := by
    field_simp [hr.ne']
  rwa [hr_div] at hderiv

private theorem pure_right_small_deriv (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius fastRadius : ℝ)
    (hr : 0 < stateRadius)
    (C : ResidualCoefficients S G profileRadius parameterRadius (2 * stateRadius))
    (M : ResidualMajorants S G profileRadius parameterRadius stateRadius fastRadius
      C.transformCoefficient C.driftCoefficient)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (x : AdditiveBPoint S)
    (hx : x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R)
    (H : ComplexSpace S.right.count) (hH : ‖H‖ < fastRadius) :
    ‖deriv (fun u => residualLeftTail C.transformCoefficient C.driftCoefficient true 0 upper q R (x.1, u) H) x.2‖ ≤ 1 / 8 := by
  let g : ℂ → ℂ := fun u =>
    residualLeftTail C.transformCoefficient C.driftCoefficient true 0 upper q R (x.1, u) H
  have hu : x.2 ∈ Metric.ball (S.stateCenter : ℂ) stateRadius := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx.2.2.2
  have hB : ∀ u ∈ Metric.ball (S.stateCenter : ℂ) (2 * stateRadius), ‖g u‖ ≤ stateRadius / 8 := by
    intro u hu'
    have hu_lt : ‖u - (S.stateCenter : ℂ)‖ < 2 * stateRadius := by
      rw [Metric.mem_ball, dist_eq_norm] at hu'
      exact hu'
    have hxu : ((x.1.1, x.1.2.1, x.1.2.2), u) ∈
        additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R :=
      ⟨hx.1, hx.2.1, hx.2.2.1, hu_lt⟩
    have hbound_u : ∀ n, ‖C.transformCoefficient upper q R (Fin.append 0 n) (x.1, u)‖ ≤ M.majorant 0 n := by
      intro n
      exact term_norm_le_majorant_two S G profileRadius parameterRadius stateRadius fastRadius
        C M true upper q R hq hR 0 n (x.1, u) hxu
    have hsum_u := fastSeries_bound (fun n => C.transformCoefficient upper q R (Fin.append 0 n) (x.1, u))
      (fun n => M.majorant 0 n) fastRadius hbound_u (M.rows_summable 0) H hH
    change ‖∑' n, C.transformCoefficient upper q R (Fin.append 0 n) (x.1, u) * fastMonomial H n‖ ≤ stateRadius / 8
    exact hsum_u.2.trans M.right_pure_small
  have hU₂_open : IsOpen (additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R) :=
    isOpen_additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R
  have hf_ana : ∀ n, AnalyticOnNhd ℂ (fun y => C.transformCoefficient upper q R (Fin.append 0 n) y)
      (additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R) :=
    fun n => C.transform_analytic upper q R (Fin.append 0 n) hq hR
  have hM₂ : ∀ n y, y ∈ additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R →
      ‖C.transformCoefficient upper q R (Fin.append 0 n) y‖ ≤ M.majorant 0 n := by
    intro n y hy
    exact term_norm_le_majorant_two S G profileRadius parameterRadius stateRadius fastRadius
      C M true upper q R hq hR 0 n y hy
  have hF_ana := fastSeries_analytic hU₂_open (fun n y => C.transformCoefficient upper q R (Fin.append 0 n) y)
    hf_ana (fun n => M.majorant 0 n) fastRadius hM₂ (M.rows_summable 0)
  have hg : DifferentiableOn ℂ g (Metric.ball (S.stateCenter : ℂ) (2 * stateRadius)) := by
    intro u hu'
    have hu_lt : ‖u - (S.stateCenter : ℂ)‖ < 2 * stateRadius := by
      rw [Metric.mem_ball, dist_eq_norm] at hu'
      exact hu'
    have hxu : (x.1, u) ∈
        additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R :=
      ⟨hx.1, hx.2.1, hx.2.2.1, hu_lt⟩
    have hmem : ((x.1, u), H) ∈ {y : AdditiveBPoint S × ComplexSpace S.right.count |
        y.1 ∈ additiveBParameterDomain G S profileRadius parameterRadius (2 * stateRadius) upper q R ∧
        ‖y.2‖ < fastRadius} := ⟨hxu, hH⟩
    have hF_at := hF_ana ((x.1, u), H) hmem
    have hψ_ana : AnalyticAt ℂ (fun w : ℂ => ((x.1, w), H)) u :=
      (analyticAt_const.prod analyticAt_id).prod analyticAt_const
    have hg_ana : AnalyticAt ℂ g u := AnalyticAt.comp_of_eq hF_at hψ_ana rfl
    exact hg_ana.differentiableAt.differentiableWithinAt
  have hderiv := norm_deriv_le_of_doubled_ball hr hg hB hu
  have hr_div : (stateRadius / 8) / stateRadius = 1 / 8 := by
    field_simp [hr.ne']
  rwa [hr_div] at hderiv

/-- Majorants on the doubled state disk with small pure sides give every remaining field of
the residual transformation. Source: `06-additive.tex:285–294,357–415`. -/
theorem residual_estimates_of_majorants (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius fastRadius : ℝ)
    (hr : 0 < stateRadius) (hrS : stateRadius ≤ S.stateRadius / 8)
    (hf : 0 < fastRadius) (hfS : fastRadius ≤ S.profileRadius)
    (hη : parameterRadius ≤ S.parameterRadius)
    (hroom : ResidualProfileRoom S G profileRadius parameterRadius stateRadius)
    (C : ResidualCoefficients S G profileRadius parameterRadius (2 * stateRadius))
    (M : ResidualMajorants S G profileRadius parameterRadius stateRadius fastRadius
      C.transformCoefficient C.driftCoefficient) :
    Nonempty (ResidualEstimates S G profileRadius parameterRadius stateRadius fastRadius
      C.transformCoefficient C.driftCoefficient) := by
  have h2r : stateRadius ≤ 2 * stateRadius := by linarith
  refine ⟨⟨M.majorant, M.majorant_nonnegative, ?majorizes, M.rows_summable, M.columns_summable,
    residualLeftTail C.transformCoefficient C.driftCoefficient,
    residualRightTail C.transformCoefficient C.driftCoefficient,
    ?left_tail_sum, ?right_tail_sum, ?left_tail_analytic, ?right_tail_analytic,
    ?pure_left_small, ?pure_right_small, ?field_room⟩⟩
  · intro upper q R m n x hq hR hx
    exact M.majorizes upper q R m n x hq hR (additiveBParameterDomain_mono h2r hx)
  · intro kind m upper q R x H hq hR hx hH
    have hbound : ∀ n, ‖(if kind then C.transformCoefficient upper q R (Fin.append m n) x
        else C.driftCoefficient upper q R (Fin.append m n) x)‖ ≤ M.majorant m n :=
      fun n => term_norm_le_majorant S G profileRadius parameterRadius stateRadius fastRadius
        hr C M kind upper q R hq hR m n x hx
    have hsum := (fastSeries_bound _ (fun n => M.majorant m n) fastRadius hbound
      (M.rows_summable m) H hH).1
    exact hsum.hasSum
  · intro kind n upper q R x E hq hR hx hE
    have hbound : ∀ m, ‖(if kind then C.transformCoefficient upper q R (Fin.append m n) x
        else C.driftCoefficient upper q R (Fin.append m n) x)‖ ≤ M.majorant m n :=
      fun m => term_norm_le_majorant S G profileRadius parameterRadius stateRadius fastRadius
        hr C M kind upper q R hq hR m n x hx
    have hsum := (fastSeries_bound _ (fun m => M.majorant m n) fastRadius hbound
      (M.columns_summable n) E hE).1
    exact hsum.hasSum
  · intro kind m upper q R hq hR
    have hU_open : IsOpen (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R) :=
      isOpen_additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R
    have hsub := additiveBParameterDomain_mono (G := G) (S := S)
      (profileRadius := profileRadius) (parameterRadius := parameterRadius) h2r (upper := upper) (q := q) (R := R)
    have hf_ana : ∀ n, AnalyticOnNhd ℂ
        (fun y => if kind then C.transformCoefficient upper q R (Fin.append m n) y
          else C.driftCoefficient upper q R (Fin.append m n) y)
        (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R) := by
      intro n y hy
      cases kind
      · exact (C.drift_analytic upper q R (Fin.append m n) hq hR) y (hsub hy)
      · exact (C.transform_analytic upper q R (Fin.append m n) hq hR) y (hsub hy)
    have hM_bound : ∀ n y, y ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R →
        ‖(if kind then C.transformCoefficient upper q R (Fin.append m n) y
          else C.driftCoefficient upper q R (Fin.append m n) y)‖ ≤ M.majorant m n := by
      intro n y hy
      exact term_norm_le_majorant S G profileRadius parameterRadius stateRadius fastRadius
        hr C M kind upper q R hq hR m n y hy
    exact fastSeries_analytic hU_open _ hf_ana (fun n => M.majorant m n) fastRadius hM_bound (M.rows_summable m)
  · intro kind n upper q R hq hR
    have hU_open : IsOpen (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R) :=
      isOpen_additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R
    have hsub := additiveBParameterDomain_mono (G := G) (S := S)
      (profileRadius := profileRadius) (parameterRadius := parameterRadius) h2r (upper := upper) (q := q) (R := R)
    have hf_ana : ∀ m, AnalyticOnNhd ℂ
        (fun y => if kind then C.transformCoefficient upper q R (Fin.append m n) y
          else C.driftCoefficient upper q R (Fin.append m n) y)
        (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R) := by
      intro m y hy
      cases kind
      · exact (C.drift_analytic upper q R (Fin.append m n) hq hR) y (hsub hy)
      · exact (C.transform_analytic upper q R (Fin.append m n) hq hR) y (hsub hy)
    have hM_bound : ∀ m y, y ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R →
        ‖(if kind then C.transformCoefficient upper q R (Fin.append m n) y
          else C.driftCoefficient upper q R (Fin.append m n) y)‖ ≤ M.majorant m n := by
      intro m y hy
      exact term_norm_le_majorant S G profileRadius parameterRadius stateRadius fastRadius
        hr C M kind upper q R hq hR m n y hy
    exact fastSeries_analytic hU_open _ hf_ana (fun m => M.majorant m n) fastRadius hM_bound (M.columns_summable n)
  · intro upper q R x E hq hR hx hE
    have hbound : ∀ m, ‖C.transformCoefficient upper q R (Fin.append m 0) x‖ ≤ M.majorant m 0 :=
      fun m => term_norm_le_majorant S G profileRadius parameterRadius stateRadius fastRadius
        hr C M true upper q R hq hR m 0 x hx
    have hsum := fastSeries_bound (fun m => C.transformCoefficient upper q R (Fin.append m 0) x)
      (fun m => M.majorant m 0) fastRadius hbound (M.columns_summable 0) E hE
    have hval : ‖residualRightTail C.transformCoefficient C.driftCoefficient true 0 upper q R x E‖ ≤ stateRadius / 8 :=
      hsum.2.trans M.left_pure_small
    have hderiv := pure_left_small_deriv S G profileRadius parameterRadius stateRadius fastRadius
      hr C M upper q R hq hR x hx E hE
    exact ⟨hval, hderiv⟩
  · intro upper q R x H hq hR hx hH
    have hbound : ∀ n, ‖C.transformCoefficient upper q R (Fin.append 0 n) x‖ ≤ M.majorant 0 n :=
      fun n => term_norm_le_majorant S G profileRadius parameterRadius stateRadius fastRadius
        hr C M true upper q R hq hR 0 n x hx
    have hsum := fastSeries_bound (fun n => C.transformCoefficient upper q R (Fin.append 0 n) x)
      (fun n => M.majorant 0 n) fastRadius hbound (M.rows_summable 0) H hH
    have hval : ‖residualLeftTail C.transformCoefficient C.driftCoefficient true 0 upper q R x H‖ ≤ stateRadius / 8 :=
      hsum.2.trans M.right_pure_small
    have hderiv := pure_right_small_deriv S G profileRadius parameterRadius stateRadius fastRadius
      hr C M upper q R hq hR x hx H hH
    exact ⟨hval, hderiv⟩
  · intro upper q R x E H hq hR hx hE hH
    have hbound_E : ∀ m, ‖C.transformCoefficient upper q R (Fin.append m 0) x‖ ≤ M.majorant m 0 :=
      fun m => term_norm_le_majorant S G profileRadius parameterRadius stateRadius fastRadius
        hr C M true upper q R hq hR m 0 x hx
    have hsum_E := fastSeries_bound (fun m => C.transformCoefficient upper q R (Fin.append m 0) x)
      (fun m => M.majorant m 0) fastRadius hbound_E (M.columns_summable 0) E hE
    have hright_le : ‖residualRightTail C.transformCoefficient C.driftCoefficient true 0 upper q R x E‖ ≤ stateRadius / 8 :=
      hsum_E.2.trans M.left_pure_small
    have hbound_H : ∀ n, ‖C.transformCoefficient upper q R (Fin.append 0 n) x‖ ≤ M.majorant 0 n :=
      fun n => term_norm_le_majorant S G profileRadius parameterRadius stateRadius fastRadius
        hr C M true upper q R hq hR 0 n x hx
    have hsum_H := fastSeries_bound (fun n => C.transformCoefficient upper q R (Fin.append 0 n) x)
      (fun n => M.majorant 0 n) fastRadius hbound_H (M.rows_summable 0) H hH
    have hleft_le : ‖residualLeftTail C.transformCoefficient C.driftCoefficient true 0 upper q R x H‖ ≤ stateRadius / 8 :=
      hsum_H.2.trans M.right_pure_small
    have hx2 : ‖x.2 - (S.stateCenter : ℂ)‖ < stateRadius := hx.2.2.2
    set v := x.2 + residualRightTail C.transformCoefficient C.driftCoefficient true 0 upper q R x E +
      residualLeftTail C.transformCoefficient C.driftCoefficient true 0 upper q R x H with hv_def
    have hv_sub : v - (S.stateCenter : ℂ) =
        (x.2 - (S.stateCenter : ℂ)) +
        residualRightTail C.transformCoefficient C.driftCoefficient true 0 upper q R x E +
        residualLeftTail C.transformCoefficient C.driftCoefficient true 0 upper q R x H := by
      dsimp [v]
      ring
    have hnorm_v : ‖v - (S.stateCenter : ℂ)‖ ≤
        ‖x.2 - (S.stateCenter : ℂ)‖ +
        ‖residualRightTail C.transformCoefficient C.driftCoefficient true 0 upper q R x E‖ +
        ‖residualLeftTail C.transformCoefficient C.driftCoefficient true 0 upper q R x H‖ := by
      rw [hv_sub]
      have h1 : ‖(x.2 - (S.stateCenter : ℂ)) +
          residualRightTail C.transformCoefficient C.driftCoefficient true 0 upper q R x E +
          residualLeftTail C.transformCoefficient C.driftCoefficient true 0 upper q R x H‖ ≤
          ‖(x.2 - (S.stateCenter : ℂ)) +
            residualRightTail C.transformCoefficient C.driftCoefficient true 0 upper q R x E‖ +
          ‖residualLeftTail C.transformCoefficient C.driftCoefficient true 0 upper q R x H‖ :=
        norm_add_le _ _
      have h2 : ‖(x.2 - (S.stateCenter : ℂ)) +
          residualRightTail C.transformCoefficient C.driftCoefficient true 0 upper q R x E‖ ≤
          ‖x.2 - (S.stateCenter : ℂ)‖ +
          ‖residualRightTail C.transformCoefficient C.driftCoefficient true 0 upper q R x E‖ :=
        norm_add_le _ _
      linarith
    have hsum_lt : ‖x.2 - (S.stateCenter : ℂ)‖ +
        ‖residualRightTail C.transformCoefficient C.driftCoefficient true 0 upper q R x E‖ +
        ‖residualLeftTail C.transformCoefficient C.driftCoefficient true 0 upper q R x H‖ <
        stateRadius + stateRadius / 8 + stateRadius / 8 := by
      linarith
    have hsum_le_S : stateRadius + stateRadius / 8 + stateRadius / 8 < S.stateRadius := by
      linarith
    have hv_lt : ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius :=
      lt_of_le_of_lt hnorm_v (lt_trans hsum_lt hsum_le_S)
    have hprof := hroom upper q R x hq hR hx
    have hE_lt : ‖E‖ < S.profileRadius := hE.trans_le hfS
    have hH_lt : ‖H‖ < S.profileRadius := hH.trans_le hfS
    have hfield := residual_field_room_mem S G profileRadius parameterRadius stateRadius
      upper q R x hx hprof hη E H hE_lt hH_lt v hv_lt
    exact ⟨hv_lt, hfield⟩

end Hilbert16.AdditiveB
