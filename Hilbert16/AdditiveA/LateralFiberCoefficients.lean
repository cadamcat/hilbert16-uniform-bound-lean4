import Mathlib.Analysis.Complex.TaylorSeries
import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalLateral
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.FormalTransformResidual
import Hilbert16.AdditiveA.LateralFiberRemainder
import Hilbert16.AdditiveA.Pending.CoefficientCauchy
import Hilbert16.AdditiveA.Pending.FormalTransformAnalytic
import Hilbert16.AdditiveA.Pending.LateralFormalRoom
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Optimal truncation errors of the actual fiber Taylor coefficients

The fiber part of the actual fiber change differs from the formal truncation
by at most `|u|` times the optimal truncation error on a fixed fiber disk;
Cauchy estimates in the fiber coordinate give the errors of the individual
fiber Taylor coefficients, geometric in the degree.
Source: `06-additive.tex:562–664`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

set_option maxHeartbeats 4000000 in
/-- Optimal truncation errors of the actual fiber Taylor coefficients of degree
`m + 2` at padded lateral points, with the factor `r₁ ^ (-(m + 1))`,
`r₁ = r / 8`. Source: `06-additive.tex:562–664`. -/
theorem lateral_fiber_coefficient_remainder {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) {ε p : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 8) (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S)
      (J m : ℕ), L.geometry.threshold < q → 4 * q < R → x ∈ lateralCore L ε p upper q R →
      1 ≤ J → (J : ℝ) ≤ c * ‖x.2.1‖ →
      ‖L.entry (.fiber (m + 2) (by omega)) upper q R x -
          additiveASlowPartial L (formalCoeffs S) (.fiber (m + 2) (by omega)) J upper q R x‖ ≤
        L.stateRadius / 8 / (L.stateRadius / 8) ^ (m + 2) *
          (K ^ (J + 1) * (J.factorial : ℝ) * ‖x.2.1‖ ^ (-(J : ℝ))) := by
  classical
  obtain ⟨K, c, hK, hc, hrem⟩ := lateral_fiber_remainder L hε0 hε hp0 hp
  refine ⟨K, c, hK, hc, ?_⟩
  intro upper q R x J m hq hR hx hJ hJc
  set G := L.geometry with hG
  set r := L.stateRadius with hr
  have hr0 : 0 < r := L.stateRadius_positive
  have hrS : r < S.stateRadius / 4 := L.stateRadius_small
  set r₁ := r / 8 with hr₁
  have hr₁0 : 0 < r₁ := by positivity
  have hr₁r : r₁ < r := by linarith
  set ρ₀ := min S.profileRadius (1 / 2) with hρ₀def
  have hSρ := S.profileRadius_positive
  have hρ₀ : 0 < ρ₀ := lt_min hSρ (by norm_num)
  have hρS : ρ₀ ≤ S.profileRadius := min_le_left _ _
  have hρ1 : ρ₀ ≤ 1 / 2 := min_le_right _ _
  have hη₀ : 0 < S.parameterRadius := S.parameterRadius_positive
  obtain ⟨hz, hw, hball, ha⟩ := hx
  obtain ⟨hdom, hY⟩ := lateral_formal_room L hε0 (by linarith) hq hR (x := x) hz
    (Set.mem_union_left _ (Set.mem_union_left _ hw)) ha
  set Y := lateralFormalArguments G S upper q R x with hYdef
  have hYroom : Y ∈ formalRoom S ρ₀ S.parameterRadius := by
    refine ⟨lt_of_lt_of_le hY.1 ?_, lt_of_lt_of_le hY.2 ?_⟩
    · have h1 : min S.profileRadius (1 / 4) ≤ ρ₀ :=
        min_le_min le_rfl (by norm_num)
      have h2 : 0 ≤ min S.profileRadius (1 / 4) := le_min hSρ.le (by norm_num)
      nlinarith
    · have h1 := L.parameterRadius_small
      have h2 := L.parameterRadius_positive
      nlinarith
  set hh : ℂ := Complex.exp (-G.logarithm upper q R x.2.1) with hhdef
  set v := L.graph upper q R x with hvdef
  -- Taylor series of the formal fiber change coefficients
  have hTan : ∀ j, DifferentiableOn ℂ (formalTransform S j Y) (ball (0 : ℂ) (S.stateRadius / 4)) := by
    intro j u hu
    have h := (formal_transform_analytic S hρ₀ hρS hρ1 hη₀ le_rfl j).1 (Y, u) ⟨hYroom, hu⟩
    exact (h.comp (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
  set cf : ℕ → ℕ → ℂ := fun j k => iteratedDeriv k (formalTransform S j Y) 0 / (k.factorial : ℂ)
    with hcf
  have hcfsum : ∀ j, ∀ u : ℂ, ‖u‖ < S.stateRadius / 4 →
      HasSum (fun k => cf j k * u ^ k) (formalTransform S j Y u) := by
    intro j u hu
    have h := Complex.hasSum_taylorSeries_on_ball (hTan j) (z := u) (by simpa using hu)
    convert h using 1
    funext k
    simp only [hcf, sub_zero, smul_eq_mul]
    ring
  have hPsum : ∀ u : ℂ, ‖u‖ < S.stateRadius / 4 →
      HasSum (fun k => (∑ j ∈ Finset.range J, cf j k * hh ^ j) * u ^ k)
        (formalTransformPartial S J Y u hh) := by
    intro u hu
    have h := hasSum_sum (s := Finset.range J) (fun j _ => (hcfsum j u hu).mul_right (hh ^ j))
    convert h using 1
    · funext k
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    · rfl
  set P0 := formalTransformPartial S J Y 0 hh with hP0
  set d : ℕ → ℂ := fun k => (L.coefficient upper q R x k -
      ∑ j ∈ Finset.range J, cf j k * hh ^ j) - (if k = 0 then v - P0 else 0) with hd
  have hdsum : ∀ u : ℂ, ‖u‖ < r → HasSum (fun k => d k * u ^ k)
      ((L.transform upper q R x u - v) - (formalTransformPartial S J Y u hh - P0)) := by
    intro u hu
    have hT := L.converges upper q R x u hq hR hdom hu
    have hP := hPsum u (by linarith)
    have hc : HasSum (fun k : ℕ => (if k = 0 then v - P0 else 0) * u ^ k) (v - P0) := by
      convert hasSum_single (f := fun k : ℕ => (if k = 0 then v - P0 else 0) * u ^ k) 0
        (fun k hk => by simp [hk]) using 1
      simp
    have h := (hT.sub hP).sub hc
    convert h using 1
    · funext k; simp only [hd]; ring
    · ring
  have hM : ∀ u : ℂ, ‖u‖ ≤ r₁ →
      ‖(L.transform upper q R x u - v) - (formalTransformPartial S J Y u hh - P0)‖ ≤
        r₁ * (K ^ (J + 1) * (J.factorial : ℝ) * ‖x.2.1‖ ^ (-(J : ℝ))) := by
    intro u hu
    have h := hrem upper q R x J u hq hR ⟨hz, hw, hball, ha⟩ hJ hJc hu
    refine h.trans (mul_le_mul_of_nonneg_right hu ?_)
    have : 0 ≤ ‖x.2.1‖ ^ (-(J : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    positivity
  have hcoef := norm_coeff_le_of_hasSum hr₁0 hr₁r hdsum hM (m + 2)
  have hdm : d (m + 2) = L.entry (.fiber (m + 2) (by omega)) upper q R x -
      additiveASlowPartial L (formalCoeffs S) (.fiber (m + 2) (by omega)) J upper q R x := by
    simp only [hd, AdditiveALateralLinearization.entry, additiveASlowPartial, formalCoeffs,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false, sub_zero, hcf, hhdef, hYdef]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [← hdm]
  refine hcoef.trans (le_of_eq ?_)
  ring

end Hilbert16.AdditiveA
