import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralDomainMono
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralProfileCongr
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralTransformCongr
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Independence of the lateral entries from the frozen inner modulus -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Injectivity of a lateral fiber change on the fiber disk. -/
private theorem lateral_transform_injective {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {u₁ u₂ : ℂ} (hu₁ : ‖u₁‖ < L.stateRadius) (hu₂ : ‖u₂‖ < L.stateRadius)
    (h : L.transform upper q R x u₁ = L.transform upper q R x u₂) : u₁ = u₂ := by
  have hball : ∀ u ∈ Metric.ball (0 : ℂ) L.stateRadius,
      DifferentiableAt ℂ (L.transform upper q R x) u := by
    intro u hu
    have hu' : ‖u‖ < L.stateRadius := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have han := L.transform_analytic upper q R hq hR (x, u) ⟨hx, hu'⟩
    exact (han.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hlip : ‖(L.transform upper q R x u₁ - u₁) - (L.transform upper q R x u₂ - u₂)‖ ≤
      1 / 4 * ‖u₁ - u₂‖ := by
    have hm1 : u₂ ∈ Metric.ball (0 : ℂ) L.stateRadius := by
      rw [Metric.mem_ball, dist_zero_right]; exact hu₂
    have hm2 : u₁ ∈ Metric.ball (0 : ℂ) L.stateRadius := by
      rw [Metric.mem_ball, dist_zero_right]; exact hu₁
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun u => L.transform upper q R x u - u)
      (fun u hu => (hball u hu).sub differentiableAt_id) (fun u hu => ?_)
      (convex_ball 0 L.stateRadius) hm1 hm2
    have hu' : ‖u‖ < L.stateRadius := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hd : HasDerivAt (fun u => L.transform upper q R x u - u)
        (deriv (L.transform upper q R x) u - 1) u :=
      (hball u hu).hasDerivAt.sub (hasDerivAt_id' u)
    rw [hd.deriv]
    exact L.regular upper q R x u hq hR hx hu'
  rw [h, sub_sub_sub_cancel_left] at hlip
  have : ‖u₁ - u₂‖ ≤ 1 / 4 * ‖u₁ - u₂‖ := by
    rw [norm_sub_rev u₂ u₁] at hlip; exact hlip
  have h0 : ‖u₁ - u₂‖ = 0 := by linarith [norm_nonneg (u₁ - u₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- The case `q₁ ≤ q₂` of `lateral_moduli_congr`. -/
private theorem lateral_moduli_congr_le {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (inv : Bool)
    (m : ℕ) (upper : Bool) {q₁ q₂ R₀ : ℝ} (h₁ : L.geometry.threshold < q₁) (h₁R : 4 * q₁ < R₀)
    (h₂ : L.geometry.threshold < q₂) (h₂R : 4 * q₂ < R₀) (hq : q₁ ≤ q₂) {x₁ x₂ : AdditiveLateralPoint S}
    (hx₁ : x₁ ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₁ R₀)
    (hx₂ : x₂ ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₂ R₀)
    (hw : x₁.2.1 = x₂.2.1) (hre₁ : 0 < x₁.1.re) (hre₂ : 0 < x₂.1.re)
    (hpos : ∀ i : Fin (S.slow.count + 1), 0 < additiveSlowWeight S.slow i →
      x₁.2.2 (Fin.castAdd S.ordinaryDimension i) = x₂.2.2 (Fin.castAdd S.ordinaryDimension i))
    (hneg : ∀ i : Fin (S.slow.count + 1), ¬ 0 < additiveSlowWeight S.slow i →
      x₁.2.2 (Fin.castAdd S.ordinaryDimension i) *
          Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log x₁.1) =
        x₂.2.2 (Fin.castAdd S.ordinaryDimension i) *
          Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log x₂.1))
    (hord : ∀ i : Fin S.ordinaryDimension,
      x₁.2.2 (Fin.natAdd (S.slow.count + 1) i) = x₂.2.2 (Fin.natAdd (S.slow.count + 1) i))
    {v : ℂ} (hv : ‖v‖ < L.stateRadius / 8) :
    lateralInnerValue L inv m upper q₁ R₀ x₁ v = lateralInnerValue L inv m upper q₂ R₀ x₂ v := by
  obtain ⟨hz₁, -, ha₁⟩ := hx₁
  obtain ⟨hz₂, hζ, ha₂⟩ := hx₂
  have hprof := lateralProfiles_congr L upper h₁ h₁R h₂ h₂R hq hz₁ hz₂ hre₁ hre₂ hpos hneg
  have hT := lateral_transform_congr L upper h₁ h₁R h₂ h₂R hq hz₁ hz₂ ha₁ ha₂ hprof hord
    x₂.2.1 hζ
  have hx₁eq : x₁ = (x₁.1, x₂.2.1, x₁.2.2) := by rw [← hw]
  have hx₂eq : x₂ = (x₂.1, x₂.2.1, x₂.2.2) := rfl
  have hT' : ∀ u : ℂ, ‖u‖ < L.stateRadius →
      L.transform upper q₁ R₀ x₁ u = L.transform upper q₂ R₀ x₂ u := by
    intro u hu; rw [hx₁eq]; exact hT u hu
  have hx₁' : x₁ ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₁ R₀ :=
    ⟨hz₁, by rw [hw]; exact (lateralDomain_mono L.geometry upper hq).1 hζ, ha₁⟩
  have hx₂' : x₂ ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₂ R₀ :=
    ⟨hz₂, hζ, ha₂⟩
  unfold lateralInnerValue
  cases inv with
  | true =>
    simp only [ite_true]
    have hr := L.stateRadius_positive
    have hv' : ‖v‖ < L.stateRadius / 8 := hv
    have e₁ := L.inverse_right upper q₁ R₀ x₁ v h₁ h₁R hx₁' hv'
    have e₂ := L.inverse_right upper q₂ R₀ x₂ v h₂ h₂R hx₂' hv'
    have r₁ := L.inverse_room upper q₁ R₀ x₁ v h₁ h₁R hx₁' hv'
    have r₂ := L.inverse_room upper q₂ R₀ x₂ v h₂ h₂R hx₂' hv'
    refine lateral_transform_injective L upper h₂ h₂R hx₂' (by linarith) (by linarith) ?_
    rw [← hT' _ (by linarith), e₁, e₂]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [L.taylor_coefficient upper q₁ R₀ x₁ m h₁ h₁R hx₁',
      L.taylor_coefficient upper q₂ R₀ x₂ m h₂ h₂R hx₂']
    congr 1
    have hev : L.transform upper q₁ R₀ x₁ =ᶠ[nhds 0] L.transform upper q₂ R₀ x₂ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) L.stateRadius_positive] with u hu
      exact hT' u (by simpa [Metric.mem_ball, dist_zero_right] using hu)
    have := hev.iteratedDeriv_eq m
    simpa [iteratedDeriv_eq_iterate] using this

/-- The lateral fiber coefficients and the inverse fiber change do not depend on the frozen inner modulus or on the
inner clock, as long as the slow profiles they see are the same: same outer modulus, same endpoint, same positive and
ordinary amplitudes, and negative amplitudes and correction matching after division by the inner clock's powers.
From `lateralProfiles_congr` and `lateral_transform_congr` (the coefficients are Taylor coefficients of
the transform; the inverse by `inverse_right` and injectivity). Direct argument. (1) Logarithms: `L.geometry.logarithm upper q₁ R₀` and `… q₂ R₀` are both analytic with derivative
`ζ⁻¹` on the common extended polygon `domain (max q₁ q₂)` (the polygon shrinks as the inner modulus grows), which is
connected, and agree with `Real.log` on the real interval `Icc (max q₁ q₂) R₀` (`radial_logarithm`); so they agree there.
At the inner clocks (`0 < re`, in the polygon) they are the principal logarithm (`lateral_logarithm_eq_log`, PrincipalLog.lean).
Hence `lateralSlowProfiles` at `(x₁.1, ζ, x₁.2.2)` and `(x₂.1, ζ, x₂.2.2)` agree for every `ζ` of the common domain
(`hpos`, `hneg`, `hord`), so do `additiveAEquation` and `additiveALinearSlope`. (2) Graphs: both solve the same equation in
`ζ` with zero data at the same vertex (`graph_equation`, `graph_boundary`) and are bounded by `stateRadius / 16`; their
difference `f` satisfies `‖f' - μ' f‖ ≤ C / ‖ζ‖ ‖f‖` with the diagonal primitive `μ`, so the transport relation along the
comparison path from the vertex (`PathTransport`, `NeighborTransport.lean`, as in `neighbor_graph_complex`,
NeighborComplex.lean) gives `‖f(w)‖ ≤ ‖f(vertex)‖ · … = 0`. (3) Fiber coefficients: along the linearized characteristics
`ζ ↦ T_i(ζ, c_i(ζ))` with `c_i(ζ) = u exp (Λ(ζ) - Λ(w))` (one slope primitive `Λ` serves both, by (1)–(2)) both solve the
lateral equation and agree at the opposite vertex (`fiber_boundary`: `T(vertex, u) = graph + u`), as in
`neighbor_transform_complex` (NeighborTransformComplex.lean) with zero initial difference; this gives equality of the
transforms for small `u`, hence of all coefficients (`taylor_coefficient`) and of the transforms on the fiber disk
(`converges`). (4) Inverses: `inverse_right` and the injectivity of the transform on its disk (`regular`).
Source: `06-additive.tex:193–245,351–364,696–726`. -/
theorem lateral_moduli_congr {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (inv : Bool) (m : ℕ)
    (upper : Bool) {q₁ q₂ R₀ : ℝ} (h₁ : L.geometry.threshold < q₁) (h₁R : 4 * q₁ < R₀)
    (h₂ : L.geometry.threshold < q₂) (h₂R : 4 * q₂ < R₀) {x₁ x₂ : AdditiveLateralPoint S}
    (hx₁ : x₁ ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₁ R₀)
    (hx₂ : x₂ ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₂ R₀)
    (hw : x₁.2.1 = x₂.2.1) (hre₁ : 0 < x₁.1.re) (hre₂ : 0 < x₂.1.re)
    (hpos : ∀ i : Fin (S.slow.count + 1), 0 < additiveSlowWeight S.slow i →
      x₁.2.2 (Fin.castAdd S.ordinaryDimension i) = x₂.2.2 (Fin.castAdd S.ordinaryDimension i))
    (hneg : ∀ i : Fin (S.slow.count + 1), ¬ 0 < additiveSlowWeight S.slow i →
      x₁.2.2 (Fin.castAdd S.ordinaryDimension i) *
          Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log x₁.1) =
        x₂.2.2 (Fin.castAdd S.ordinaryDimension i) *
          Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log x₂.1))
    (hord : ∀ i : Fin S.ordinaryDimension,
      x₁.2.2 (Fin.natAdd (S.slow.count + 1) i) = x₂.2.2 (Fin.natAdd (S.slow.count + 1) i))
    {v : ℂ} (hv : ‖v‖ < L.stateRadius / 8) :
    lateralInnerValue L inv m upper q₁ R₀ x₁ v = lateralInnerValue L inv m upper q₂ R₀ x₂ v := by
  rcases le_total q₁ q₂ with hq | hq
  · exact lateral_moduli_congr_le L inv m upper h₁ h₁R h₂ h₂R hq hx₁ hx₂ hw hre₁ hre₂ hpos hneg hord hv
  · exact (lateral_moduli_congr_le L inv m upper h₂ h₂R h₁ h₁R hq hx₂ hx₁ hw.symm hre₂ hre₁
      (fun i hi => (hpos i hi).symm) (fun i hi => (hneg i hi).symm) (fun i => (hord i).symm) hv).symm

end Hilbert16.AdditiveA
