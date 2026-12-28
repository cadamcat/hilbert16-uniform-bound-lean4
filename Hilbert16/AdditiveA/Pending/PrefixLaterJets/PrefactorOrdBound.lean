import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Bounds of the ordinary prefactor factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A logarithmic choice factor is analytic at each point of the chart domain. -/
private lemma analyticAt_logChoiceOrd_geom (E : FlagChartExtension D) (uLead : Fin m)
    (o : Option (Fin m)) {w : ComplexSpace n} (hw : w ∈ E.domain) :
    AnalyticAt ℂ (fun z => logChoiceOrd E uLead z o) w := by
  cases o with
  | none => exact analyticAt_const
  | some v =>
    by_cases hv : F.coefficient uLead v ≠ 0
    · have heq : (fun z : ComplexSpace n => logChoiceOrd E uLead z (some v)) =
          fun z => (F.coefficient uLead v : ℂ) * Complex.exp (E.background z v) := by
        funext z
        simp [logChoiceOrd, hv]
      rw [heq]
      exact analyticAt_const.mul (E.background_analytic v w hw).cexp
    · have heq : (fun z : ComplexSpace n => logChoiceOrd E uLead z (some v)) =
          fun _ => 0 := by
        funext z
        simp [logChoiceOrd, hv]
      rw [heq]
      exact analyticAt_const

/-- The bounded prefactor is analytic at each point of the ordinary geometric domain. -/
private lemma analyticAt_boundedPrefactorOrd_geom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (n' : ℕ) (bpow : ℤ) {fpow : ℕ} (δ : Fin fpow → Option (Fin m)) {w : ComplexSpace n}
    (hw : w ∈ additiveGeomOrdDomain X G) :
    AnalyticAt ℂ (boundedPrefactorOrd hmodel X G n' bpow δ) w := by
  let E := additiveChartExtension G
  have htarget := additiveGeomOrdDomain_subset_target X G hw
  have hE : w ∈ E.domain := htarget.1.1.1.1.1
  have hc0 : w ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
  have hc1 : w ∈ (additiveChartData G).clock1.domain := htarget.1.1.1.2
  have h1 : AnalyticAt ℂ
      (fun z => Complex.exp (-(n' : ℂ) * (chartClock1Ord G z - chartClock0Ord G z))) w :=
    (analyticAt_const.mul ((analyticAt_chartClock1Ord G hc1).sub
      (analyticAt_chartClock0Ord G hc0))).cexp
  have h2 : AnalyticAt ℂ
      (fun z => Complex.exp (((bpow : ℂ) / (X.denominator : ℂ)) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          E.background z (additiveOuterLeadNode hmodel G)))) w :=
    (analyticAt_const.mul (analyticAt_const.add
      (E.background_analytic (additiveOuterLeadNode hmodel G) w hE))).cexp
  have hp : AnalyticAt ℂ
      (fun z => ∏ t : Fin fpow, logChoiceOrd E (additiveOuterLeadNode hmodel G) z (δ t)) w :=
    Finset.analyticAt_fun_prod _ fun t _ =>
      analyticAt_logChoiceOrd_geom E _ (δ t) hE
  exact (h1.mul h2).mul hp

/-- The large prefactor is analytic at each point of the ordinary geometric domain. -/
private lemma analyticAt_largePrefactorOrd_geom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)) {w : ComplexSpace n}
    (hw : w ∈ additiveGeomOrdDomain X G) :
    AnalyticAt ℂ (largePrefactorOrd hmodel X G r0 n' π γ δ) w := by
  let E := additiveChartExtension G
  have htarget := additiveGeomOrdDomain_subset_target X G hw
  have hE : w ∈ E.domain := htarget.1.1.1.1.1
  have hc0 : w ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
  have hc1 : w ∈ (additiveChartData G).clock1.domain := htarget.1.1.1.2
  have h1 : AnalyticAt ℂ
      (fun z => Complex.exp (-(n' : ℂ) * (chartClock1Ord G z - chartClock0Ord G z))) w :=
    (analyticAt_const.mul ((analyticAt_chartClock1Ord G hc1).sub
      (analyticAt_chartClock0Ord G hc0))).cexp
  have h2 : AnalyticAt ℂ
      (fun z => Complex.exp (((π.1 : ℂ) / (X.denominator : ℂ)) *
        ((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
          E.background z (primaryLead (G.primary r0))))) w :=
    (analyticAt_const.mul (analyticAt_const.add
      (E.background_analytic (primaryLead (G.primary r0)) w hE))).cexp
  have h3 : AnalyticAt ℂ
      (fun z => Complex.exp (((π.2.1 : ℂ) / (X.denominator : ℂ)) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          E.background z (additiveOuterLeadNode hmodel G)))) w :=
    (analyticAt_const.mul (analyticAt_const.add
      (E.background_analytic (additiveOuterLeadNode hmodel G) w hE))).cexp
  have hp1 : AnalyticAt ℂ
      (fun z => ∏ t : Fin π.2.2.1, logChoiceOrd E (primaryLead (G.primary r0)) z (γ t)) w :=
    Finset.analyticAt_fun_prod _ fun t _ =>
      analyticAt_logChoiceOrd_geom E _ (γ t) hE
  have hp2 : AnalyticAt ℂ
      (fun z => ∏ t : Fin π.2.2.2, logChoiceOrd E (additiveOuterLeadNode hmodel G) z (δ t)) w :=
    Finset.analyticAt_fun_prod _ fun t _ =>
      analyticAt_logChoiceOrd_geom E _ (δ t) hE
  exact (((h1.mul h2).mul h3).mul hp1).mul hp2

/-- A function analytic on a ball of radius `R` is bounded on the closed ball of radius `r < R`
about the same centre, with a nonnegative bound. -/
private lemma exists_bound_ball_of_analytic_geom {N : ℕ} {f : ComplexSpace N → ℂ}
    {c : ComplexSpace N} {r R : ℝ} (hrR : r < R)
    (hf : ∀ w ∈ Metric.ball c R, AnalyticAt ℂ f w) :
    ∃ Ko : ℝ, 0 ≤ Ko ∧ ∀ w ∈ Metric.ball c r, ‖f w‖ ≤ Ko := by
  have hcont : ContinuousOn f (Metric.closedBall c r) := fun w hw =>
    (hf w (Metric.closedBall_subset_ball hrR hw)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hcont
  exact ⟨max C 0, le_max_right _ _, fun w hw =>
    (hC w (Metric.ball_subset_closedBall hw)).trans (le_max_left _ _)⟩

/-- The ordinary factors of the bounded and the large prefactors are bounded on the ball of radius
`3/2` times the ordinary radius.

Proof sketch: `boundedPrefactorOrd`, `largePrefactorOrd` (`PrefixShifts.lean:2527–2546,2510–2525`) are
products of exponentials of the chart backgrounds and of the ordinary clock parts and of
`logChoiceOrd` factors, analytic on `additiveGeomOrdDomain X G = ball (2ρ)` (the analyticity is the
ordinary part of the private `analyticOnNhd_boundedPrefactorOrd_shift` / `…largePrefactorOrd_shift`,
`Pending/PrefixValueHolo.lean:17,82`; backgrounds `E.background_analytic`, clocks `analyticAt_chartClock0Ord`,
`analyticAt_chartClock1Ord`, domains from `additiveGeomOrdDomain_subset_target`); continuous on the compact
`closedBall (complexify b) (3/2 ρ)` (`ρ > 0`), hence bounded (`IsCompact.exists_bound_of_continuousOn`).
Source: `06-additive.tex:1173–1196`. -/
theorem prefactorOrd_bounds (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (n' : ℕ) :
    (∀ (bpow : ℤ) (fpow : ℕ) (δ : Fin fpow → Option (Fin m)), ∃ Ko : ℝ, 0 ≤ Ko ∧
      ∀ w ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G),
        ‖boundedPrefactorOrd hmodel X G n' bpow δ w‖ ≤ Ko) ∧
    (∀ (r0 : Fin G.primaryCount) (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m))
      (δ : Fin π.2.2.2 → Option (Fin m)), ∃ Ko : ℝ, 0 ≤ Ko ∧
      ∀ w ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G),
        ‖largePrefactorOrd hmodel X G r0 n' π γ δ w‖ ≤ Ko) := by
  have hρ : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  have hrR : 3 / 2 * additiveOrdRadius X G < 2 * additiveOrdRadius X G := by linarith
  constructor
  · intro bpow fpow δ
    exact exists_bound_ball_of_analytic_geom hrR
      (fun w hw => analyticAt_boundedPrefactorOrd_geom hmodel X G n' bpow δ hw)
  · intro r0 π γ δ
    exact exists_bound_ball_of_analytic_geom hrR
      (fun w hw => analyticAt_largePrefactorOrd_geom hmodel X G r0 n' π γ δ hw)

end Hilbert16.AdditiveA
