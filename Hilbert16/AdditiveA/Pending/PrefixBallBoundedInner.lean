import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Bound of the bounded-formal inner function on the middle room
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A function continuous at every point of a compact set is bounded there. -/
private theorem exists_norm_bound_of_continuousAt_on {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] {s : Set α} (hs : IsCompact s) {f : α → E}
    (hf : ∀ x ∈ s, ContinuousAt f x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ s, ‖f x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn fun x hx => (hf x hx).continuousWithinAt
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩

/-- A complex function continuous at the points of the closed ball of radius `3/32` is bounded
there. -/
private theorem exists_norm_bound_small_ball {f : ℂ → ℂ}
    (hf : ∀ θ : ℂ, ‖θ‖ ≤ 3 / 32 → ContinuousAt f θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℂ, ‖θ‖ ≤ 3 / 32 → ‖f θ‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_of_continuousAt_on
    (isCompact_closedBall (0 : ℂ) (3 / 32)) (f := f) fun θ hθ => by
      rw [Metric.mem_closedBall, dist_zero_right] at hθ
      exact hf θ hθ
  refine ⟨M, hM0, fun θ hθ => hM θ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hθ

/-- The unit power `(1 + θ) ^ α` is continuous in `θ` on the closed ball of radius `3/32`. -/
private theorem continuousAt_unitPower_small_ball (α : ℝ) {θ : ℂ} (hθ : ‖θ‖ ≤ 3 / 32) :
    ContinuousAt (fun θ : ℂ => unitPower α θ) θ := by
  have hmem : (1 : ℂ) + θ ∈ Complex.slitPlane :=
    slitPlane_one_add_of_norm_lt_half (lt_of_le_of_lt hθ (by norm_num))
  have hc : ContinuousAt (fun θ : ℂ => (1 : ℂ) + θ) θ := continuousAt_const.add continuousAt_id
  have hlog : ContinuousAt (fun θ : ℂ => Complex.log (1 + θ)) θ := hc.clog hmem
  have hα : ContinuousAt (fun θ : ℂ => (α : ℂ) * Complex.log (1 + θ)) θ :=
    continuousAt_const.mul hlog
  exact hα.cexp

/-- The principal logarithm of `1 + θ` is continuous on the closed ball of radius `3/32`. -/
private theorem continuousAt_log_one_add_small_ball {θ : ℂ} (hθ : ‖θ‖ ≤ 3 / 32) :
    ContinuousAt (fun θ : ℂ => Complex.log (1 + θ)) θ := by
  have hmem : (1 : ℂ) + θ ∈ Complex.slitPlane :=
    slitPlane_one_add_of_norm_lt_half (lt_of_le_of_lt hθ (by norm_num))
  have hc : ContinuousAt (fun θ : ℂ => (1 : ℂ) + θ) θ := continuousAt_const.add continuousAt_id
  exact hc.clog hmem

/- Proof sketch. Let `ρ := additiveOrdRadius X G`; the middle room puts `w := y.2.2` in
`ball (complexify b) (3ρ/2)`, whose closure lies in `additiveGeomOrdDomain X G = ball (2ρ)`. On
`ball (2ρ)` the map `w ↦ X.boundedFormal word sign n' π κ (chartClock0Ord G w) (chartBoundedOrd G w)` is
analytic (`ordinary_clock0_mem_innerRoom_on_geomOrd`, `analyticAt_chartClock0Ord`,
`analyticAt_chartBoundedOrd`, `X.boundedFormal_analytic`, exactly as in the `ordinary` case of the
proof of `analyticOnNhd_additivePrefixValue_of_not_weighted`, `Pending/PrefixValueHolo.lean`), so it is
bounded on the compact `closedBall (complexify b) (3ρ/2)` (`isCompact_closedBall`,
`IsCompact.exists_bound_of_continuousOn`); finitely many `κ = ![κ0, κ1]`, `κ0, κ1 < B`. The other
factors: `‖additiveThetaQ‖ ≤ 3/32`, so `‖unitPower α θ‖ ≤ exp (|α| · 2 ‖θ‖)` (`Complex.norm_exp`,
`‖log (1 + θ)‖ ≤ 2 ‖θ‖`); `unitLogFactorQ` is bounded by `|log A0| + D.backgroundBound + 2` (the target
bound on the backgrounds); `‖y.1 (slotHQ m)‖ ≤ ‖y.1‖`; `‖additiveSmallArgs … 2‖ ≤ 3/4 X.radius`. So
`‖f y‖ ≤ M (1 + ‖y.1‖)^B` with `c := B`. Source: `06-additive.tex:1385–1434`. -/
/-- The bounded-formal inner function of an ordinary inner clock grows at most polynomially in
the slots on the middle room. Source: `06-additive.tex:1385–1434`. -/
theorem exists_additiveBoundedInner_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hv : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℕ) (vExp B : ℕ) :
    ∃ M c : ℝ, 0 ≤ M ∧ 0 ≤ c ∧ ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
      (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G →
      ‖additiveBoundedInner hmodel X G word sign n' π vExp B y‖ ≤ M * (1 + ‖y.1‖) ^ c := by
  classical
  have hρ : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  have hKsub : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
      additiveGeomOrdDomain X G := by
    intro w hw
    have hw' : dist w (complexify b) ≤ 3 / 2 * additiveOrdRadius X G := hw
    show dist w (complexify b) < 2 * additiveOrdRadius X G
    linarith
  have hKc : IsCompact (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) :=
    isCompact_closedBall _ _
  have hwd : ∀ w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G),
      w ∈ (additiveChartExtension G).domain ∧ w ∈ (additiveChartData G).clock0.domain ∧
        chartBoundedOrd G w ∈ X.room ∧
        ∀ idx : Fin a, w ∈ ((additiveChartData G).bounded idx).domain := by
    intro w hw
    have htarget := additiveGeomOrdDomain_subset_target X G (hKsub hw)
    exact ⟨htarget.1.1.1.1.1, htarget.1.1.1.1.2, htarget.1.2,
      fun idx => Set.mem_iInter.mp htarget.1.1.2 idx⟩
  -- analyticity of the bounded formal terms on the closed ball of ordinary parts
  have hbfA : ∀ (κ : Fin 2 → ℕ) (w : ComplexSpace n),
      w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) →
      AnalyticAt ℂ (fun w => X.boundedFormal word sign n' π κ (chartClock0Ord G w)
        (chartBoundedOrd G w)) w := by
    intro κ w hw
    obtain ⟨-, hc0, hroom, hbi⟩ := hwd w hw
    have hqv : AnalyticAt ℂ (chartClock0Ord G) w := analyticAt_chartClock0Ord G hc0
    have hbnd : AnalyticAt ℂ (chartBoundedOrd G) w := analyticAt_chartBoundedOrd G hbi
    have hq_in := (ordinary_clock0_mem_innerRoom_on_geomOrd X G hv sign (hKsub hw)).1
    have hbf := X.boundedFormal_analytic word sign n' π κ
      (chartClock0Ord G w, chartBoundedOrd G w) ⟨hq_in, hroom⟩
    exact analyticAt_comp_of (hqv.prod hbnd) hbf
  have hbfB : ∀ κ0 κ1 : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G),
        ‖X.boundedFormal word sign n' π ![κ0, κ1] (chartClock0Ord G w)
          (chartBoundedOrd G w)‖ ≤ M := by
    intro κ0 κ1
    exact exists_norm_bound_of_continuousAt_on hKc fun w hw =>
      (hbfA ![κ0, κ1] w hw).continuousAt
  choose Mbf hMbf0 hMbf using hbfB
  obtain ⟨Mbg, hMbg0, hMbg⟩ := exists_norm_bound_of_continuousAt_on hKc
    (f := fun w : ComplexSpace n =>
      (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G))
    fun w hw => ((additiveChartExtension G).background_analytic
      (additiveOuterLeadNode hmodel G) w (hwd w hw).1).continuousAt
  obtain ⟨Mα, hMα0, hMα⟩ := exists_norm_bound_small_ball
    (f := fun θ : ℂ => unitPower ((π.1 : ℝ) / (X.denominator : ℝ)) θ)
    fun θ hθ => continuousAt_unitPower_small_ball _ hθ
  obtain ⟨Mu, hMu0, hMu⟩ := exists_norm_bound_small_ball
    (f := fun θ : ℂ => unitPower (-1 / (X.denominator : ℝ)) θ)
    fun θ hθ => continuousAt_unitPower_small_ball _ hθ
  obtain ⟨Mlog, hMlog0, hMlog⟩ := exists_norm_bound_small_ball
    (f := fun θ : ℂ => Complex.log (1 + θ)) fun θ hθ => continuousAt_log_one_add_small_ball hθ
  -- bound of the unit logarithmic factor on the middle room
  have hLbound : ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
      (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G →
      ‖unitLogFactorQ hmodel G (y.1, y.2.2)‖ ≤
        ‖((Real.log (additiveOuterLeadCoeff hmodel G) : ℝ) : ℂ)‖ + Mbg + Mlog := by
    intro y hy
    unfold additiveGeomMidRoom at hy
    obtain ⟨hw, hθQ, -, -⟩ := hy
    have hwK : y.2.2 ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) :=
      Metric.ball_subset_closedBall hw
    have h1 : ‖(additiveChartExtension G).background y.2.2 (additiveOuterLeadNode hmodel G)‖
        ≤ Mbg := hMbg y.2.2 hwK
    have h2 : ‖Complex.log (1 + additiveThetaQ hmodel G (y.1, y.2.2))‖ ≤ Mlog :=
      hMlog _ hθQ
    unfold unitLogFactorQ
    dsimp only
    have h3 := norm_add_le ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
      (additiveChartExtension G).background y.2.2 (additiveOuterLeadNode hmodel G))
      (Complex.log (1 + additiveThetaQ hmodel G (y.1, y.2.2)))
    have h4 := norm_add_le (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ)
      ((additiveChartExtension G).background y.2.2 (additiveOuterLeadNode hmodel G))
    linarith
  obtain ⟨ML, hML0, hML⟩ : ∃ ML : ℝ, 0 ≤ ML ∧ ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
      (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G →
      ‖unitLogFactorQ hmodel G (y.1, y.2.2)‖ ≤ ML :=
    ⟨‖((Real.log (additiveOuterLeadCoeff hmodel G) : ℝ) : ℂ)‖ + Mbg + Mlog,
      add_nonneg (add_nonneg (norm_nonneg _) hMbg0) hMlog0, fun y hy => hLbound y hy⟩
  have hSum0 : 0 ≤ ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B, Mbf κ0 κ1 :=
    Finset.sum_nonneg fun κ0 _ => Finset.sum_nonneg fun κ1 _ => hMbf0 κ0 κ1
  have hQ1 : (1 : ℝ) ≤ max Mu 1 := le_max_right _ _
  have hR1 : (1 : ℝ) ≤ max (3 / 4 * X.radius) 1 := le_max_right _ _
  refine ⟨Mα * ML ^ vExp * (∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B, Mbf κ0 κ1) *
      ((max Mu 1) ^ B * (max (3 / 4 * X.radius) 1) ^ B), (B : ℝ),
    mul_nonneg (mul_nonneg (mul_nonneg hMα0 (pow_nonneg hML0 _)) hSum0)
      (mul_nonneg (pow_nonneg (zero_le_one.trans hQ1) _) (pow_nonneg (zero_le_one.trans hR1) _)),
    Nat.cast_nonneg B, ?_⟩
  intro y hy
  rw [Real.rpow_natCast]
  have hy0 := hy
  unfold additiveGeomMidRoom at hy0
  obtain ⟨hw, hθQ, -, hsm⟩ := hy0
  have hwK : y.2.2 ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) :=
    Metric.ball_subset_closedBall hw
  -- the unit prefactor
  have hPb : ‖boundedPrefactorUnit hmodel X G π.1 vExp (y.1, y.2.2)‖ ≤ Mα * ML ^ vExp := by
    unfold boundedPrefactorUnit
    dsimp only
    rw [norm_mul, norm_pow]
    have h1 : ‖unitPower ((π.1 : ℝ) / (X.denominator : ℝ))
        (additiveThetaQ hmodel G (y.1, y.2.2))‖ ≤ Mα := hMα _ hθQ
    have h2 : ‖unitLogFactorQ hmodel G (y.1, y.2.2)‖ ≤ ML := hML y hy
    exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 vExp) (by positivity) hMα0
  -- the bounded sum, with polynomial growth in the slot `y.1 (slotHQ m)`
  have hSumBound : ‖∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
      X.boundedFormal word sign n' π ![κ0, κ1] (chartClock0Ord G y.2.2)
        (chartBoundedOrd G y.2.2) *
        (y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ))
          (additiveThetaQ hmodel G (y.1, y.2.2))) ^ κ0 *
        (additiveSmallArgs hmodel X G (y.1, y.2.2) 2) ^ κ1‖ ≤
      (∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B, Mbf κ0 κ1) *
        (((1 + ‖y.1‖) * max Mu 1) ^ B * (max (3 / 4 * X.radius) 1) ^ B) := by
    have hA1 : (1 : ℝ) ≤ (1 + ‖y.1‖) * max Mu 1 :=
      one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg y.1]) hQ1
    have hX1 : ‖y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ))
        (additiveThetaQ hmodel G (y.1, y.2.2))‖ ≤ (1 + ‖y.1‖) * max Mu 1 := by
      rw [norm_mul]
      have hs : ‖y.1 (slotHQ m)‖ ≤ 1 + ‖y.1‖ :=
        (norm_le_pi_norm y.1 (slotHQ m)).trans (by linarith [norm_nonneg y.1])
      have hu : ‖unitPower (-1 / (X.denominator : ℝ))
          (additiveThetaQ hmodel G (y.1, y.2.2))‖ ≤ max Mu 1 :=
        (hMu _ hθQ).trans (le_max_left _ _)
      exact mul_le_mul hs hu (norm_nonneg _) (by linarith [norm_nonneg y.1])
    have hY1 : ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 2‖ ≤ max (3 / 4 * X.radius) 1 :=
      ((norm_le_pi_norm (additiveSmallArgs hmodel X G (y.1, y.2.2)) 2).trans hsm).trans
        (le_max_left _ _)
    simp only [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ0 hκ0 =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ1 hκ1 => ?_))
    have hκ0' : κ0 ≤ B := (Finset.mem_range.mp hκ0).le
    have hκ1' : κ1 ≤ B := (Finset.mem_range.mp hκ1).le
    have hbf : ‖X.boundedFormal word sign n' π ![κ0, κ1] (chartClock0Ord G y.2.2)
        (chartBoundedOrd G y.2.2)‖ ≤ Mbf κ0 κ1 := hMbf κ0 κ1 y.2.2 hwK
    have hXp : ‖y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ))
        (additiveThetaQ hmodel G (y.1, y.2.2))‖ ^ κ0 ≤ ((1 + ‖y.1‖) * max Mu 1) ^ B :=
      (pow_le_pow_left₀ (norm_nonneg _) hX1 κ0).trans (pow_le_pow_right₀ hA1 hκ0')
    have hYp : ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 2‖ ^ κ1 ≤
        (max (3 / 4 * X.radius) 1) ^ B :=
      (pow_le_pow_left₀ (norm_nonneg _) hY1 κ1).trans (pow_le_pow_right₀ hR1 hκ1')
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have key := mul_le_mul (mul_le_mul hbf hXp (by positivity) (hMbf0 κ0 κ1))
      hYp (by positivity)
      (mul_nonneg (hMbf0 κ0 κ1) (pow_nonneg (zero_le_one.trans hA1) _))
    exact key.trans (le_of_eq (mul_assoc _ _ _))
  unfold additiveBoundedInner
  rw [norm_mul]
  refine (mul_le_mul hPb hSumBound (norm_nonneg _) (mul_nonneg hMα0 (pow_nonneg hML0 _))).trans
    (le_of_eq ?_)
  rw [mul_pow]
  ring

end Hilbert16.AdditiveA
