import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallArguments
import Hilbert16.AdditiveA.Pending.PrefixBallCauchy
import Hilbert16.AdditiveA.Pending.PrefixBallPointMotion
import Hilbert16.AdditiveA.Pending.PrefixBallRoomStable
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.AnalyticBallRealDerivatives
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowAnalyticGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowJetBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowProductGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BoundedFringeUnitBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BoundedPrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ChargeSeriesNorm
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.DoubleBinAnalyticGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FiniteBinGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenDoubleFormalBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenInnerFormalBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenOuterFringeBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.HolomorphicScaleBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.InnerClockMotion
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.InnerInverseAnchor
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.InnerRoomMargin
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorUnitBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OptimalGevreySum
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.PlanInputOrdinaryRoom
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RetainedLogMotion
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ShiftedOrdinaryAnalyticGrowth
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-!
# Scale bounds of the bin-weighted prefix values, first part (local polydiscs and frozen anchors)

The bin-weighted prefix values `additivePrefixValue` on the weighted bands after the lead
(`additiveWeightedBand`) and the explicit shift monomials have independent jets of logarithmic
size affine in a common bound for the retained scales: `additivePrefix_weightedScaleBound` and
`additivePrefix_shiftScaleBound`. The weighted room growth (`Pending/PrefixRoomGrowthWeighted.lean`)
and the column structure (`Pending/PrefixColumnStructure.lean`) use them.
Source: `06-additive.tex:1209–1300,1436–1550`; `07-regular.tex:459–477,528–557`;
`04-calculus.tex:280–313`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Shift monomials and their independent jets have logarithmic growth affine in a common
bound for the retained real parts and logarithmic scale sizes. The local radius comes from
retained-scale motion; the exponential itself uses only the retained real parts.
Source: `06-additive.tex:1211–1252,1534–1550`; `04-calculus.tex:280–313`. -/
theorem additivePrefix_shiftScaleBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (j : ℕ) (ν : Space m) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ x₀ : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
      ∀ t : ℝ, 0 ≤ t →
      (∀ l : Fin m, j ≤ l.val →
        ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
      (∀ l : Fin m, j ≤ l.val →
        |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        logPlusNorm (complexIndependentJet w (flagShiftFrom (additiveChartExtension G) j ν) x₀) ≤
          A + B * t := by
  classical
  obtain ⟨C₀, hC₀, hmotion⟩ := additiveGeom_point_motion hmodel X G
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  let S : ℝ := ∑ l : Fin m, |ν l|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let A : ℝ := S + (N : ℝ) * (Real.log ((N : ℝ) + 1) +
    ((m : ℝ) + 1) * Real.log C₀)
  let B : ℝ := S + (N : ℝ) * ((m : ℝ) + 1)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg hS (mul_nonneg (Nat.cast_nonneg N)
      (add_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]))
        (mul_nonneg (by positivity) (Real.log_nonneg hC₀))))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A, B, hA, hB, ?_⟩
  intro x₀ hord t ht hscales hre w hw
  let W : ℝ := Real.exp t
  have hW : 1 ≤ W := Real.one_le_exp ht
  let r : ℝ := 1 / (C₀ * W) ^ (m + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  let f := flagShiftFrom (additiveChartExtension G) j ν
  have hmove : ∀ x ∈ Metric.ball x₀ r,
      complexOrdinaryPart x ∈ (additiveChartExtension G).domain ∧
      ∀ l : Fin m, j ≤ l.val →
        ‖flagScales (additiveChartExtension G) x l -
          flagScales (additiveChartExtension G) x₀ l‖ ≤ 1 := by
    intro x hx
    have hxnorm : ‖x - x₀‖ < 1 / (C₀ * W) ^ (m + 1) := by
      simpa only [r, dist_eq_norm] using Metric.mem_ball.mp hx
    have h := hmotion j W 1 hW zero_lt_one le_rfl x₀ x hord hscales hxnorm
    refine ⟨?_, h.2.2.1⟩
    have hball : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G := by
      apply Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) h.1
    exact (additiveGeomOrdDomain_subset_target X G hball).1.1.1.1.1
  have hana : AnalyticOnNhd ℂ f (Metric.ball x₀ r) := by
    intro x hx
    exact analyticAt_flagShiftFrom_local _ _ _ (hmove x hx).1
  have hbnd : ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ Real.exp (S * (t + 1)) := by
    intro x hx
    have hreal : ∀ l : Fin m, j ≤ l.val →
        |(flagScales (additiveChartExtension G) x l).re| ≤ t + 1 := by
      intro l hl
      have hdiff := (Complex.abs_re_le_norm
        (flagScales (additiveChartExtension G) x l -
          flagScales (additiveChartExtension G) x₀ l)).trans ((hmove x hx).2 l hl)
      have htri := abs_add_le
        ((flagScales (additiveChartExtension G) x l).re -
          (flagScales (additiveChartExtension G) x₀ l).re)
        (flagScales (additiveChartExtension G) x₀ l).re
      simp only [Complex.sub_re] at hdiff
      rw [sub_add_cancel] at htri
      linarith [hre l hl]
    dsimp [f, flagShiftFrom]
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      (-(∑ l : Fin m, if j ≤ l.val then
          (ν l : ℂ) * flagScales (additiveChartExtension G) x l else 0)).re =
          ∑ l : Fin m, if j ≤ l.val then
            -(ν l * (flagScales (additiveChartExtension G) x l).re) else 0 := by
        rw [Complex.neg_re]
        change -(Complex.reCLM (∑ l : Fin m, if j ≤ l.val then
          (ν l : ℂ) * flagScales (additiveChartExtension G) x l else 0)) = _
        rw [map_sum]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro l _
        split_ifs <;> simp
      _ ≤ ∑ l : Fin m, |ν l| * (t + 1) := by
        apply Finset.sum_le_sum
        intro l _
        split_ifs with hl
        · exact (neg_le_abs _).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hreal l hl) (abs_nonneg _))
        · positivity
      _ = S * (t + 1) := by rw [Finset.sum_mul]
  let δ : ℝ := r / ((N : ℝ) + 1)
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hcenter : x₀ ∈ Metric.ball x₀ (r - (w.length : ℝ) * δ) := by
    rw [Metric.mem_ball, dist_self]
    have hlt : (w.length : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hw
    have hmul : (w.length : ℝ) * δ < r := by
      dsimp [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith [mul_lt_mul_of_pos_right hlt hr]
    linarith
  have hcauchy := complexIndependentJet_bound_of_ball_local hana hbnd w hδ hcenter
  have hinv : 1 / δ = ((N : ℝ) + 1) * (C₀ * W) ^ (m + 1) := by
    dsimp [δ, r]; field_simp
  have hinvOne : 1 ≤ 1 / δ := by
    rw [hinv]
    exact one_le_mul_of_one_le_of_one_le
      (by linarith [Nat.cast_nonneg (α := ℝ) N])
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC₀ hW))
  have hjet : ‖complexIndependentJet w f x₀‖ ≤
      Real.exp (S * (t + 1)) * (((N : ℝ) + 1) * (C₀ * W) ^ (m + 1)) ^ N := by
    have heq : Real.exp (S * (t + 1)) / δ ^ w.length =
        Real.exp (S * (t + 1)) * (1 / δ) ^ w.length := by rw [one_div_pow]; ring
    rw [heq] at hcauchy
    exact hcauchy.trans (mul_le_mul_of_nonneg_left
      (by rw [← hinv]; exact pow_le_pow_right₀ hinvOne hw) (Real.exp_nonneg _))
  have hone : 1 ≤ Real.exp (S * (t + 1)) *
      (((N : ℝ) + 1) * (C₀ * W) ^ (m + 1)) ^ N :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (one_le_pow₀ (by rw [← hinv]; exact hinvOne))
  have hlog := Real.log_le_log (by positivity : 0 < max 1 ‖complexIndependentJet w f x₀‖)
    (max_le hone hjet)
  have hlog_rhs : Real.log (Real.exp (S * (t + 1)) *
      (((N : ℝ) + 1) * (C₀ * W) ^ (m + 1)) ^ N) = A + B * t := by
    dsimp [W, A, B]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp]
    push_cast
    ring
  exact hlog.trans_eq hlog_rhs

/-- A uniform bound on the moving early-coordinate polydiscs gives a uniform
exponential bound for the extracted functions on the original balls. The
coefficient functions may vary with a frozen anchor: only their analytic and
norm bounds on those local polydiscs enter the constants.
Source: `06-additive.tex:1209–1300`; `07-regular.tex:478–509,528–557`. -/
theorem paramExtract_localBall_bound {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (ρ ε M Y c : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) (hM : 0 ≤ M)
    (hY : 1 ≤ Y) (hc : 0 ≤ c) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 ≤ C ∧
      ∀ (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
        (g : ComplexSpace (n + k) → ℂ) (t : ℝ) (x₀ : ComplexSpace (n + k)), 0 ≤ t →
        (∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
          complexOrdinaryPart x ∈ P.ordinaryDomain ∧ AnalyticAt ℂ g x) →
        (∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
          ∀ v : Fin P.count → ℂ, (∀ u, ¬ P.Early j u → v u = 0) →
            ‖v‖ ≤ ε * Real.exp (-(c * t)) →
            AnalyticAt ℂ f ((P.pointAt j x).1 + v, (g x, complexOrdinaryPart x)) ∧
              ‖f ((P.pointAt j x).1 + v, (g x, complexOrdinaryPart x))‖ ≤ M * Real.exp (c * t)) →
        (∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))), ∀ u,
          ‖P.shifted j u x‖ ≤ Y * Real.exp (c * t)) →
        AnalyticOnNhd ℂ (paramExtract P f g j hj α)
          (Metric.ball x₀ (ρ * Real.exp (-(c * t)))) ∧
        ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
          ‖paramExtract P f g j hj α x‖ ≤ K * Real.exp (C * t) := by
  classical
  let S := matchingFinset P j hj α
  let degree (β : Fin P.count → ℕ) : ℕ := ∑ u, β u
  let Q : ℕ := S.sup degree
  let a (β : Fin P.count → ℕ) : ℝ :=
    M * ((degree β : ℝ) + 1) ^ degree β * (Y / ε) ^ degree β
  let K : ℝ := max 1 (∑ β ∈ S, a β)
  let C : ℝ := (2 * (Q : ℝ) + 1) * c
  have ha : ∀ β, 0 ≤ a β := by intro β; dsimp [a]; positivity
  refine ⟨K, C, le_max_left _ _, by dsimp [C]; positivity, ?_⟩
  intro f g t x₀ ht hlocal hpoly hshift
  have hδ : 0 < ε * Real.exp (-(c * t)) := mul_pos hε (Real.exp_pos _)
  constructor
  · intro x hx
    apply analyticAt_paramExtract P (f := f) (U := {y | AnalyticAt ℂ f y})
      (fun _ h => h) j hj α (hlocal x hx).1 (hlocal x hx).2
    change AnalyticAt ℂ f ((P.pointAt j x).1, (g x, complexOrdinaryPart x))
    simpa only [add_zero] using
      (hpoly x hx 0 (by simp) (by simpa using hδ.le)).1
  intro x hx
  unfold paramExtract
  change ‖∑ β ∈ S, _‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ β ∈ S,
      ‖smallTaylorCoeffParam f ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) β *
        ∏ u, P.shifted j u x ^ β u‖ ≤ a β * Real.exp (C * t) := by
    intro β hβ
    have hmatch : P.Matches j hj α β := (Finset.mem_filter.mp hβ).2
    have hcoef := norm_smallTaylorCoeffParam_le f
      ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) (P.Early j) hδ
      (fun v hv hvδ => (hpoly x hx v hv hvδ).1)
      (fun v hv hvδ => (hpoly x hx v hv hvδ).2) β hmatch.1
    have hprod : ‖∏ u, P.shifted j u x ^ β u‖ ≤
        (Y * Real.exp (c * t)) ^ degree β := by
      rw [norm_prod]
      calc
        _ = ∏ u, ‖P.shifted j u x‖ ^ β u := by simp only [norm_pow]
        _ ≤ ∏ u, (Y * Real.exp (c * t)) ^ β u :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun u _ => pow_le_pow_left₀ (norm_nonneg _) (hshift x hx u) _)
        _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
    have hnorm : ‖smallTaylorCoeffParam f
        ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) β *
          ∏ u, P.shifted j u x ^ β u‖ ≤
        M * Real.exp (c * t) * ((degree β : ℝ) + 1) ^ degree β /
          (ε * Real.exp (-(c * t))) ^ degree β *
          (Y * Real.exp (c * t)) ^ degree β := by
      rw [norm_mul]
      convert mul_le_mul hcoef hprod (norm_nonneg _) (by positivity) using 1 <;>
        simp only [degree, Nat.cast_sum]
    have heq : M * Real.exp (c * t) * ((degree β : ℝ) + 1) ^ degree β /
          (ε * Real.exp (-(c * t))) ^ degree β *
          (Y * Real.exp (c * t)) ^ degree β =
        a β * Real.exp (((2 * (degree β : ℝ) + 1) * c) * t) := by
      have hden : (ε * Real.exp (-(c * t))) ^ degree β =
          ε ^ degree β * Real.exp (-((degree β : ℝ) * c * t)) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
      have hpow : (Y * Real.exp (c * t)) ^ degree β =
          Y ^ degree β * Real.exp ((degree β : ℝ) * c * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
      rw [hden, hpow]
      calc
        _ = a β * ((Real.exp (c * t) /
            Real.exp (-((degree β : ℝ) * c * t))) *
              Real.exp ((degree β : ℝ) * c * t)) := by
          dsimp [a]
          rw [div_pow]
          ring
        _ = _ := by
          rw [← Real.exp_sub, ← Real.exp_add]
          congr 2
          ring
    have hdeg : degree β ≤ Q := Finset.le_sup (f := degree) hβ
    have hexp : Real.exp (((2 * (degree β : ℝ) + 1) * c) * t) ≤ Real.exp (C * t) := by
      apply Real.exp_le_exp.mpr
      dsimp [C]
      gcongr
    exact hnorm.trans (heq.trans_le (mul_le_mul_of_nonneg_left hexp (ha β)))
  calc
    _ ≤ ∑ β ∈ S, a β * Real.exp (C * t) := Finset.sum_le_sum hterm
    _ = (∑ β ∈ S, a β) * Real.exp (C * t) := (Finset.sum_mul _ _ _).symm
    _ ≤ K * Real.exp (C * t) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Uniform moving polydiscs in the middle presentation room, with a prescribed
tolerance for the motion of the retained scales and ordinary factors.
Source: `07-regular.tex:478–509,528–557`; `06-additive.tex:1436–1450`. -/
theorem additiveGeom_localPolydisc (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (j : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ ε Y c : ℝ, 0 < ρ ∧ 0 < ε ∧ 1 ≤ Y ∧ 0 ≤ c ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ x₀ : ComplexSpace (n + k),
        x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j →
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
          complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ∧
          ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ δ ∧
          (∀ l : Fin m, j ≤ l.val →
            ‖flagScales (additiveChartExtension G) x l -
              flagScales (additiveChartExtension G) x₀ l‖ ≤ δ) ∧
          (∀ u, ‖additiveGeomFactor hmodel X G u (complexOrdinaryPart x) -
            additiveGeomFactor hmodel X G u (complexOrdinaryPart x₀)‖ ≤ δ) ∧
          (∀ u, ‖(additiveGeomPresentation hmodel X G).shifted j u x‖ ≤
            Y * Real.exp (c * t)) ∧
          ∀ v : Fin (5 + 6 * m) → ℂ, ‖v‖ ≤ ε * Real.exp (-(c * t)) →
            (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
              complexOrdinaryPart x) ∈ additiveGeomMidRoom hmodel X G := by
  classical
  let P := additiveGeomPresentation hmodel X G
  obtain ⟨C₀, hC₀, hmotion⟩ := additiveGeom_point_motion hmodel X G
  obtain ⟨c₁, κ, hc₁, hκ, hargs⟩ := additiveGeom_argument_motion hmodel X G j
  obtain ⟨η₀, hη₀, hstable⟩ := additiveGeom_room_stability hmodel X G
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  let η := min 1 (min δ (η₀ / 2))
  have hηpos : 0 < η := lt_min zero_lt_one (lt_min hδ (half_pos hη₀))
  have hηone : η ≤ 1 := min_le_left _ _
  have hηδ : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hη₀bound : 2 * η ≤ η₀ := by
    have h := (min_le_right 1 (min δ (η₀ / 2))).trans (min_le_right δ (η₀ / 2))
    change η ≤ η₀ / 2 at h
    linarith
  let ε := η / κ ^ 4
  let ρ := ε / C₀ ^ (m + 1)
  let c := 4 * c₁ + ((m : ℝ) + 1)
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  have hρpos : 0 < ρ := by dsimp [ρ]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc₁c : c₁ ≤ c := by dsimp [c]; linarith
  refine ⟨ρ, ε, κ, c, hρpos, hεpos, hκ, hc, ?_⟩
  intro t ht x₀ hx₀ hord hscales hre x hx
  let Y := κ * Real.exp (c₁ * t)
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hκ
    (Real.one_le_exp (mul_nonneg hc₁ ht))
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  let e := η / Y ^ 4
  have hepos : 0 < e := by dsimp [e]; positivity
  have heη : e ≤ η := by
    dsimp [e]
    exact div_le_self hηpos.le (one_le_pow₀ hY)
  have heone : e ≤ 1 := heη.trans hηone
  have heδ : e ≤ δ := heη.trans hηδ
  have hYpow : Y ^ 4 = κ ^ 4 * Real.exp (4 * c₁ * t) := by
    dsimp [Y]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hCWpow : (C₀ * Real.exp t) ^ (m + 1) =
      C₀ ^ (m + 1) * Real.exp (((m : ℝ) + 1) * t) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_cast
  have hdenexp : Real.exp (4 * c₁ * t) * Real.exp (((m : ℝ) + 1) * t) =
      Real.exp (c * t) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [c]
    ring
  have hradeq : e / (C₀ * Real.exp t) ^ (m + 1) =
      ρ * Real.exp (-(c * t)) := by
    dsimp only [e]
    rw [hYpow, hCWpow]
    have hden : (κ ^ 4 * Real.exp (4 * c₁ * t)) *
        (C₀ ^ (m + 1) * Real.exp (((m : ℝ) + 1) * t)) =
        (κ ^ 4 * C₀ ^ (m + 1)) * Real.exp (c * t) := by
      calc
        _ = (κ ^ 4 * C₀ ^ (m + 1)) *
            (Real.exp (4 * c₁ * t) * Real.exp (((m : ℝ) + 1) * t)) := by ring
        _ = _ := by rw [hdenexp]
    calc
      _ = (η / (κ ^ 4 * C₀ ^ (m + 1))) / Real.exp (c * t) := by
        rw [div_div, div_div, hden]
      _ = ρ * Real.exp (-(c * t)) := by
        dsimp [ρ, ε]
        rw [Real.exp_neg]
        simp only [div_eq_mul_inv, mul_inv]
        ring
  have hW : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hmove := hmotion j (Real.exp t) e hW hepos heone x₀ x hord hscales (by
    rw [hradeq]
    simpa only [Metric.mem_ball, dist_eq_norm] using hx)
  have hord₀wide : complexOrdinaryPart x₀ ∈
      Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) := by
    apply Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hord
  obtain ⟨hpoint, hpointmove, hshift⟩ := hargs t e x₀ x ht hepos.le heone
    hord₀wide hmove.1 hre hmove.2.2.1 hmove.2.2.2
  have hshift' : ∀ u, ‖P.shifted j u x‖ ≤ κ * Real.exp (c * t) := by
    intro u
    exact (hshift u).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc₁c ht)) hκpos.le)
  refine ⟨hmove.1, hmove.2.1.trans heδ,
    fun l hl => (hmove.2.2.1 l hl).trans heδ,
    fun u => (hmove.2.2.2 u).trans heδ, hshift', ?_⟩
  intro v hv
  have heexp : ε * Real.exp (-(4 * c₁ * t)) = e := by
    dsimp only [e]
    rw [hYpow]
    dsimp only [ε]
    rw [Real.exp_neg]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hvbound : ‖v‖ ≤ e := by
    refine hv.trans ?_
    rw [← heexp]
    apply mul_le_mul_of_nonneg_left _ hεpos.le
    apply Real.exp_le_exp.mpr
    have hct : 4 * c₁ ≤ c := by dsimp [c]; linarith
    nlinarith
  have hsmall : (Y + 1) * e ≤ η₀ / Y ^ 3 := by
    calc
      _ ≤ (2 * Y) * e := mul_le_mul_of_nonneg_right (by linarith) hepos.le
      _ = (2 * η) / Y ^ 3 := by
        dsimp [e]
        field_simp
      _ ≤ η₀ / Y ^ 3 := div_le_div_of_nonneg_right hη₀bound (by positivity)
  apply hstable Y hY (P.pointAt j x₀) ((P.pointAt j x).1 + v, complexOrdinaryPart x)
    hx₀.2 hpoint hmove.1
  · calc
      ‖(P.pointAt j x).1 + v - (P.pointAt j x₀).1‖ =
          ‖((P.pointAt j x).1 - (P.pointAt j x₀).1) + v‖ := by congr 1; abel
      _ ≤ ‖(P.pointAt j x).1 - (P.pointAt j x₀).1‖ + ‖v‖ := norm_add_le _ _
      _ ≤ Y * e + e := add_le_add hpointmove hvbound
      _ = (Y + 1) * e := by ring
      _ ≤ η₀ / Y ^ 3 := hsmall
  · change ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ η₀ / Y ^ 3
    refine hmove.2.1.trans (le_trans ?_ hsmall)
    have h : 1 ≤ Y + 1 := by linarith
    exact le_mul_of_one_le_left hepos.le h


/-- The inverse outer clock remains within the optimal truncation ratio
on every frozen local anchor, including perturbations of the early slots.
Source: `06-additive.tex:1209–1230,1436–1450`. -/
theorem norm_invClockQ_frozenAnchor_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (j : ℕ) (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (x : ComplexSpace (n + k)) (v : Fin (5 + 6 * m) → ℂ)
    (hv : ∀ u, ¬ (additiveGeomPresentation hmodel X G).Early j u → v u = 0)
    (hwide : (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G)
    (L₀ : ℝ) (p : ℤ)
    (hwin : |16 * (outerLeadLog hmodel G x).re - 16 * L₀| < 1 / 2)
    (hp : p ∈ Finset.Icc (⌊16 * L₀⌋ - 1) (⌊16 * L₀⌋ + 2)) :
    ‖invClockQ hmodel X G
      (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
        complexOrdinaryPart x)‖ ≤ 4 / binAnchor p := by
  classical
  let P := additiveGeomPresentation hmodel X G
  let E := additiveChartExtension G
  let i := additiveOuterLeadNode hmodel G
  have hcoeff : 0 < exponentOfCoordinates m (F.coefficient i) :=
    (dependent_coeff_pos_local
      (primaryLead_not_free_local (G.primary (additiveOuterPrimaryIndex hmodel G)))).1
  let s := flagFirstIndex (F.coefficient i)
  have hslt : s < m := flagFirstIndex_lt_of_pos_local hcoeff
  have hds : 0 < 1 / (X.denominator : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  have hfirst : flagFirstIndex ((1 / (X.denominator : ℝ)) • F.coefficient i) = s := by
    apply flagFirstIndex_eq_of_leading_local (⟨s, hslt⟩ : Fin m)
    · exact mul_pos hds (flagFirstIndex_pos_local hcoeff)
    · intro l hl
      change (1 / (X.denominator : ℝ)) * F.coefficient i l = 0
      have hz := flagFirstIndex_zero_of_lt_local (ν := F.coefficient i) l.isLt hl
      rw [hz, mul_zero]
  have hnot : ¬ P.Early j (slotHQ m) := by
    change ¬ flagFirstIndex (additiveGeomExponent hmodel X G (slotHQ m)) < j
    have hexp : additiveGeomExponent hmodel X G (slotHQ m) =
        (1 / (X.denominator : ℝ)) • F.coefficient i := by
      simp [additiveGeomExponent, slotHQ, additiveGeomScalarExp, i]
    rw [hexp, hfirst]
    exact not_lt.mpr hjs
  have hslot : ((P.pointAt j x).1 + v) (slotHQ m) = P.argument (slotHQ m) x := by
    simp [FlagPresentation.pointAt, hnot, hv _ hnot]
  have harg : P.argument (slotHQ m) x =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x) := by
    change Complex.exp (-∑ l : Fin m,
        if 0 ≤ l.val then
          (additiveGeomExponent hmodel X G (slotHQ m) l : ℂ) * flagScales E x l else 0) *
      additiveGeomFactor hmodel X G (slotHQ m) (complexOrdinaryPart x) = _
    simp only [Nat.zero_le, ite_true]
    have hexp : additiveGeomExponent hmodel X G (slotHQ m) =
        (1 / (X.denominator : ℝ)) • F.coefficient i := by
      simp [additiveGeomExponent, slotHQ, additiveGeomScalarExp, i]
    have hfac : additiveGeomFactor hmodel X G (slotHQ m) (complexOrdinaryPart x) =
        Complex.exp (-(1 / (X.denominator : ℂ)) *
          ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) + E.background (complexOrdinaryPart x) i)) := by
      simp [additiveGeomFactor, slotHQ, additiveGeomScalarFactor, E, i]
    rw [hexp, hfac]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Complex.exp_add]
    congr 1
    dsimp [outerLeadLog, nodeScaleLog, E, i]
    ring
  have hd : (X.denominator : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt X.denominator_pos)
  have hpower : ‖((P.pointAt j x).1 + v) (slotHQ m) ^ X.denominator‖ =
      Real.exp (-(outerLeadLog hmodel G x).re) := by
    rw [hslot, harg, ← Complex.exp_nat_mul]
    have heq : (X.denominator : ℂ) *
        (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x) =
          -outerLeadLog hmodel G x := by field_simp
    rw [heq, Complex.norm_exp, Complex.neg_re]
  let y := ((P.pointAt j x).1 + v, complexOrdinaryPart x)
  have htheta : ‖additiveThetaQ hmodel G y‖ < 1 / 8 := hwide.2.1
  have hden : (7 / 8 : ℝ) ≤ ‖1 + additiveThetaQ hmodel G y‖ := by
    have htri : (1 : ℝ) ≤ ‖1 + additiveThetaQ hmodel G y‖ +
        ‖additiveThetaQ hmodel G y‖ := by
      simpa using norm_sub_le (1 + additiveThetaQ hmodel G y) (additiveThetaQ hmodel G y)
    linarith
  have hnorm : ‖invClockQ hmodel X G y‖ ≤
      Real.exp (-(outerLeadLog hmodel G x).re) * (8 / 7) := by
    unfold invClockQ
    rw [norm_mul, norm_inv, hpower]
    have hinv : ‖1 + additiveThetaQ hmodel G y‖⁻¹ ≤ (7 / 8 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hden
    exact mul_le_mul_of_nonneg_left (by norm_num at hinv ⊢; exact hinv)
      (Real.exp_nonneg _)
  have hp' : (p : ℝ) ≤ (⌊16 * L₀⌋ : ℝ) + 2 := by
    exact_mod_cast (Finset.mem_Icc.mp hp).2
  have hdiff : (p : ℝ) / 16 - (outerLeadLog hmodel G x).re ≤ 1 / 2 := by
    have hfloor := Int.floor_le (16 * L₀)
    have hw := (abs_lt.mp hwin).1
    linarith
  have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    convert Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) using 1 <;> norm_num
  have he : Real.exp ((p : ℝ) / 16 - (outerLeadLog hmodel G x).re) ≤ 2 :=
    (Real.exp_le_exp.mpr hdiff).trans hehalf
  apply (le_div_iff₀ (binAnchor_pos p)).mpr
  calc
    ‖invClockQ hmodel X G y‖ * binAnchor p ≤
        (Real.exp (-(outerLeadLog hmodel G x).re) * (8 / 7)) * binAnchor p :=
      mul_le_mul_of_nonneg_right hnorm (binAnchor_pos p).le
    _ = (8 / 7) * Real.exp ((p : ℝ) / 16 - (outerLeadLog hmodel G x).re) := by
      dsimp [binAnchor]
      rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (8 / 7 : ℝ) * 2 := mul_le_mul_of_nonneg_left he (by norm_num)
    _ ≤ 4 := by norm_num


/-- Local geometric control for every frozen outer anchor. The inner clock
stays in its analytic room and strictly below the smallest anchor, while
early polydiscs retain the optimal inverse-clock ratio.
Source: `06-additive.tex:1209–1300,1436–1450`; `07-regular.tex:528–557`. -/
theorem additiveGeom_outerAnchorPolydisc (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (j : ℕ) (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (sign : Bool) (g : ComplexSpace (n + k) → ℂ) (Lg ηq : ℝ)
    (hLg : 0 ≤ Lg) (hηq : 0 < ηq)
    (hg : ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ‖g x - g x₀‖ ≤ Lg * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
        ∑ l : Fin m, if j ≤ l.val then
          ‖flagScales (additiveChartExtension G) x l -
            flagScales (additiveChartExtension G) x₀ l‖ else 0)) :
    ∃ ρ ε Y c : ℝ, 0 < ρ ∧ 0 < ε ∧ 1 ≤ Y ∧ 0 ≤ c ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ x₀ : ComplexSpace (n + k),
        x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j →
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        0 ≤ (outerLeadLog hmodel G x₀).re →
        ‖g x₀‖ < (1 / 2) * Real.exp (outerLeadLog hmodel G x₀).re →
        Metric.closedBall (g x₀) ηq ⊆ additiveInnerRoom X.threshold X.angle sign →
        ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
          complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ∧
          (∀ u, ‖(additiveGeomPresentation hmodel X G).shifted j u x‖ ≤ Y * Real.exp (c * t)) ∧
          |16 * (outerLeadLog hmodel G x).re - 16 * (outerLeadLog hmodel G x₀).re| < 1 / 2 ∧
          ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ ≤ 1 / 64 ∧
          g x ∈ additiveInnerRoom X.threshold X.angle sign ∧
          ∀ p ∈ Finset.Icc (⌊16 * (outerLeadLog hmodel G x₀).re⌋ - 1)
              (⌊16 * (outerLeadLog hmodel G x₀).re⌋ + 2),
            ‖g x‖ < binAnchor p ∧
            ∀ v : Fin (5 + 6 * m) → ℂ, ‖v‖ ≤ ε * Real.exp (-(c * t)) →
              (∀ u, ¬ (additiveGeomPresentation hmodel X G).Early j u → v u = 0) →
              ((((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
                  complexOrdinaryPart x) ∈ additiveGeomMidRoom hmodel X G) ∧
              ‖invClockQ hmodel X G
                (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
                  complexOrdinaryPart x)‖ ≤ 4 / binAnchor p := by
  classical
  obtain ⟨Lo, hLo, hlog⟩ := nodeScaleLog_lipschitz_retained X G j
    (additiveOuterLeadNode hmodel G) hjs
  let d : ℝ := (m : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  let μ := min ηq (1 / 8)
  have hμ : 0 < μ := lt_min hηq (by norm_num)
  let δ := min (1 / (64 * (Lo + 1) * d)) (μ / ((Lg + 1) * d))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδlog : δ * (64 * (Lo + 1) * d) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hδg : δ * ((Lg + 1) * d) ≤ μ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hlogbudget : Lo * (d * δ) ≤ 1 / 64 := by
    calc
      _ ≤ (Lo + 1) * (d * δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 1 / 64 := by nlinarith [hδlog]
  have hgbudget : Lg * (d * δ) ≤ μ := by
    calc
      _ ≤ (Lg + 1) * (d * δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ μ := by nlinarith [hδg]
  obtain ⟨ρ, ε, Y, c, hρ, hε, hY, hc, hlocal⟩ :=
    additiveGeom_localPolydisc hmodel X G j δ hδ
  refine ⟨ρ, ε, Y, c, hρ, hε, hY, hc, ?_⟩
  intro t ht x₀ hx₀ hord hscales hre hL₀ hq₀ hmargin x hx
  obtain ⟨hordx, hordmove, hscmove, _hfacmove, hshift, hpoly⟩ :=
    hlocal t ht x₀ hx₀ hord hscales hre x hx
  have hord₀wide : complexOrdinaryPart x₀ ∈
      Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hord
  have hsum : (∑ l : Fin m, if j ≤ l.val then
      ‖flagScales (additiveChartExtension G) x l -
        flagScales (additiveChartExtension G) x₀ l‖ else 0) ≤ (m : ℝ) * δ := by
    calc
      _ ≤ ∑ _l : Fin m, δ := Finset.sum_le_sum fun l _ => by
        split_ifs with hl
        · exact hscmove l hl
        · exact hδ.le
      _ = _ := by simp
  have hcomb : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
      (∑ l : Fin m, if j ≤ l.val then
        ‖flagScales (additiveChartExtension G) x l -
          flagScales (additiveChartExtension G) x₀ l‖ else 0) ≤ d * δ := by
    dsimp [d]
    linarith
  have hout : outerLeadLog hmodel G x - outerLeadLog hmodel G x₀ =
      nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x -
        nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x₀ := by
    dsimp [outerLeadLog]
    abel
  have hlogsmall : ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ ≤ 1 / 64 := by
    rw [hout]
    exact (hlog x₀ x hord₀wide hordx).trans
      ((mul_le_mul_of_nonneg_left hcomb hLo).trans hlogbudget)
  have hreal : |(outerLeadLog hmodel G x).re - (outerLeadLog hmodel G x₀).re| ≤ 1 / 64 := by
    simpa only [Complex.sub_re] using
      (Complex.abs_re_le_norm (outerLeadLog hmodel G x - outerLeadLog hmodel G x₀)).trans hlogsmall
  have hwin : |16 * (outerLeadLog hmodel G x).re -
      16 * (outerLeadLog hmodel G x₀).re| < 1 / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hreal (by norm_num)) (by norm_num)
  have hqmove : ‖g x - g x₀‖ ≤ μ :=
    (hg x₀ x hord₀wide hordx).trans
      ((mul_le_mul_of_nonneg_left hcomb hLg).trans hgbudget)
  have hqroom : g x ∈ additiveInnerRoom X.threshold X.angle sign := by
    apply hmargin
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hqmove.trans (min_le_left _ _)
  let L₀ := (outerLeadLog hmodel G x₀).re
  have hnormq : ‖g x‖ < (5 / 8) * Real.exp L₀ := by
    calc
      ‖g x‖ = ‖g x₀ + (g x - g x₀)‖ := by congr 1; abel
      _ ≤ ‖g x₀‖ + ‖g x - g x₀‖ := norm_add_le _ _
      _ < (1 / 2) * Real.exp L₀ + 1 / 8 :=
        add_lt_add_of_lt_of_le hq₀ (hqmove.trans (min_le_right _ _))
      _ ≤ (5 / 8) * Real.exp L₀ := by nlinarith [Real.one_le_exp hL₀]
  refine ⟨hordx, hshift, hwin, hlogsmall, hqroom, ?_⟩
  intro p hp
  have hp' : (⌊16 * L₀⌋ : ℝ) - 1 ≤ (p : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hp).1
  have hlow : L₀ - 1 / 8 < (p : ℝ) / 16 := by
    have hfloor := Int.lt_floor_add_one (16 * L₀)
    linarith
  have hbar : (5 / 8 : ℝ) < Real.exp (-1 / 8) := by
    linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
  have hqanchor : ‖g x‖ < binAnchor p := by
    calc
      _ < (5 / 8) * Real.exp L₀ := hnormq
      _ < Real.exp (-1 / 8) * Real.exp L₀ :=
        mul_lt_mul_of_pos_right hbar (Real.exp_pos _)
      _ = Real.exp (L₀ - 1 / 8) := by rw [← Real.exp_add]; congr 1; ring
      _ < binAnchor p := Real.exp_lt_exp.mpr hlow
  refine ⟨hqanchor, ?_⟩
  intro v hv hearly
  have hmid := hpoly v hv
  have hwide : (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G := by
    refine ⟨?_, lt_of_le_of_lt hmid.2.1 (by norm_num),
      lt_of_le_of_lt hmid.2.2.1 (by norm_num), ?_⟩
    · exact Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hmid.1
    · rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hmid.2.2.2 (by nlinarith [X.radius_positive])
  exact ⟨hmid, norm_invClockQ_frozenAnchor_le hmodel X G j hjs x v hearly hwide L₀ p hwin hp⟩

/-- After the outer inverse slot retires, its early perturbations have
uniformly bounded inverse outer clock. The inner logarithm still has
small motion and the inner inverse clock retains its optimal anchor ratio.
Source: `06-additive.tex:1279–1384,1436–1450`;
`07-regular.tex:478–509,528–557`. -/
theorem additiveGeom_innerAnchorPolydisc (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (j : ℕ)
    (hret : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hjs : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r₀)))) :
    ∃ ρ ε Y c : ℝ, 0 < ρ ∧ 0 < ε ∧ 1 ≤ Y ∧ 0 ≤ c ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ x₀ : ComplexSpace (n + k),
        x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j →
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
          complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ∧
          (∀ u, ‖(additiveGeomPresentation hmodel X G).shifted j u x‖ ≤
            Y * Real.exp (c * t)) ∧
          |16 * (innerLeadLog G r₀ x).re - 16 * (innerLeadLog G r₀ x₀).re| < 1 / 2 ∧
          ‖innerLeadLog G r₀ x - innerLeadLog G r₀ x₀‖ ≤ 1 / 64 ∧
          ∀ p ∈ Finset.Icc (⌊16 * (innerLeadLog G r₀ x₀).re⌋ - 1)
              (⌊16 * (innerLeadLog G r₀ x₀).re⌋ + 2),
            ∀ v : Fin (5 + 6 * m) → ℂ, ‖v‖ ≤ ε * Real.exp (-(c * t)) →
              (∀ u, ¬ (additiveGeomPresentation hmodel X G).Early j u → v u = 0) →
              ((((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
                complexOrdinaryPart x) ∈ additiveGeomMidRoom hmodel X G) ∧
              ‖invClockQ hmodel X G
                (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
                  complexOrdinaryPart x)‖ ≤ 8 / 7 ∧
              ‖invClockInner X G
                (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
                  complexOrdinaryPart x)‖ ≤ 4 / binAnchor p := by
  classical
  let P := additiveGeomPresentation hmodel X G
  obtain ⟨L, hL, hlog⟩ := nodeScaleLog_lipschitz_retained X G j
    (primaryLead (G.primary r₀)) hjs
  let d : ℝ := (m : ℝ) + 1
  let δ : ℝ := 1 / (64 * (L + 1) * d)
  have hδ : 0 < δ := by dsimp [δ, d]; positivity
  have hbudget : L * (d * δ) ≤ 1 / 64 := by
    have hd : 0 < d := by dsimp [d]; positivity
    have hδeq : δ * (64 * (L + 1) * d) = 1 := by
      dsimp [δ]
      field_simp [hd.ne']
    calc
      _ ≤ (L + 1) * (d * δ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 1 / 64 := by nlinarith [hδeq]
  obtain ⟨ρ, ε₀, Y, c, hρ, hε₀, hY, hc', hlocal⟩ :=
    additiveGeom_localPolydisc hmodel X G j δ hδ
  let ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ zero_lt_one
  have hcoeff : 0 < exponentOfCoordinates m
      (F.coefficient (additiveOuterLeadNode hmodel G)) :=
    (dependent_coeff_pos_local
      (primaryLead_not_free_local (G.primary (additiveOuterPrimaryIndex hmodel G)))).1
  have hds : 0 < 1 / (X.denominator : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  have hQearly : P.Early j (slotHQ m) := by
    change flagFirstIndex (additiveGeomExponent hmodel X G (slotHQ m)) < j
    have hexp : additiveGeomExponent hmodel X G (slotHQ m) =
        (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
      simp [additiveGeomExponent, slotHQ, additiveGeomScalarExp]
    rw [hexp, (smul_pos_of_pos_local hds hcoeff).2]
    exact hret
  refine ⟨ρ, ε, Y, c, hρ, hε, hY, hc', ?_⟩
  intro t ht x₀ hx₀ hord hscales hre x hx
  obtain ⟨hordx, hordmove, hscmove, _, hshift, hpoly⟩ :=
    hlocal t ht x₀ hx₀ hord hscales hre x hx
  have hord₀wide : complexOrdinaryPart x₀ ∈
      Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hord
  have hsum : (∑ l : Fin m, if j ≤ l.val then
      ‖flagScales (additiveChartExtension G) x l -
        flagScales (additiveChartExtension G) x₀ l‖ else 0) ≤ (m : ℝ) * δ := by
    calc
      _ ≤ ∑ _l : Fin m, δ := Finset.sum_le_sum fun l _ => by
        split_ifs with hl
        · exact hscmove l hl
        · exact hδ.le
      _ = _ := by simp
  have hcomb : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
      (∑ l : Fin m, if j ≤ l.val then
        ‖flagScales (additiveChartExtension G) x l -
          flagScales (additiveChartExtension G) x₀ l‖ else 0) ≤ d * δ := by
    dsimp [d]
    linarith
  have hinner : innerLeadLog G r₀ x - innerLeadLog G r₀ x₀ =
      nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r₀)) x -
        nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r₀)) x₀ := by
    dsimp [innerLeadLog]
    abel
  have hsmall : ‖innerLeadLog G r₀ x - innerLeadLog G r₀ x₀‖ ≤ 1 / 64 := by
    rw [hinner]
    exact (hlog x₀ x hord₀wide hordx).trans
      ((mul_le_mul_of_nonneg_left hcomb hL).trans hbudget)
  have hreal : |(innerLeadLog G r₀ x).re - (innerLeadLog G r₀ x₀).re| ≤ 1 / 64 := by
    simpa only [Complex.sub_re] using
      (Complex.abs_re_le_norm (innerLeadLog G r₀ x - innerLeadLog G r₀ x₀)).trans hsmall
  have hwin : |16 * (innerLeadLog G r₀ x).re -
      16 * (innerLeadLog G r₀ x₀).re| < 1 / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hreal (by norm_num)) (by norm_num)
  refine ⟨hordx, hshift, hwin, hsmall, ?_⟩
  intro p hp v hv hearly
  have hv₀ : ‖v‖ ≤ ε₀ * Real.exp (-(c * t)) := hv.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_nonneg _))
  have hmid := hpoly v hv₀
  have hwide : ((P.pointAt j x).1 + v, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G := by
    refine ⟨Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hmid.1,
      lt_of_le_of_lt hmid.2.1 (by norm_num),
      lt_of_le_of_lt hmid.2.2.1 (by norm_num), ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hmid.2.2.2 (by nlinarith [X.radius_positive])
  have hvone : ‖v‖ ≤ 1 := by
    calc
      _ ≤ ε * Real.exp (-(c * t)) := hv
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc' ht])) hε.le
      _ ≤ 1 := by
        rw [mul_one]
        exact min_le_right ε₀ (1 : ℝ)
  let y := ((P.pointAt j x).1 + v, complexOrdinaryPart x)
  have hslot : ‖y.1 (slotHQ m)‖ ≤ 1 := by
    have heq : y.1 (slotHQ m) = v (slotHQ m) := by
      simp [y, FlagPresentation.pointAt, hQearly]
    rw [heq]
    exact (norm_le_pi_norm v (slotHQ m)).trans hvone
  have hden : (7 / 8 : ℝ) ≤ ‖1 + additiveThetaQ hmodel G y‖ := by
    have htri : (1 : ℝ) ≤ ‖1 + additiveThetaQ hmodel G y‖ +
        ‖additiveThetaQ hmodel G y‖ := by
      simpa using norm_sub_le (1 + additiveThetaQ hmodel G y) (additiveThetaQ hmodel G y)
    linarith [hwide.2.1]
  have hinv : ‖1 + additiveThetaQ hmodel G y‖⁻¹ ≤ (8 / 7 : ℝ) := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 8) hden
    norm_num at h ⊢
    exact h
  refine ⟨hmid, ?_, norm_invClockInner_frozenAnchor_le hmodel X G r₀ hc j hjs x v
    hearly hwide (innerLeadLog G r₀ x₀).re p hwin hp⟩
  calc
    ‖invClockQ hmodel X G y‖ = ‖y.1 (slotHQ m)‖ ^ X.denominator *
        ‖1 + additiveThetaQ hmodel G y‖⁻¹ := by
      rw [invClockQ, norm_mul, norm_pow, norm_inv]
    _ ≤ 1 * (8 / 7 : ℝ) := mul_le_mul
      (pow_le_one₀ (norm_nonneg _) hslot) hinv (by positivity) (by norm_num)
    _ = 8 / 7 := one_mul _

/-- A common local polydisc controls both retained clock logarithms and preserves both
optimal inverse-anchor ratios. The two Lipschitz constants share one motion budget.
Source: `06-additive.tex:1279–1384,1436–1450`; `07-regular.tex:478–509,528–557`. -/
theorem additiveGeom_doubleAnchorPolydisc (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (j : ℕ)
    (hjsQ : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hjsq : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r₀)))) :
    ∃ ρ ε Y c : ℝ, 0 < ρ ∧ 0 < ε ∧ 1 ≤ Y ∧ 0 ≤ c ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ x₀ : ComplexSpace (n + k),
        x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j →
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
          complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ∧
          (∀ u, ‖(additiveGeomPresentation hmodel X G).shifted j u x‖ ≤
            Y * Real.exp (c * t)) ∧
          ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ ≤ 1 / 64 ∧
          ‖innerLeadLog G r₀ x - innerLeadLog G r₀ x₀‖ ≤ 1 / 64 ∧
          ∀ p ∈ Finset.Icc (⌊16 * (outerLeadLog hmodel G x₀).re⌋ - 1)
              (⌊16 * (outerLeadLog hmodel G x₀).re⌋ + 2),
            ∀ p' ∈ Finset.Icc (⌊16 * (innerLeadLog G r₀ x₀).re⌋ - 1)
                (⌊16 * (innerLeadLog G r₀ x₀).re⌋ + 2),
              ∀ v : Fin (5 + 6 * m) → ℂ, ‖v‖ ≤ ε * Real.exp (-(c * t)) →
                (∀ u, ¬ (additiveGeomPresentation hmodel X G).Early j u → v u = 0) →
                ((((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
                  complexOrdinaryPart x) ∈ additiveGeomMidRoom hmodel X G) ∧
                ‖invClockQ hmodel X G
                  (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
                    complexOrdinaryPart x)‖ ≤ 4 / binAnchor p ∧
                ‖invClockInner X G
                  (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
                    complexOrdinaryPart x)‖ ≤ 4 / binAnchor p' := by
  classical
  let P := additiveGeomPresentation hmodel X G
  obtain ⟨Lo, hLo, hout⟩ := nodeScaleLog_lipschitz_retained X G j
    (additiveOuterLeadNode hmodel G) hjsQ
  obtain ⟨Li, hLi, hinner⟩ := nodeScaleLog_lipschitz_retained X G j
    (primaryLead (G.primary r₀)) hjsq
  let d : ℝ := (m : ℝ) + 1
  let δ : ℝ := 1 / (64 * (Lo + Li + 1) * d)
  have hd : 0 < d := by dsimp [d]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδmul : δ * (64 * (Lo + Li + 1) * d) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (le_refl δ)
  have hbudget : (Lo + Li) * (d * δ) ≤ 1 / 64 := by
    calc
      _ ≤ (Lo + Li + 1) * (d * δ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 1 / 64 := by nlinarith [hδmul]
  obtain ⟨ρ, ε, Y, c, hρ, hε, hY, hc', hlocal⟩ :=
    additiveGeom_localPolydisc hmodel X G j δ hδ
  refine ⟨ρ, ε, Y, c, hρ, hε, hY, hc', ?_⟩
  intro t ht x₀ hx₀ hord hscales hre x hx
  obtain ⟨hordx, hordmove, hscmove, _, hshift, hpoly⟩ :=
    hlocal t ht x₀ hx₀ hord hscales hre x hx
  have hord₀wide : complexOrdinaryPart x₀ ∈
      Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hord
  have hsum : (∑ l : Fin m, if j ≤ l.val then
      ‖flagScales (additiveChartExtension G) x l -
        flagScales (additiveChartExtension G) x₀ l‖ else 0) ≤ (m : ℝ) * δ := by
    calc
      _ ≤ ∑ _l : Fin m, δ := Finset.sum_le_sum fun l _ => by
        split_ifs with hl
        · exact hscmove l hl
        · exact hδ.le
      _ = _ := by simp
  have hcomb : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
      (∑ l : Fin m, if j ≤ l.val then
        ‖flagScales (additiveChartExtension G) x l -
          flagScales (additiveChartExtension G) x₀ l‖ else 0) ≤ d * δ := by
    dsimp [d]
    linarith
  have hbudgetQ : Lo * (d * δ) ≤ 1 / 64 :=
    (mul_le_mul_of_nonneg_right (by linarith : Lo ≤ Lo + Li) (by positivity)).trans hbudget
  have hbudgetq : Li * (d * δ) ≤ 1 / 64 :=
    (mul_le_mul_of_nonneg_right (by linarith : Li ≤ Lo + Li) (by positivity)).trans hbudget
  have hQeq : outerLeadLog hmodel G x - outerLeadLog hmodel G x₀ =
      nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x -
        nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x₀ := by
    dsimp [outerLeadLog]
    abel
  have hqeq : innerLeadLog G r₀ x - innerLeadLog G r₀ x₀ =
      nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r₀)) x -
        nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r₀)) x₀ := by
    dsimp [innerLeadLog]
    abel
  have hQsmall : ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ ≤ 1 / 64 := by
    rw [hQeq]
    exact (hout x₀ x hord₀wide hordx).trans
      ((mul_le_mul_of_nonneg_left hcomb hLo).trans hbudgetQ)
  have hqsmall : ‖innerLeadLog G r₀ x - innerLeadLog G r₀ x₀‖ ≤ 1 / 64 := by
    rw [hqeq]
    exact (hinner x₀ x hord₀wide hordx).trans
      ((mul_le_mul_of_nonneg_left hcomb hLi).trans hbudgetq)
  have hwin (f : ComplexSpace (n + k) → ℂ) (hf : ‖f x - f x₀‖ ≤ 1 / 64) :
      |16 * (f x).re - 16 * (f x₀).re| < 1 / 2 := by
    have hreal : |(f x).re - (f x₀).re| ≤ 1 / 64 := by
      simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (f x - f x₀)).trans hf
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hreal (by norm_num)) (by norm_num)
  refine ⟨hordx, hshift, hQsmall, hqsmall, ?_⟩
  intro p hp p' hp' v hv hearly
  have hmid := hpoly v hv
  have hwide : ((P.pointAt j x).1 + v, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G := by
    refine ⟨Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hmid.1,
      lt_of_le_of_lt hmid.2.1 (by norm_num),
      lt_of_le_of_lt hmid.2.2.1 (by norm_num), ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hmid.2.2.2 (by nlinarith [X.radius_positive])
  exact ⟨hmid, norm_invClockQ_frozenAnchor_le hmodel X G j hjsQ x v hearly hwide
    (outerLeadLog hmodel G x₀).re p (hwin _ hQsmall) hp,
    norm_invClockInner_frozenAnchor_le hmodel X G r₀ hc j hjsq x v hearly hwide
      (innerLeadLog G r₀ x₀).re p' (hwin _ hqsmall) hp'⟩

/-- The outer fringe kernel with an ordinary or parameter inner clock.
Source: `06-additive.tex:1209–1300,1436–1450`. -/
def additivePrefix_outerFringeKernel (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (U : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ)
    (q : ℂ × ComplexSpace n → ℂ) (p : ℤ) :
    (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
  fun y => U (y.1, y.2.2) *
    ∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
      X.fringe word sign n' π r (binAnchor p) (q y.2)
        (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
        invClockQ hmodel X G (y.1, y.2.2) ^ r

end Hilbert16.AdditiveA
