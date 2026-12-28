import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberRectangleCosts
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalTubeTaylorClock
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.FirstChildRealTaylor
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.RawScaleTaylor
import Hilbert16.Separation.RectangleJoinCosts
import Hilbert16.Separation.RectangleSmallReferenceCosts
import Hilbert16.Separation.ReferenceChildRates
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SmallReferenceTaylor
import Hilbert16.Separation.SourceGeometry
/-! # Clock bounds of the rectangle source preparations

Source: `03-separation.tex:959–1058,1335–1427`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

set_option maxHeartbeats 14000000 in
/-- The source bound is paid on the inherited clock. -/
theorem exists_dependent_leading_value_threshold_clockWithin (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ c : ℝ, 0 < c ∧ ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r child : Fin m) (u : ℝ),
        (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        r ∉ Set.range F.freeNode → 0 < F.coefficient r child →
        (∀ l, l < child → F.coefficient r l = 0) →
        c * Real.exp ((A.test i).path.referenceLog child u) ≤
          (A.test i).path.referenceLog r u := by
  classical
  obtain ⟨a, ha, hcoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨δ, hδ, htolerance⟩ := exists_coefficient_tail_tolerance F.coefficient
  let level := max 1 (max (-Real.log δ) (Real.log (4 * A.commonBound / a)))
  let far := enlargeCoupledFarThresholdClockFree base level
  refine ⟨a / 4, by positivity, far, clock.enlargeClockFree _, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i r child u hu hready hr hpositive hbefore
  let P := (A.test i).path
  have hlog : Real.log (4 * A.commonBound / a) ≤ P.referenceLog child u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans h
  have hgap (l : Fin m) (hl : child < l) : -Real.log δ ≤
      P.referenceLog child u - P.referenceLog l u := by
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons child l hl
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    have hlevel : -Real.log δ ≤ level := (le_max_left _ _).trans (le_max_right _ _)
    linarith only [h, hlevel]
  have htail (l : Fin m) (hl : child < l) : P.scale l u ≤ δ * P.scale child u := by
    calc
      _ ≤ Real.exp (Real.log δ + P.referenceLog child u) :=
        Real.exp_le_exp.mpr (by linarith only [hgap l hl])
      _ = _ := by rw [Real.exp_add, Real.exp_log hδ]; rfl
  have hsum := affine_sum_ge_half_leading (F.coefficient r) (fun l => P.scale l u)
    child hδ.le hbefore (fun l _ => (Real.exp_pos _).le) htail
    (htolerance r child hpositive)
  have hbackground := controlled_referenceBackground_abs_le A i true r r hu
  have hpay : A.commonBound ≤ a / 4 * Real.exp (P.referenceLog child u) := by
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (div_pos (mul_pos (by norm_num) A.commonBound_positive) ha)] at hexp
    have h := (div_le_iff₀ ha).mp hexp
    linarith only [h]
  have hleading := mul_le_mul_of_nonneg_right (hcoeff r child hpositive)
    (Real.exp_pos (P.referenceLog child u)).le
  have heq := P.dependent_agreement r u ((A.test i).geometry.path_start.trans_lt hu) hr
  change P.referenceLog r u = (∑ l, F.coefficient r l * P.scale l u) +
    P.referenceBackground u r at heq
  simp only [FreePath.scale] at hsum heq
  obtain ⟨hbg, _⟩ := abs_le.mp hbackground
  linarith only [hsum, hleading, heq, hbg, hpay]

set_option maxHeartbeats 14000000 in
/-- The source bound is paid on the inherited clock. -/
theorem exists_dependent_child_log_rate_threshold_clockWithin (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ D : ℝ, 0 < D ∧ ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r child : Fin m) (u : ℝ),
        (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        r ∉ Set.range F.freeNode → 0 < F.coefficient r child →
        (∀ l, l < child → F.coefficient r l = 0) →
        (A.test i).path.rate child u ≤
          D * (1 + Real.log ((A.test i).path.referenceLog r u)) ^ (Q.polylogPower + 1) := by
  obtain ⟨c, hc, values, valuesClock, hbase, hvalues⟩ := exists_dependent_leading_value_threshold_clockWithin base clock
  let D := A.commonBound * (1 + |Real.log c|) ^ (Q.polylogPower + 1)
  let far := enlargeCoupledFarThresholdClockFree values 1
  have hD : 0 < D := mul_pos A.commonBound_positive (pow_pos (by positivity) _)
  refine ⟨D, hD, far, valuesClock.enlargeClockFree _,
    fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i r child u hu hready hr hpositive hbefore
  have hfloor (l : Fin m) : 1 ≤ (A.test i).path.referenceLog l u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons l
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rwa [hexpr] at h
  exact child_rate_le_log_parent_of_exp_bound Q hu hc (hfloor child) (hfloor r)
    (hvalues i r child u hu (raiseComparisonThreshold_ready_base hready) hr hpositive hbefore)

set_option maxHeartbeats 14000000 in
/-- The source bound is paid on the inherited clock. -/
theorem exists_band_dependent_first_child_real_error_threshold_clockWithin
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (j r child : Fin m) (z : ℂ), j ≤ p → p ≤ child →
        r ∉ Set.range F.freeNode → (∀ l, l < child → F.coefficient r l = 0) →
        z ∈ ((A.test i).geometry.room sign j).domain → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) →
        |(((A.test i).geometry.determination sign j).logarithm r z).re -
            (A.test i).path.referenceLog r z.re| ≤
          6 * ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * z.im ^ 2 *
            (A.test i).path.rate r z.re * (A.test i).path.rate child z.re +
          6 * (rawScaleTaylorError A).value z.re * |z.im| * (A.test i).path.rate r z.re +
          (R.taylorOrder + 2 : ℝ) * A.commonBound * |z.im| := by
  obtain ⟨taylor, taylorClock, hbase, htaylor⟩ := exists_band_scale_quadratic_taylor_threshold_clockWithin Q base clock
  obtain ⟨budget, budgetClock, htaylorReady, hbudget⟩ := exists_dependent_derivative_budget_threshold_clockWithin taylor taylorClock
  obtain ⟨far, farClock, hbudgetReady, hgeometry⟩ := exists_coupled_threshold_error_and_height_clockWithin budget budgetClock zero_lt_one
  refine ⟨far, farClock, fun i u h => hbase i u (htaylorReady i u (hbudgetReady i u h)), ?_⟩
  intro i sign j r child z hjp hpchild hr hbefore hz hready hmargin hheight
  let K : ℝ := (8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hε := (rawScaleTaylorError A).nonnegative z.re
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hbudgetCenter := hbudgetReady i z.re hready
  have htaylorCenter := htaylorReady i z.re hbudgetCenter
  have hfirst := hbudget i r z.re hu hbudgetCenter hr
  have hsecond : (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
      (A.test i).path.rate l z.re ^ 2) ≤
      6 * (A.test i).path.rate r z.re * (A.test i).path.rate child z.re := by
    simpa only [pow_one] using dependent_rate_power_sum_le_first_child hu hbefore hfirst 1
  have hunit := (hgeometry i z.re hready
    ((A.test i).geometry.commonStart_lt_of_mem_room hz)).2 sign j z rfl hz
  have hbackground : |(((A.test i).geometry.determination sign j).background z r).re -
      (A.test i).path.referenceBackground z.re r| ≤
      (R.taylorOrder + 2 : ℝ) * A.commonBound * |z.im| := by
    have h := norm_band_background_linear_remainder_le i sign j r hz hunit
    simpa using (Complex.abs_re_le_norm _).trans h
  have hscales (l : Fin m) (hl : child ≤ l) :=
    htaylor i sign j l z hjp (hpchild.trans hl) hz htaylorCenter hmargin hheight
  have hreal := abs_band_dependent_log_real_error_le_of_scale_bounds hr hz hbefore hbackground hscales
  have hquadratic := mul_le_mul_of_nonneg_left hsecond (mul_nonneg hK (sq_nonneg z.im))
  have hlinear := mul_le_mul_of_nonneg_left hfirst (mul_nonneg hε (abs_nonneg z.im))
  exact hreal.trans (by dsimp only [K] at *; nlinarith only [hquadratic, hlinear])

set_option maxHeartbeats 14000000 in
/-- The source bound is paid on the inherited clock. -/
theorem exists_small_reference_real_error_threshold_clockWithin (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (j r child : Fin m) (z : ℂ),
        j ≤ p → p ≤ child → r ≤ previousLevel p hp → r ∉ Set.range F.freeNode →
        0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
        z ∈ ((A.test i).geometry.room sign j).domain →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        64 * W ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        (A.test i).path.referenceLog r z.re ≤
          Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2) →
        |(((A.test i).geometry.determination sign j).logarithm r z).re -
            (A.test i).path.referenceLog r z.re| ≤
          ε * (1 + ((A.test i).path.referenceLog r z.re -
            (A.test i).path.referenceLog (previousLevel p hp) z.re)) := by
  let K : ℝ := (8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)
  let H : ℝ := (R.taylorOrder + 2 : ℝ) * A.commonBound
  let cost : ℝ := 24 * K * W ^ 2 + 12 * W + 2 * W * H
  have hB : 0 < A.commonBound := A.commonBound_positive
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hH : 0 ≤ H := mul_nonneg (by positivity) A.commonBound_positive.le
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  let η := ε / (1 + cost)
  have hη : 0 < η := div_pos hε (by positivity)
  have hηeq : η * (1 + cost) = ε := div_mul_cancel₀ _ (by positivity)
  have hηcost : cost * η ≤ ε := by nlinarith only [hηeq, hη.le]
  obtain ⟨taylor, taylorClock, hbase, htaylor⟩ := exists_band_dependent_first_child_real_error_threshold_clockWithin Q base clock
  obtain ⟨D, hD, rates, rateClock, htaylorReady, hrates⟩ := exists_dependent_child_log_rate_threshold_clockWithin Q taylor taylorClock
  let Dc := D * 2 ^ (Q.polylogPower + 1)
  have hDc : 0 < Dc := mul_pos hD (by positivity)
  obtain ⟨Tg, hTg, hgapScalar⟩ := exists_polylog_linear_threshold
    (D := A.commonBound ^ 2 * 2 ^ Q.polylogPower) (by positivity) zero_lt_one Q.polylogPower
  obtain ⟨Tc, hTc, hchildScalar⟩ := exists_polylog_linear_threshold
    (D := A.commonBound * Dc) (mul_pos A.commonBound_positive hDc) hη (Q.polylogPower + 1)
  obtain ⟨U, hU⟩ := eventually_atTop.mp ((rawScaleTaylorError A).tends_zero.eventually (gt_mem_nhds hη))
  let level := max 1 (max Tg (max Tc (1 / η)))
  let numerical := enlargeCoupledFarThresholdClockFree rates level
  obtain ⟨far, farClock, hnumericalReady, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin numerical
    (rateClock.enlargeClockFree _) U
  refine ⟨far, farClock, fun i u h => hbase i u
    (htaylorReady i u (raiseComparisonThreshold_ready_base (hnumericalReady i u h))), ?_⟩
  intro i sign hp j r child z hjp hpchild hrprevious hr hpositive hbefore hz hready hmargin hslope hheight hsmall
  let P := (A.test i).path
  let s := previousLevel p hp
  let T := P.referenceLog s z.re
  let g := P.referenceLog r z.re - T
  let L := P.rate s z.re
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hnum := hnumericalReady i z.re hready
  have hrateReady := raiseComparisonThreshold_ready_base hnum
  have hlogfloor (l : Fin m) : level ≤ P.referenceLog l z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons l
    have h := enlargeClockFree_level hnum he (by rw [hexpr]; trivial)
    rwa [hexpr] at h
  have hspeedfloor (l : Fin m) : level ≤ P.rate l z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons l
    have h := enlargeClockFree_level hnum he (by rw [hexpr]; trivial)
    rwa [hexpr] at h
  have hlogone (l : Fin m) : 1 ≤ P.referenceLog l z.re := (le_max_left _ _).trans (hlogfloor l)
  have hT1 : 1 ≤ T := hlogone s
  have hTgFloor : Tg ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans (hlogfloor s)
  have hTcFloor : Tc ≤ T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (hlogfloor s)
  have hηspeed : 1 / η ≤ L :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (hspeedfloor s)
  have hrate (l : Fin m) : 0 < P.rate l z.re := (A.test i).geometry.rates_positive true l z.re
    (by rwa [(A.test i).geometry.common_start])
  have hclock : T ≤ A.commonBound * L := by
    have hlow := ((A.test i).geometry.real_rate_bounds true s s z.re
      (by rwa [(A.test i).geometry.common_start])).1
    have h := (div_le_iff₀ (A.test i).geometry.constant_positive).mp hlow
    exact h.trans (by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_right (A.geometry_bound i) (hrate s).le)
  have hgapFloor (hrs : r < s) : 1 ≤ g := by
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons r s hrs
    have h := enlargeClockFree_level hnum he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    have hl : 1 ≤ level := le_max_left _ _
    dsimp only [g, T, P]
    linarith only [h, hl]
  have hg : 0 ≤ g := by
    rcases lt_or_eq_of_le hrprevious with hrs | hrs
    · exact zero_le_one.trans (hgapFloor hrs)
    · simp only [g, T, s, hrs, sub_self, le_refl]
  have hgapCoefficient : A.commonBound * 2 ^ Q.polylogPower * (1 + Real.log T) ^ Q.polylogPower ≤ L := by
    have hscalar := hgapScalar T hTgFloor
    rw [one_mul] at hscalar
    apply (mul_le_mul_iff_right₀ A.commonBound_positive).mp
    nlinarith only [hscalar, hclock]
  have howning : P.rate r z.re ≤ L * (1 + g) := by
    rcases lt_or_eq_of_le hrprevious with hrs | hrs
    · have h := rate_le_comparison_of_small_reference Q hu hrs (hgapFloor hrs) hT1 hsmall
      have hpay := mul_le_mul_of_nonneg_right hgapCoefficient hg
      dsimp only [g, T, L, s, P] at *
      nlinarith only [h, hpay]
    · simp only [g, T, L, s, hrs, sub_self, add_zero, mul_one, le_refl]
  have hchildPoly := child_rate_le_log_comparison_of_three_halves
    (hlogone r) hT1 hD.le (hrates i r child z.re hu hrateReady hr hpositive hbefore) hsmall
  have hchildBound : P.rate child z.re ≤ η * L := by
    apply (mul_le_mul_iff_right₀ A.commonBound_positive).mp
    calc
      _ ≤ A.commonBound * (Dc * (1 + Real.log T) ^ (Q.polylogPower + 1)) :=
        mul_le_mul_of_nonneg_left hchildPoly A.commonBound_positive.le
      _ = (A.commonBound * Dc) * (1 + Real.log T) ^ (Q.polylogPower + 1) := by ring
      _ ≤ η * T := hchildScalar T hTcFloor
      _ ≤ η * (A.commonBound * L) := mul_le_mul_of_nonneg_left hclock hη.le
      _ = _ := by ring
  have hunit : 1 ≤ η * L := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hηspeed
  have herror : (rawScaleTaylorError A).value z.re ≤ η :=
    (hU z.re (hfloor i z.re ((A.test i).geometry.path_start.trans_lt hu).le hready).le).le
  have hsmallHeight : |z.im| ≤ 1 / (32 * P.rate p z.re) := by
    have h := (le_div_iff₀ (hrate p)).mp hslope
    dsimp only [precedingSlope, precedingGapSpeed] at h
    apply hheight.trans
    apply (div_le_div_iff₀ (hrate s) (mul_pos (by norm_num) (hrate p))).mpr
    nlinarith only [h, hrate p]
  have hactual := htaylor i sign j r child z hjp hpchild hr hbefore hz
    (htaylorReady i z.re hrateReady) hmargin hsmallHeight
  have hscalar := real_taylor_error_le_of_tube_budgets hK hW.le hH hη.le (hrate s)
    (hrate r).le (hrate child).le hg
    hheight howning hchildBound hunit herror
  have hpay := mul_le_mul_of_nonneg_right hηcost (show 0 ≤ 1 + g by linarith only [hg])
  exact hactual.trans (hscalar.trans (by simpa only [cost, g, T, s, P] using hpay))

set_option maxHeartbeats 14000000 in
/-- The source bound is paid on the inherited clock. -/
theorem exists_rate_ratio_half_gap_threshold_clockWithin (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r s : Fin m) (u : ℝ), (A.test i).geometry.commonStart < u →
        far.threshold.Ready (A.test i).path u → r ≤ s →
        (A.test i).path.rate r u ≤ (A.test i).path.rate s u *
          Real.exp (((A.test i).path.referenceLog r u - (A.test i).path.referenceLog s u) / 2) := by
  obtain ⟨T, hT, hscalar⟩ := exists_half_exp_gap_ge_one_add_polylog_bound
    A.commonBound Q.polylogPower A.commonBound_positive
  let far := enlargeCoupledFarThresholdClockFree base T
  refine ⟨far, clock.enlargeClockFree _, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i r s u hu hready hrs
  rcases lt_or_eq_of_le hrs with hrs | rfl
  · have hroom : ((A.test i).geometry.room true r).start < u := by
      rwa [(A.test i).geometry.common_start]
    have hrate := (A.test i).geometry.rates_positive true s u
      (by rwa [(A.test i).geometry.common_start])
    have horder := (A.test i).geometry.real_rate_order true r r s u hroom hrs
    have hspeed : 1 ≤ (A.test i).path.rate s u := by
      obtain ⟨e, he, hexpr⟩ := A.speed_comparisons s
      have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
      rw [hexpr] at h
      exact hT.trans h
    have hgap : T ≤ (A.test i).path.referenceLog r u - (A.test i).path.referenceLog s u := by
      obtain ⟨e, he, hexpr⟩ := A.gap_comparisons r s hrs
      have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
      rw [hexpr] at h
      dsimp only [RateExpression.eval] at h
      linarith only [h]
    have hbound := hscalar _ _ hgap (rate_gap_le_common_polylog Q hu hrs (hT.trans hgap))
    have hscaled := mul_le_mul_of_nonneg_left hbound hrate.le
    have hproduct := mul_nonneg (sub_nonneg.mpr hspeed) (sub_nonneg.mpr horder.le)
    nlinarith only [hscaled, hproduct]
  · simp only [sub_self, zero_div, Real.exp_zero, mul_one, le_refl]

set_option maxHeartbeats 14000000 in
/-- The source bound is paid on the inherited clock. -/
theorem exists_active_cutoffSource_cost_threshold_clockWithin (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (controlClock : ClockValuesAtMost Q.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → ∀ z : ℂ,
          z ∈ coupledDomain (A.test i).geometry sign p →
          far.threshold.Ready (A.test i).path z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          Real.exp (2 * (A.test i).path.referenceLog child z.re) ≤
            ((G.packet i sign).source q).cost z := by
  obtain ⟨costFar, costClock, _, hcost⟩ :=
    exists_inward_cutoff_cost_threshold_inputs_clockWithin G (CoupledQuantitativeControl.innerProxyInputs Q)
      G.sourcePrecision_positive controlClock
  let far := combineCoupledFarThreshold base costFar
  refine ⟨far, clockValuesAtMost_combine clock costClock, fun _ _ h => (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i sign q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore z hz hready hactive
  exact hcost i sign _ ((G.packet i sign).source q) (G.source_cost i sign q)
    rule r hrj hr hbefore cosineNode hlater hmechanism child hpositive hchildbefore z
    ((G.packet i sign).source_in_band q hactive)
    (activeSource_below_own_side Q hz hactive).le
    (combineCoupledFarThreshold_ready hready).2 hactive

set_option maxHeartbeats 14000000 in
/-- The source bound is paid on the inherited clock. -/
theorem exists_joinCost_antitone_threshold_clockWithin (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (j r : Fin m) (u : ℝ), (A.test i).geometry.commonStart < u →
        far.threshold.Ready (A.test i).path u → j ≤ r →
        (A.test i).path.joinCost r u ≤ (A.test i).path.joinCost j u := by
  obtain ⟨T, hT, hgapBound⟩ := exists_exp_gap_ge_one_add_polylog_bound
    A.commonBound Q.polylogPower A.commonBound_positive
  let far := enlargeCoupledFarThresholdClockFree base T
  refine ⟨far, clock.enlargeClockFree _, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i j r u hu hready hjr
  rcases lt_or_eq_of_le hjr with hjr | rfl
  · let P := (A.test i).path
    let g := P.referenceLog j u - P.referenceLog r u
    have hroom : ((A.test i).geometry.room true j).start < u := by
      rwa [(A.test i).geometry.common_start]
    have hrroom : ((A.test i).geometry.room true r).start < u := by
      rwa [(A.test i).geometry.common_start]
    have hjpos := (A.test i).geometry.rates_positive true j u hroom
    have hrpos := (A.test i).geometry.rates_positive true r u hrroom
    have hrateGap := (A.test i).geometry.real_rate_order true j j r u hroom hjr
    have hr1 : 1 ≤ P.rate r u := by
      obtain ⟨e, he, hexpr⟩ := A.speed_comparisons r
      have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
      rw [hexpr] at h
      exact hT.trans h
    have hg : T ≤ g := by
      obtain ⟨e, he, hexpr⟩ := A.gap_comparisons j r hjr
      have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
      rw [hexpr] at h
      dsimp only [RateExpression.eval] at h
      dsimp only [g, P]
      linarith only [h]
    have hg1 := hT.trans hg
    have hlog := Real.log_nonneg hg1
    have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log g by linarith only [hlog])
      (Q.polylog_bound i)
    have hraw := ((A.test i).geometry.real_gap_bounds true j j r u hroom hjr).2
    have hupper : P.rate j u - P.rate r u ≤
        A.commonBound * g * (1 + Real.log g) ^ Q.polylogPower := by
      calc
        _ ≤ (A.test i).geometry.constant * g *
            (1 + Real.log g) ^ (A.test i).geometry.polylogPower := hraw
        _ ≤ A.commonBound * g * (1 + Real.log g) ^ (A.test i).geometry.polylogPower :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (A.geometry_bound i) (zero_le_one.trans hg1))
            (pow_nonneg (by linarith only [hlog]) _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow
          (mul_nonneg A.commonBound_positive.le (zero_le_one.trans hg1))
    have hexp := hgapBound g (P.rate j u - P.rate r u) hg (sub_nonneg.mpr hrateGap.le) hupper
    have hrate : P.rate j u ≤ P.rate r u * Real.exp g := by
      have hproduct := mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hrateGap.le)
      have h := mul_le_mul_of_nonneg_left hexp hrpos.le
      nlinarith only [hproduct, h]
    have hscale : P.scale j u = P.scale r u * Real.exp g := by
      dsimp only [FreePath.scale, g]
      rw [← Real.exp_add]
      congr 1
      ring
    change P.scale r u / P.rate r u ≤ P.scale j u / P.rate j u
    apply (div_le_div_iff₀ hrpos hjpos).mpr
    calc
      _ ≤ P.scale r u * (P.rate r u * Real.exp g) :=
        mul_le_mul_of_nonneg_left hrate (Real.exp_pos _).le
      _ = _ := by rw [hscale]; ring
  · exact le_rfl

set_option maxHeartbeats 14000000 in
/-- The source bound is paid on the inherited clock. -/
theorem exists_joinSource_preceding_reference_bound_clockWithin (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (j : Fin m) (hj : j < (G.packet i sign).sourceBand q),
        ((G.packet i sign).source q).mechanism = .join j hj →
        ∀ z : ℂ, far.threshold.Ready (A.test i).path z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          G.sourcePrecision * (A.test i).path.joinCost (previousLevel p hp) z.re ≤
            ((G.packet i sign).source q).cost z := by
  obtain ⟨far, farClock, hbase, hjoin⟩ := exists_joinCost_antitone_threshold_clockWithin Q base clock
  refine ⟨far, farClock, hbase, ?_⟩
  intro i sign hp q j hj hmechanism z hready hactive
  have hband := (G.packet i sign).source_in_band q hactive
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hband.1
  have hjprev : j ≤ previousLevel p hp := by
    have hsource := (G.packet i sign).sourceBand_le q
    change j.val ≤ p.val - 1
    change j.val < ((G.packet i sign).sourceBand q).val at hj
    change ((G.packet i sign).sourceBand q).val ≤ p.val at hsource
    omega
  have hcost := ((G.packet i sign).source q).cost_comparison z hband
    (far.packet_ready i z.re hready) hactive
  rw [hmechanism] at hcost
  change ((G.packet i sign).source q).costLower * (A.test i).path.joinCost j z.re ≤
    ((G.packet i sign).source q).cost z at hcost
  have hnonneg : 0 ≤ (A.test i).path.joinCost j z.re :=
    div_nonneg (Real.exp_pos _).le
      ((A.test i).geometry.rates_positive sign j z.re
        (by rwa [(A.test i).geometry.common_start])).le
  exact (mul_le_mul_of_nonneg_left (hjoin i j (previousLevel p hp) z.re hu hready hjprev)
    G.sourcePrecision_positive.le).trans
    ((mul_le_mul_of_nonneg_right (G.source_cost i sign q) hnonneg).trans hcost)

#print axioms exists_dependent_leading_value_threshold_clockWithin
#print axioms exists_dependent_child_log_rate_threshold_clockWithin
#print axioms exists_band_dependent_first_child_real_error_threshold_clockWithin
#print axioms exists_small_reference_real_error_threshold_clockWithin
#print axioms exists_rate_ratio_half_gap_threshold_clockWithin
#print axioms exists_active_cutoffSource_cost_threshold_clockWithin
#print axioms exists_joinCost_antitone_threshold_clockWithin
#print axioms exists_joinSource_preceding_reference_bound_clockWithin

end Hilbert16.CleanRoom
