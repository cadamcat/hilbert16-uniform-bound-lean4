import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeLifted
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBoundedLifted
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BdPrefactorLifted
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRatioOrd
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.InvClockLifted
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LiftedArgs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.OrdLiftedArgs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.OrdPrefactorLifted
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixBallDefs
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
import Hilbert16.OneRateLayers.FlagPresentation
/-! # The outer retirement of an ordinary inner clock at the actual arguments -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-! ### Auxiliary estimates for the outer retirement of an ordinary inner clock -/

/-- Finite geometric sums are at most `r^m / (1 - r)`. -/
private lemma ordSB_geom_Ico_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m M : ℕ) :
    ∑ j ∈ Finset.Ico m M, r ^ j ≤ r ^ m / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, geom_sum_eq (ne_of_lt hr1)]
  rw [show r - 1 = -(1 - r) by ring, div_neg, ← neg_div, neg_sub, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ hpos.le
  have h1 : 0 ≤ r ^ m * r ^ (M - m) := mul_nonneg (pow_nonneg hr0 m) (pow_nonneg hr0 _)
  nlinarith

/-- The difference of two partial sums is a tail between the two lengths. -/
private lemma ordSB_range_sub_norm_le {E : Type*} [SeminormedAddCommGroup E] (g : ℕ → E)
    (J₁ J₂ : ℕ) :
    ‖∑ j ∈ Finset.range J₁, g j - ∑ j ∈ Finset.range J₂, g j‖ ≤
      ∑ j ∈ Finset.Ico (min J₁ J₂) (max J₁ J₂), ‖g j‖ := by
  rcases le_total J₁ J₂ with h | h
  · rw [min_eq_left h, max_eq_right h]
    have e := Finset.sum_Ico_eq_sub g h
    rw [norm_sub_rev, ← e]
    exact norm_sum_le _ _
  · rw [min_eq_right h, max_eq_left h]
    have e := Finset.sum_Ico_eq_sub g h
    rw [← e]
    exact norm_sum_le _ _

/-- A quadratic bound dominates a linear term plus a constant for large arguments. -/
private lemma ordSB_quad_threshold (c K D : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ L : ℝ, T ≤ L → K * L + D ≤ c * L ^ 2 := by
  refine ⟨max 1 ((K + D) / c + 1), le_max_left _ _, fun L hL => ?_⟩
  have h1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have h2 : (K + D) / c + 1 ≤ L := le_trans (le_max_right _ _) hL
  have h3 : K + D + c ≤ c * L := by
    have := (div_le_iff₀ hc).mp (show (K + D) / c ≤ L - 1 by linarith)
    nlinarith
  nlinarith

/-- `(3/8)^m` as an exponential. -/
private lemma ordSB_three_eighths_pow (m : ℕ) :
    ((3 : ℝ) / 8) ^ m = Real.exp (-(Real.log (8 / 3)) * m) := by
  have h : Real.exp (-(Real.log (8 / 3))) = 3 / 8 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [← h, ← Real.exp_nat_mul]
  ring_nf

/-- The exponential dominates half the square for nonnegative arguments. -/
private lemma ordSB_exp_ge_quad (L : ℝ) (hL : 0 ≤ L) : L ^ 2 / 2 ≤ Real.exp L := by
  have := Real.quadratic_le_exp_of_nonneg hL
  nlinarith [sq_nonneg L]

/-- The outer proportion is at most `1 / (8 max 1 G)` for the Gevrey constant `G` of any prefactor. -/
private lemma ordSB_propOuter_le_gevrey_inv (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    propOuter X G word sign n' ≤ 1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose) := by
  unfold propOuter
  dsimp only
  refine (min_le_left _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans ?_)))
  have hmem : 1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose) ∈
      (X.prefactors word sign n').image
        (fun π => 1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose)) :=
    Finset.mem_image_of_mem _ hπ
  exact (Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)

/-- The closed ball of ordinary parts of radius `(3/2)·ordRadius` lies in the geometric ordinary domain. -/
private lemma ordSB_closedBall_subset (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆ additiveGeomOrdDomain X G := by
  intro w hw
  have hr := additiveOrdRadius_pos X G
  unfold additiveGeomOrdDomain
  rw [Metric.mem_closedBall] at hw
  rw [Metric.mem_ball]
  linarith

/-- The ordinary inner clock is continuous on the closed ball of ordinary parts. -/
private lemma ordSB_clock0_continuousOn (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    ContinuousOn (chartClock0Ord G) (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) :=
  fun w hw =>
    (analyticAt_chartClock0Ord G
      (additiveGeomOrdDomain_subset_target X G (ordSB_closedBall_subset X G hw)).1.1.1.1.2).continuousAt.continuousWithinAt

/-- The bounded ordinary coordinates are continuous on the closed ball of ordinary parts. -/
private lemma ordSB_chartBoundedOrd_continuousOn (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    ContinuousOn (chartBoundedOrd G) (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) :=
  fun w hw =>
    (analyticAt_chartBoundedOrd G
      (fun idx => Set.mem_iInter.mp (additiveGeomOrdDomain_subset_target X G (ordSB_closedBall_subset X G hw)).1.1.2 idx)).continuousAt.continuousWithinAt

/-- The bounded ordinary coordinates lie in the room of the charge data on the closed ball. -/
private lemma ordSB_chartBoundedOrd_mem_room (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {w : ComplexSpace n} (hw : w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) :
    chartBoundedOrd G w ∈ X.room :=
  (additiveGeomOrdDomain_subset_target X G (ordSB_closedBall_subset X G hw)).1.2

/-- On the closed ball of ordinary parts the inner clock lies in the inner room and the slit plane. -/
private lemma ordSB_clock0_inner (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hv : G.clockExpression 0 = .ordinary v) (sign : Bool)
    {w : ComplexSpace n} (hw : w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) :
    chartClock0Ord G w ∈ additiveInnerRoom X.threshold X.angle sign ∧
      chartClock0Ord G w ∈ Complex.slitPlane :=
  ordinary_clock0_mem_innerRoom_on_geomOrd X G hv sign (ordSB_closedBall_subset X G hw)

/-- The bounded formal coefficients are continuous along the closed ball of ordinary parts. -/
private lemma ordSB_formal_continuousOn (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hv : G.clockExpression 0 = .ordinary v) (sign : Bool)
    (word : List (Fin a)) (n' : ℕ) (π : ℤ × ℕ) (κ : Fin 2 → ℕ) :
    ContinuousOn (fun w => X.boundedFormal word sign n' π κ (chartClock0Ord G w) (chartBoundedOrd G w))
      (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) := by
  have hA := X.boundedFormal_analytic word sign n' π κ
  have hmaps : Set.MapsTo (fun w => (chartClock0Ord G w, chartBoundedOrd G w))
      (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G))
      (additiveInnerRoom X.threshold X.angle sign ×ˢ X.room) :=
    fun w hw => ⟨(ordSB_clock0_inner X G hv sign hw).1, ordSB_chartBoundedOrd_mem_room X G hw⟩
  exact hA.continuousOn.comp
    ((ordSB_clock0_continuousOn X G).prodMk (ordSB_chartBoundedOrd_continuousOn X G)) hmaps

/-- The prefactor `q^{α/d} (log q)^e` is continuous along the closed ball of ordinary parts. -/
private lemma ordSB_prefactor_continuousOn (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hv : G.clockExpression 0 = .ordinary v) (sign : Bool)
    (α : ℤ) (e : ℕ) :
    ContinuousOn (fun w => chargePower X.denominator α (chartClock0Ord G w) *
        Complex.log (chartClock0Ord G w) ^ e)
      (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) := by
  intro w hw
  have hsl := (ordSB_clock0_inner X G hv sign hw).2
  have hq := (ordSB_clock0_continuousOn X G) w hw
  have h1 : ContinuousWithinAt (fun w => chartClock0Ord G w ^ ((α : ℂ) / (X.denominator : ℂ)))
      (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) w :=
    ((continuousAt_cpow_const hsl).comp (analyticAt_chartClock0Ord G
      (additiveGeomOrdDomain_subset_target X G (ordSB_closedBall_subset X G hw)).1.1.1.1.2
        ).continuousAt).continuousWithinAt
  have h2 : ContinuousWithinAt (fun w => Complex.log (chartClock0Ord G w) ^ e)
      (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) w :=
    (((continuousAt_clog hsl).comp (analyticAt_chartClock0Ord G
      (additiveGeomOrdDomain_subset_target X G (ordSB_closedBall_subset X G hw)).1.1.1.1.2
        ).continuousAt)).pow e |>.continuousWithinAt
  unfold chargePower
  exact h1.mul h2

/-- A continuous function on the closed ball of ordinary parts is bounded there. -/
private lemma ordSB_bounded_on_ball (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (f : ComplexSpace n → ℂ)
    (hf : ContinuousOn f (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G))) :
    ∃ M : ℝ, ∀ w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G), ‖f w‖ ≤ M :=
  (isCompact_closedBall _ _).exists_bound_of_continuousOn hf


/-- Square minus triangle: the terms with `i + j ≥ N` are small when the two bases are. -/
private lemma ordSB_square_sub_triangle (N : ℕ) (t : ℕ → ℕ → ℂ) (u v : ℂ) (ε A M : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hA : 1 ≤ A) (hM : 0 ≤ M)
    (ht : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, ‖t i j‖ ≤ M) (hu : ‖u‖ ≤ ε)
    (hv : ‖v‖ ≤ ε * A) :
    ‖(∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, t i j * u ^ i * v ^ j) -
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), t i j * u ^ i * v ^ j‖ ≤
      (N : ℝ) * N * M * ε ^ N * A ^ N := by
  have hterm : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.Ico (N - i) N,
      ‖t i j * u ^ i * v ^ j‖ ≤ M * ε ^ N * A ^ N := by
    intro i hi j hj
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico] at hj
    have hij : N ≤ i + j := by omega
    have hjN : j ≤ N := hj.2.le
    have hA0 : 0 ≤ A := by linarith
    have hjN' : j ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    calc ‖t i j * u ^ i * v ^ j‖ = ‖t i j‖ * ‖u‖ ^ i * ‖v‖ ^ j := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
      _ ≤ M * ε ^ i * (ε * A) ^ j := by
          have h1 := ht i (Finset.mem_range.mpr hi) j hjN'
          have h2 : ‖u‖ ^ i ≤ ε ^ i := pow_le_pow_left₀ (norm_nonneg _) hu i
          have h3 : ‖v‖ ^ j ≤ (ε * A) ^ j := pow_le_pow_left₀ (norm_nonneg _) hv j
          exact mul_le_mul (mul_le_mul h1 h2 (by positivity) hM) h3 (by positivity)
            (by positivity)
      _ = M * (ε ^ (i + j)) * A ^ j := by rw [mul_pow, pow_add]; ring
      _ ≤ M * ε ^ N * A ^ N := by
          have h4 : ε ^ (i + j) ≤ ε ^ N := pow_le_pow_of_le_one hε0 hε1 hij
          have h5 : A ^ j ≤ A ^ N := pow_le_pow_right₀ hA hjN
          exact mul_le_mul (mul_le_mul_of_nonneg_left h4 hM) h5 (by positivity)
            (by positivity)
  have hsplit : ∀ i ∈ Finset.range N,
      (∑ j ∈ Finset.range N, t i j * u ^ i * v ^ j) -
          (∑ j ∈ Finset.range (N - i), t i j * u ^ i * v ^ j) =
        ∑ j ∈ Finset.Ico (N - i) N, t i j * u ^ i * v ^ j := by
    intro i _
    have h := Finset.sum_range_add_sum_Ico (fun j => t i j * u ^ i * v ^ j) (Nat.sub_le N i)
    linear_combination -h
  have hrw : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, t i j * u ^ i * v ^ j) -
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), t i j * u ^ i * v ^ j) =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico (N - i) N, t i j * u ^ i * v ^ j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hsplit
  rw [hrw]
  have hA0 : 0 ≤ A := by linarith
  have hK : 0 ≤ M * ε ^ N * A ^ N := by positivity
  calc ‖∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico (N - i) N, t i j * u ^ i * v ^ j‖
      ≤ ∑ i ∈ Finset.range N, ‖∑ j ∈ Finset.Ico (N - i) N, t i j * u ^ i * v ^ j‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range N, (N : ℝ) * (M * ε ^ N * A ^ N) := by
        refine Finset.sum_le_sum fun i hi => ?_
        calc ‖∑ j ∈ Finset.Ico (N - i) N, t i j * u ^ i * v ^ j‖
            ≤ ∑ j ∈ Finset.Ico (N - i) N, ‖t i j * u ^ i * v ^ j‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.Ico (N - i) N, (M * ε ^ N * A ^ N) :=
              Finset.sum_le_sum fun j hj => hterm i hi j hj
          _ = (Finset.Ico (N - i) N).card • (M * ε ^ N * A ^ N) := Finset.sum_const _
          _ ≤ (N : ℝ) * (M * ε ^ N * A ^ N) := by
              rw [nsmul_eq_mul]
              apply mul_le_mul_of_nonneg_right _ hK
              have hc : (Finset.Ico (N - i) N).card ≤ N := by
                rw [Nat.card_Ico]; omega
              exact_mod_cast hc
    _ = (N : ℝ) * N * M * ε ^ N * A ^ N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- The difference of two partial sums of a family bounded geometrically between the lengths. -/
private lemma ordSB_fringe_tail_le (g : ℕ → ℂ) (C r : ℝ) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (J₁ J₂ : ℕ) (hg : ∀ j, min J₁ J₂ ≤ j → j < max J₁ J₂ → ‖g j‖ ≤ C * r ^ j) :
    ‖∑ j ∈ Finset.range J₁, g j - ∑ j ∈ Finset.range J₂, g j‖ ≤ C * (r ^ (min J₁ J₂) / (1 - r)) := by
  refine (ordSB_range_sub_norm_le g J₁ J₂).trans ?_
  calc ∑ j ∈ Finset.Ico (min J₁ J₂) (max J₁ J₂), ‖g j‖
      ≤ ∑ j ∈ Finset.Ico (min J₁ J₂) (max J₁ J₂), C * r ^ j :=
        Finset.sum_le_sum fun j hj => hg j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
    _ = C * ∑ j ∈ Finset.Ico (min J₁ J₂) (max J₁ J₂), r ^ j := by rw [Finset.mul_sum]
    _ ≤ C * (r ^ (min J₁ J₂) / (1 - r)) :=
        mul_le_mul_of_nonneg_left (ordSB_geom_Ico_le hr0 hr1 _ _) hC

/-- The threshold for the exponential tail `(3/8)^m ≤ e^{-K L}`. -/
private lemma ordSB_tail_exp_le (s K L : ℝ) (m : ℕ) (hs : 0 < s) (hL : 0 ≤ L)
    (hm : s / 16 * Real.exp L - 1 ≤ (m : ℝ))
    (hT : K * L + Real.log (8 / 3) ≤ Real.log (8 / 3) * s / 32 * L ^ 2) :
    ((3 : ℝ) / 8) ^ m ≤ Real.exp (-(K * L)) := by
  have hc : 0 < Real.log (8 / 3) := Real.log_pos (by norm_num)
  have he := ordSB_exp_ge_quad L hL
  have hm2 : s * L ^ 2 / 32 - 1 ≤ (m : ℝ) := by nlinarith
  have h3 : Real.log (8 / 3) * (s * L ^ 2 / 32 - 1) ≤ Real.log (8 / 3) * (m : ℝ) :=
    mul_le_mul_of_nonneg_left hm2 hc.le
  rw [ordSB_three_eighths_pow]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- A Gevrey-type term of the fringe, multiplied by the `Q⁻¹`-power, is bounded by a geometric term. -/
private lemma ordSB_gevrey_term_le (G s L : ℝ) (hG : 0 < G) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hGs : G * s ≤ 1 / 8) (j : ℕ) (hj : (j : ℝ) ≤ 3 * s * Real.exp L) (F : ℝ)
    (hF : F ≤ G ^ (j + 1) * (j.factorial : ℝ)) :
    F * Real.exp (-L) ^ j ≤ G * (3 / 8) ^ j := by
  have hexp : Real.exp L * Real.exp (-L) = 1 := by rw [← Real.exp_add]; simp
  have hexp_pos : 0 < Real.exp (-L) := Real.exp_pos _
  have hje : (j : ℝ) * Real.exp (-L) ≤ 3 * s := by
    have := mul_le_mul_of_nonneg_right hj hexp_pos.le
    nlinarith
  have hfac : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
  have hGj : G * ((j : ℝ) * Real.exp (-L)) ≤ 3 / 8 := by nlinarith
  have hpow : (G * ((j : ℝ) * Real.exp (-L))) ^ j ≤ (3 / 8) ^ j :=
    pow_le_pow_left₀ (by positivity) hGj j
  calc F * Real.exp (-L) ^ j ≤ G ^ (j + 1) * (j.factorial : ℝ) * Real.exp (-L) ^ j :=
        mul_le_mul_of_nonneg_right hF (by positivity)
    _ ≤ G ^ (j + 1) * (j : ℝ) ^ j * Real.exp (-L) ^ j := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = G * (G * ((j : ℝ) * Real.exp (-L))) ^ j := by
        rw [pow_succ, mul_pow, mul_pow]; ring
    _ ≤ G * (3 / 8) ^ j := mul_le_mul_of_nonneg_left hpow hG.le

/-- The ratio argument of the fringe is small against the anchor: `‖ζ₀‖^d R < 64 ‖q‖`. -/
private lemma ordSB_zeta0_ratio (d : ℕ) (hd : d ≠ 0) (q Λ : ℂ) (hq : q ≠ 0) (R : ℝ)
    (hR : R ≤ 4 * Real.exp Λ.re) (hR0 : 0 ≤ R) :
    ‖Complex.exp ((Complex.log q - Λ) / d)‖ ^ d * R < 64 * ‖q‖ := by
  have hnq : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have key : ‖Complex.exp ((Complex.log q - Λ) / d)‖ ^ d = ‖q‖ * Real.exp (-Λ.re) := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul, Complex.div_natCast_re, Complex.sub_re,
      Complex.log_re]
    rw [show (d : ℝ) * ((Real.log ‖q‖ - Λ.re) / d) = Real.log ‖q‖ - Λ.re by field_simp,
      Real.exp_sub, Real.exp_log hnq, Real.exp_neg, div_eq_mul_inv]
  rw [key]
  have hexp : Real.exp Λ.re * Real.exp (-Λ.re) = 1 := by rw [← Real.exp_add]; simp
  have hexp_pos : 0 < Real.exp (-Λ.re) := Real.exp_pos _
  have h1 : ‖q‖ * Real.exp (-Λ.re) * R ≤ ‖q‖ * Real.exp (-Λ.re) * (4 * Real.exp Λ.re) :=
    mul_le_mul_of_nonneg_left hR (by positivity)
  have hexp' : Real.exp (-Λ.re) * Real.exp Λ.re = 1 := by rw [← Real.exp_add]; simp
  have h2 : ‖q‖ * Real.exp (-Λ.re) * (4 * Real.exp Λ.re) = 4 * ‖q‖ := by
    have e : ‖q‖ * Real.exp (-Λ.re) * (4 * Real.exp Λ.re) =
        4 * ‖q‖ * (Real.exp (-Λ.re) * Real.exp Λ.re) := by ring
    rw [e, hexp']
    ring
  linarith

/-- The window of the bin anchor: `exp Re Λ ≤ 4 binAnchor p` and `binAnchor p ≤ 4 exp Re Λ`
when `Re Λ` differs from `p/16` by at most `1/4 + 9/64`. -/
private lemma ordSB_window (p : ℤ) (L0 ℓ : ℝ) (hℓ : |ℓ| ≤ 9 / 64) (hp : |16 * L0 - p| ≤ 4) :
    Real.exp (L0 + ℓ) ≤ 4 * Real.exp ((p : ℝ) / 16) ∧
      Real.exp ((p : ℝ) / 16) ≤ 4 * Real.exp (L0 + ℓ) := by
  rw [abs_le] at hℓ hp
  have hδ1 : L0 + ℓ - (p : ℝ) / 16 ≤ 1 / 2 := by linarith [hℓ.2, hp.2]
  have hδ2 : -(1 / 2) ≤ L0 + ℓ - (p : ℝ) / 16 := by linarith [hℓ.1, hp.1]
  have he : Real.exp (1 / 2) ≤ 4 := by
    have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
    norm_num at h
    linarith
  have hup : Real.exp (L0 + ℓ - (p : ℝ) / 16) ≤ 4 :=
    le_trans (Real.exp_le_exp.mpr hδ1) he
  have hlo : Real.exp (-(L0 + ℓ - (p : ℝ) / 16)) ≤ 4 :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) he
  have e1 : Real.exp (L0 + ℓ) = Real.exp ((p : ℝ) / 16) * Real.exp (L0 + ℓ - (p : ℝ) / 16) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((p : ℝ) / 16) = Real.exp (L0 + ℓ) * Real.exp (-(L0 + ℓ - (p : ℝ) / 16)) := by
    rw [← Real.exp_add]; congr 1; ring
  constructor
  · have h := mul_le_mul_of_nonneg_left hup (Real.exp_pos ((p : ℝ) / 16)).le
    rw [e1]
    linarith
  · have h := mul_le_mul_of_nonneg_left hlo (Real.exp_pos (L0 + ℓ)).le
    rw [e2]
    linarith

/-- The geometric identities of the lifted logarithm at the geometric point of an input. -/
private lemma ordSB_geom_identities (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (x : ComplexSpace (n + k))
    (hq : chartClock0Val G x ≠ 0)
    (hθ : ‖additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)‖ < 1) :
    Complex.exp (outerLiftedLog hmodel X G x) = chartClock1Val G x ∧
    invClockQ hmodel X G (additiveGeomPoint hmodel X G x) =
      Complex.exp (-outerLiftedLog hmodel X G x) ∧
    additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G x) =
      chargeLiftedArguments X.denominator (chartClock0Val G x) (outerLiftedLog hmodel X G x) ∧
    (additiveGeomPoint hmodel X G x).1 (slotHQ m) *
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)) =
      Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) := by
  obtain ⟨h1, h2⟩ := invClockQ_geomPoint_lifted hmodel X G x hθ
  refine ⟨h1, h2, additiveSmallArgs_geomPoint_lifted_ordinary hmodel X G hc x hq, ?_⟩
  obtain ⟨hg, -, -, -, -⟩ := additiveGeom_argument_formulas hmodel X G x
  have hy : (additiveGeomPoint hmodel X G x).1 (slotHQ m) =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x) := hg
  rw [hy, unitPower, ← Complex.exp_add, outerLiftedLog]
  congr 1
  push_cast
  ring

/-- The two sums of the statement, written in the lifted logarithm `Λ` at the geometric point. -/
private lemma ordSB_split (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (word : List (Fin a)) (sign : Bool) (n' N : ℕ) (p : ℤ)
    (x : ComplexSpace (n + k))
    (hq : chartClock0Val G x ≠ 0)
    (hθ : ‖additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)‖ < 1) :
    (∑ e ∈ fringeTermIndex X word sign n',
        flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' e.1.2.1 e.2) x *
          boundedPrefactorOrd hmodel X G n' e.1.2.1 e.2 (complexOrdinaryPart x) *
          additivePrefix_boundedFringeKernel hmodel X G word sign n' e.1 (logChoiceUnitCount e.2) p
            ((additiveGeomPoint hmodel X G x).1, ((0 : ℂ), complexOrdinaryPart x))) -
      ∑ e ∈ boundedTermIndex X word sign n',
        flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' e.1.1 e.2) x *
          boundedPrefactorOrd hmodel X G n' e.1.1 e.2 (complexOrdinaryPart x) *
          additiveBoundedInner hmodel X G word sign n' e.1 (logChoiceUnitCount e.2) N
            ((additiveGeomPoint hmodel X G x).1, ((0 : ℂ), complexOrdinaryPart x)) =
      Complex.exp (-(n' : ℂ) * (chartClock1Val G x - chartClock0Val G x)) *
        (chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n')
            (binOrderOuter X G word sign n' p) (binAnchor p) (chartClock0Val G x)
            (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) -
          ∑ π ∈ X.boundedPrefactors word sign n',
            (Complex.exp ((π.1 : ℂ) * outerLiftedLog hmodel X G x / X.denominator) *
                outerLiftedLog hmodel X G x ^ π.2) *
              ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
                X.boundedFormal word sign n' π ![i, j] (chartClock0Val G x)
                    (chartBoundedOrd G (complexOrdinaryPart x)) *
                  Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) ^ i *
                  (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) *
                    outerLiftedLog hmodel X G x) ^ j) := by
  obtain ⟨hexpΛ, hinv, hsmall, hslot⟩ := ordSB_geom_identities hmodel X G hc x hq hθ
  have hqord : chartClock0Ord G (complexOrdinaryPart x) = chartClock0Val G x :=
    (chartClock0Val_ordinary G hc x).symm
  have hgeom : ((additiveGeomPoint hmodel X G x).1, complexOrdinaryPart x) =
      additiveGeomPoint hmodel X G x := rfl
  have hsa2 : additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G x) 2 =
      Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x := by
    rw [hsmall]
    rfl
  -- the fringe kernel of a prefactor and a log choice
  have hKer : ∀ (π : ℤ × ℤ × ℕ × ℕ) (δ : Fin π.2.2.2 → Option (Fin m)),
      additivePrefix_boundedFringeKernel hmodel X G word sign n' π (logChoiceUnitCount δ) p
          ((additiveGeomPoint hmodel X G x).1, ((0 : ℂ), complexOrdinaryPart x)) =
        boundedFringePrefactorUnit hmodel X G π (logChoiceUnitCount δ) (additiveGeomPoint hmodel X G x) *
          ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
            X.fringe word sign n' π jQ (binAnchor p) (chartClock0Val G x)
              (chargeLiftedArguments X.denominator (chartClock0Val G x) (outerLiftedLog hmodel X G x))
              (chartBoundedOrd G (complexOrdinaryPart x)) *
              Complex.exp (-outerLiftedLog hmodel X G x) ^ jQ := by
    intro π δ
    unfold additivePrefix_boundedFringeKernel
    dsimp only
    rw [hgeom]
    simp only [hqord, hsmall, hinv]
  -- the bounded inner function of a prefactor and a log choice
  have hKerB : ∀ (π : ℤ × ℕ) (δ : Fin π.2 → Option (Fin m)),
      additiveBoundedInner hmodel X G word sign n' π (logChoiceUnitCount δ) N
          ((additiveGeomPoint hmodel X G x).1, ((0 : ℂ), complexOrdinaryPart x)) =
        boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ) (additiveGeomPoint hmodel X G x) *
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            X.boundedFormal word sign n' π ![i, j] (chartClock0Val G x)
                (chartBoundedOrd G (complexOrdinaryPart x)) *
              Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) ^ i *
              (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) *
                outerLiftedLog hmodel X G x) ^ j := by
    intro π δ
    unfold additiveBoundedInner
    dsimp only
    rw [hgeom]
    simp only [hqord, hslot, hsa2]
  -- the fringe sum
  have hF : (∑ e ∈ fringeTermIndex X word sign n',
        flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' e.1.2.1 e.2) x *
          boundedPrefactorOrd hmodel X G n' e.1.2.1 e.2 (complexOrdinaryPart x) *
          additivePrefix_boundedFringeKernel hmodel X G word sign n' e.1 (logChoiceUnitCount e.2) p
            ((additiveGeomPoint hmodel X G x).1, ((0 : ℂ), complexOrdinaryPart x))) =
      Complex.exp (-(n' : ℂ) * (chartClock1Val G x - chartClock0Val G x)) *
        chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n')
          (binOrderOuter X G word sign n' p) (binAnchor p) (chartClock0Val G x)
          (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) := by
    unfold fringeTermIndex
    rw [Finset.sum_sigma, chargeLiftedFringeTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hδ := boundedFringePrefactor_sum_lifted hmodel X G hc n' π x
    dsimp only
    simp only [hKer]
    rw [← mul_assoc, ← hδ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun δ _ => by ring
  -- the bounded sum
  have hB : (∑ e ∈ boundedTermIndex X word sign n',
        flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' e.1.1 e.2) x *
          boundedPrefactorOrd hmodel X G n' e.1.1 e.2 (complexOrdinaryPart x) *
          additiveBoundedInner hmodel X G word sign n' e.1 (logChoiceUnitCount e.2) N
            ((additiveGeomPoint hmodel X G x).1, ((0 : ℂ), complexOrdinaryPart x))) =
      Complex.exp (-(n' : ℂ) * (chartClock1Val G x - chartClock0Val G x)) *
        ∑ π ∈ X.boundedPrefactors word sign n',
          (Complex.exp ((π.1 : ℂ) * outerLiftedLog hmodel X G x / X.denominator) *
              outerLiftedLog hmodel X G x ^ π.2) *
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              X.boundedFormal word sign n' π ![i, j] (chartClock0Val G x)
                  (chartBoundedOrd G (complexOrdinaryPart x)) *
                Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) ^ i *
                (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) *
                  outerLiftedLog hmodel X G x) ^ j := by
    unfold boundedTermIndex
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hδ := boundedPrefactor_sum_lifted hmodel X G hc n' π x
    dsimp only
    simp only [hKerB]
    rw [← mul_assoc, ← hδ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun δ _ => by ring
  rw [hF, hB]
  ring

/-- The outer proportion lies below the lifted proportion of the charge. -/
private lemma ordSB_propOuter_le_lifted (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) :
    propOuter X G word sign n' ≤ X.liftedProportion word sign n' := by
  unfold AdditiveChargeData.liftedProportion
  refine (Finset.le_fold_min _).mpr ⟨?_, ?_⟩
  · unfold propOuter
    dsimp only
    refine le_trans ((min_le_left _ _).trans (min_le_left _ _)) ?_
    norm_num
  · intro x hx
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hx
    exact ordSB_propOuter_le_gevrey_inv X G word sign n' π hπ

/-- The pointwise estimate of the outer retirement, with all constants given. -/
private lemma ordSB_pointwise (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (word : List (Fin a)) (sign : Bool) (n' N : ℕ)
    (hN : 0 < N) (P P' : ℕ) (bβ : ℝ) (hPP : P ≤ P')
    (hPf : ∀ π ∈ X.prefactors word sign n', π.2.2.2 ≤ P')
    (hPb : ∀ π ∈ X.boundedPrefactors word sign n', π.2 ≤ P')
    (hβ0 : 0 ≤ bβ)
    (hβf : ∀ π ∈ X.prefactors word sign n', |(π.2.1 : ℝ)| / X.denominator ≤ bβ)
    (hβb : ∀ π ∈ X.boundedPrefactors word sign n', |(π.1 : ℝ)| / X.denominator ≤ bβ)
    (s : ℝ) (hs : s = propOuter X G word sign n') (hs_pos : 0 < s)
    (hsG : ∀ π ∈ X.prefactors word sign n', (X.fringe_gevrey word sign n' π).choose * s ≤ 1 / 8)
    (Bq : ℝ)
    (hBq : ∀ w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G),
      ‖chartClock0Ord G w‖ ≤ Bq)
    (Mtot : ℝ) (hMtot0 : 0 ≤ Mtot)
    (hMtot : ∀ π ∈ X.boundedPrefactors word sign n', ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
      ∀ w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G),
        ‖X.boundedFormal word sign n' π ![i, j] (chartClock0Ord G w) (chartBoundedOrd G w)‖ ≤ Mtot)
    (Mp : ℤ × ℤ × ℕ × ℕ → ℝ)
    (hMp : ∀ π ∈ X.prefactors word sign n', ∀ w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G),
      ‖chargePower X.denominator π.1 (chartClock0Ord G w) * Complex.log (chartClock0Ord G w) ^ π.2.2.1‖ ≤
        Mp π)
    (Tbt Cbt : ℝ) (hCbt : 0 < Cbt)
    (hbt : ∀ q : ℂ, q ∈ additiveInnerRoom X.threshold X.angle sign → ‖q‖ ≤ Bq →
      ∀ Λ : ℂ, Tbt < Λ.re → chargeLiftedArguments X.denominator q Λ ∈ Metric.ball 0 (X.radius / 2) →
      ∀ w ∈ X.room, ∀ R : ℝ, Real.exp Λ.re ≤ 4 * R → R ≤ 4 * Real.exp Λ.re →
      ∀ J : ℕ, s / 4 * Real.exp Λ.re ≤ 2 * (J : ℝ) → (J : ℝ) ≤ s / 4 * Real.exp Λ.re →
        ‖chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') J R q Λ w -
            chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word sign n')
              (X.boundedFormal word sign n') q Λ w‖ ≤
          Cbt * (1 + ‖Λ‖) ^ P * (Real.exp (-Λ.re / X.denominator) * (1 + ‖Λ‖)) ^ N)
    (Tq : ℝ)
    (hTq : ∀ L : ℝ, Tq ≤ L →
      ((N : ℝ) / X.denominator) * L + Real.log (8 / 3) ≤ Real.log (8 / 3) * s / 32 * L ^ 2)
    (Tfin : ℝ) (hTfin : ∀ L : ℝ, Tfin < L → Tbt < L ∧ Tq ≤ L ∧ 0 ≤ L ∧ 8 ≤ s * Real.exp L) :
    ∀ (p : ℤ) (x : ComplexSpace (n + k)),
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      additiveGeomPoint hmodel X G x ∈ additiveGeomMidRoom hmodel X G →
      ‖additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G x)‖ < X.radius / 2 →
      Tfin < (outerLiftedLog hmodel X G x).re →
      |16 * (outerLeadLog hmodel G x).re - p| ≤ 4 →
      ‖chartClock0Val G x‖ < binAnchor p →
      ‖(∑ e ∈ fringeTermIndex X word sign n',
            flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' e.1.2.1 e.2) x *
              boundedPrefactorOrd hmodel X G n' e.1.2.1 e.2 (complexOrdinaryPart x) *
              additivePrefix_boundedFringeKernel hmodel X G word sign n' e.1 (logChoiceUnitCount e.2) p
                ((additiveGeomPoint hmodel X G x).1, ((0 : ℂ), complexOrdinaryPart x))) -
          ∑ e ∈ boundedTermIndex X word sign n',
            flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' e.1.1 e.2) x *
              boundedPrefactorOrd hmodel X G n' e.1.1 e.2 (complexOrdinaryPart x) *
              additiveBoundedInner hmodel X G word sign n' e.1 (logChoiceUnitCount e.2) N
                ((additiveGeomPoint hmodel X G x).1, ((0 : ℂ), complexOrdinaryPart x))‖ ≤
        ((∑ π ∈ X.prefactors word sign n', |Mp π| * (X.fringe_gevrey word sign n' π).choose * (8 / 5)) +
            Cbt + ∑ π ∈ X.boundedPrefactors word sign n', (N : ℝ) * N * Mtot) *
          ‖Complex.exp (-(n' : ℂ) * (chartClock1Val G x - chartClock0Val G x))‖ *
          (1 + ‖outerLiftedLog hmodel X G x‖) ^ (P' + N) *
          Real.exp (-(((N : ℝ) / X.denominator - bβ) * (outerLiftedLog hmodel X G x).re)) := by
  intro p x hball hmid hsm hT hwin hR
  obtain ⟨-, hθQ, -, -⟩ := hmid
  have hθ : ‖additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)‖ < 1 := by linarith
  have hqeq : chartClock0Val G x = chartClock0Ord G (complexOrdinaryPart x) :=
    chartClock0Val_ordinary G hc x
  have hball' : complexOrdinaryPart x ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) :=
    Metric.ball_subset_closedBall hball
  have hq_mem : chartClock0Val G x ∈ additiveInnerRoom X.threshold X.angle sign := by
    rw [hqeq]
    exact (ordSB_clock0_inner X G hc sign hball').1
  have hq0 : chartClock0Val G x ≠ 0 := by
    intro h0
    have hre := hq_mem
    simp only [additiveInnerRoom, Set.mem_setOf_eq] at hre
    rw [h0, Complex.zero_re] at hre
    linarith [hre.1, X.threshold_large]
  obtain ⟨-, -, hsm_eq, -⟩ := ordSB_geom_identities hmodel X G hc x hq0 hθ
  rw [ordSB_split hmodel X G hc word sign n' N p x hq0 hθ, norm_mul]
  obtain ⟨hTbt, hTq', hL0, hs8⟩ := hTfin _ hT
  -- the real part `L` of the lifted logarithm
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (outerLiftedLog hmodel X G x).re := ⟨_, rfl⟩
  rw [← hL] at hTbt hTq' hL0 hs8 ⊢
  -- window of the bin anchor
  have hΘ' : ‖additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)‖ ≤ 3 / 32 := hθQ
  have hx1 : ‖(1 : ℂ) + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)‖ ≤ 1 + 3 / 32 := by
    have := norm_add_le (1 : ℂ) (additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x))
    rw [norm_one] at this
    linarith
  have hx2 : 1 - 3 / 32 ≤ ‖(1 : ℂ) + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x))
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have hℓ : |(Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x))).re| ≤ 9 / 64 := by
    rw [Complex.log_re]
    generalize ‖(1 : ℂ) + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)‖ = y at hx1 hx2 ⊢
    have hy0 : 0 < y := by linarith
    have h1 := Real.log_le_sub_one_of_pos hy0
    have h2 := Real.one_sub_inv_le_log_of_pos hy0
    have h3 : y⁻¹ ≤ 32 / 29 := by
      rw [inv_eq_one_div, div_le_iff₀ hy0]
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hLsplit : L = (outerLeadLog hmodel G x).re +
      (Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x))).re := by
    rw [hL]
    simp [outerLiftedLog, Complex.add_re]
  have hwin' := ordSB_window p (outerLeadLog hmodel G x).re _ hℓ hwin
  rw [← hLsplit] at hwin'
  have hR1 : Real.exp L ≤ 4 * binAnchor p := by
    unfold binAnchor
    exact hwin'.1
  have hR2 : binAnchor p ≤ 4 * Real.exp L := by
    unfold binAnchor
    exact hwin'.2
  have hR0 : 0 ≤ binAnchor p := (binAnchor_pos p).le
  have hsL : 0 ≤ s * Real.exp L := (mul_pos hs_pos (Real.exp_pos _)).le
  have hexpL : 0 < Real.exp L := Real.exp_pos _
  -- the two bin orders
  obtain ⟨J', hJ'⟩ : ∃ J' : ℕ, J' = ⌊s / 4 * Real.exp L⌋₊ := ⟨_, rfl⟩
  have hJ2 : (J' : ℝ) ≤ s / 4 * Real.exp L := by
    rw [hJ']
    exact Nat.floor_le (mul_nonneg (by linarith) hexpL.le)
  have hJ2' : s / 4 * Real.exp L < (J' : ℝ) + 1 := by
    rw [hJ']
    exact Nat.lt_floor_add_one _
  have hJ1 : s / 4 * Real.exp L ≤ 2 * (J' : ℝ) := by linarith
  have hJ'_le : (J' : ℝ) ≤ 3 * s * Real.exp L := by linarith
  have hJ'_ge : s / 16 * Real.exp L - 1 ≤ (J' : ℝ) := by linarith
  obtain ⟨Jp, hJp⟩ : ∃ Jp : ℕ, Jp = binOrderOuter X G word sign n' p := ⟨_, rfl⟩
  have hJp_le : (Jp : ℝ) ≤ 3 * s * Real.exp L := by
    rw [hJp]
    unfold binOrderOuter
    rw [← hs]
    calc ((⌊3 / 4 * s * binAnchor p⌋₊ : ℕ) : ℝ) ≤ 3 / 4 * s * binAnchor p :=
          Nat.floor_le (mul_nonneg (by linarith) hR0)
      _ ≤ 3 / 4 * s * (4 * Real.exp L) := mul_le_mul_of_nonneg_left hR2 (by linarith)
      _ = 3 * s * Real.exp L := by ring
  have hJp_ge : s / 16 * Real.exp L - 1 ≤ (Jp : ℝ) := by
    have h1 := Nat.lt_floor_add_one (3 / 4 * s * binAnchor p)
    have hR' : Real.exp L / 4 ≤ binAnchor p := by linarith
    have h2 : s * (Real.exp L / 4) ≤ s * binAnchor p := mul_le_mul_of_nonneg_left hR' hs_pos.le
    rw [hJp]
    unfold binOrderOuter
    rw [← hs]
    linarith
  -- the exponential tail
  have hm : s / 16 * Real.exp L - 1 ≤ ((min Jp J' : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min hJp_ge hJ'_ge
  have hTail := ordSB_tail_exp_le s ((N : ℝ) / X.denominator) L (min Jp J') hs_pos hL0 hm
    (hTq L hTq')
  rw [← hJp]
  have hRe : (outerLiftedLog hmodel X G x).re = L := hL.symm
  have hqB : ‖chartClock0Val G x‖ ≤ Bq := by
    rw [hqeq]
    exact hBq _ hball'
  have hw0 : chartBoundedOrd G (complexOrdinaryPart x) ∈ X.room :=
    ordSB_chartBoundedOrd_mem_room X G hball'
  have hargs : chargeLiftedArguments X.denominator (chartClock0Val G x) (outerLiftedLog hmodel X G x) ∈
      Metric.ball 0 (X.radius / 2) := by
    rw [← hsm_eq]
    exact mem_ball_zero_iff.mpr hsm
  have hζ : chargeLiftedArguments X.denominator (chartClock0Val G x) (outerLiftedLog hmodel X G x) ∈
      Metric.ball 0 X.radius :=
    mem_ball_zero_iff.mpr (by have := mem_ball_zero_iff.mp hargs; linarith [X.radius_positive])
  have hR1' : Real.exp (outerLiftedLog hmodel X G x).re ≤ 4 * binAnchor p := by
    rw [hRe]; exact hR1
  have hR2' : binAnchor p ≤ 4 * Real.exp (outerLiftedLog hmodel X G x).re := by
    rw [hRe]; exact hR2
  have hR0 : 0 ≤ binAnchor p := (binAnchor_pos p).le
  have hA1 : 1 ≤ 1 + ‖outerLiftedLog hmodel X G x‖ := by
    linarith [norm_nonneg (outerLiftedLog hmodel X G x)]
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (1 + ‖outerLiftedLog hmodel X G x‖) ^ (P' + N) *
      Real.exp (-(((N : ℝ) / X.denominator - bβ) * L)) := ⟨_, rfl⟩
  have hE1 : 1 ≤ Real.exp (bβ * L) := Real.one_le_exp (mul_nonneg hβ0 hL0)
  have hexp0 : 0 ≤ Real.exp (-((N : ℝ) / X.denominator * L)) := (Real.exp_pos _).le
  have hFexp : Real.exp (-(((N : ℝ) / X.denominator - bβ) * L)) =
      Real.exp (bβ * L) * Real.exp (-((N : ℝ) / X.denominator * L)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hεN : Real.exp (-L / X.denominator) ^ N = Real.exp (-((N : ℝ) / X.denominator * L)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hpow : (1 + ‖outerLiftedLog hmodel X G x‖) ^ P * (1 + ‖outerLiftedLog hmodel X G x‖) ^ N ≤
      (1 + ‖outerLiftedLog hmodel X G x‖) ^ (P' + N) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hA1 (by omega)
  have hT1small : Real.exp (bβ * L) * (1 + ‖outerLiftedLog hmodel X G x‖) ^ P' *
      Real.exp (-((N : ℝ) / X.denominator * L)) ≤ F := by
    rw [hF, hFexp]
    have hp : (1 + ‖outerLiftedLog hmodel X G x‖) ^ P' ≤ (1 + ‖outerLiftedLog hmodel X G x‖) ^ (P' + N) :=
      pow_le_pow_right₀ hA1 (by omega)
    calc Real.exp (bβ * L) * (1 + ‖outerLiftedLog hmodel X G x‖) ^ P' * Real.exp (-((N : ℝ) / X.denominator * L))
        = (1 + ‖outerLiftedLog hmodel X G x‖) ^ P' * (Real.exp (bβ * L) * Real.exp (-((N : ℝ) / X.denominator * L))) := by
          ring
      _ ≤ (1 + ‖outerLiftedLog hmodel X G x‖) ^ (P' + N) * (Real.exp (bβ * L) * Real.exp (-((N : ℝ) / X.denominator * L))) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
  -- the norms of the exponentials of the lifted logarithm
  have hexpgen : ∀ (β : ℤ) (b0 : ℝ), |(β : ℝ)| / X.denominator ≤ b0 →
      ‖Complex.exp ((β : ℂ) * outerLiftedLog hmodel X G x / X.denominator)‖ ≤ Real.exp (b0 * L) := by
    intro β b0 hb
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : ((β : ℂ) * outerLiftedLog hmodel X G x / X.denominator).re = (β : ℝ) * L / X.denominator := by
      simp [Complex.mul_re, Complex.div_natCast_re, hRe]
    rw [hre]
    calc (β : ℝ) * L / X.denominator ≤ |(β : ℝ)| * L / X.denominator := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hL0
      _ = (|(β : ℝ)| / X.denominator) * L := by ring
      _ ≤ b0 * L := mul_le_mul_of_nonneg_right hb hL0
  -- the bounded transition at `J'`
  have hT2raw := hbt (chartClock0Val G x) hq_mem hqB (outerLiftedLog hmodel X G x)
    (by rw [hRe]; exact hTbt) hargs (chartBoundedOrd G (complexOrdinaryPart x)) hw0 (binAnchor p)
    hR1' hR2' J' (by rw [hRe]; exact hJ1) (by rw [hRe]; exact hJ2)
  rw [hRe] at hT2raw
  have hT2 : ‖chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') J'
        (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) -
      chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word sign n')
        (X.boundedFormal word sign n') (chartClock0Val G x) (outerLiftedLog hmodel X G x)
        (chartBoundedOrd G (complexOrdinaryPart x))‖ ≤ Cbt * F := by
    refine hT2raw.trans ?_
    rw [hF, mul_pow, hεN, hFexp]
    have hkey : (1 + ‖outerLiftedLog hmodel X G x‖) ^ P * (1 + ‖outerLiftedLog hmodel X G x‖) ^ N *
        Real.exp (-((N : ℝ) / X.denominator * L)) ≤
        (1 + ‖outerLiftedLog hmodel X G x‖) ^ (P' + N) *
          (Real.exp (bβ * L) * Real.exp (-((N : ℝ) / X.denominator * L))) := by
      calc (1 + ‖outerLiftedLog hmodel X G x‖) ^ P * (1 + ‖outerLiftedLog hmodel X G x‖) ^ N *
            Real.exp (-((N : ℝ) / X.denominator * L))
          ≤ (1 + ‖outerLiftedLog hmodel X G x‖) ^ (P' + N) * Real.exp (-((N : ℝ) / X.denominator * L)) :=
            mul_le_mul_of_nonneg_right hpow hexp0
        _ ≤ (1 + ‖outerLiftedLog hmodel X G x‖) ^ (P' + N) *
            (Real.exp (bβ * L) * Real.exp (-((N : ℝ) / X.denominator * L))) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hexp0 hE1) (by positivity)
    calc Cbt * (1 + ‖outerLiftedLog hmodel X G x‖) ^ P *
          (Real.exp (-((N : ℝ) / X.denominator * L)) * (1 + ‖outerLiftedLog hmodel X G x‖) ^ N)
        = Cbt * ((1 + ‖outerLiftedLog hmodel X G x‖) ^ P * (1 + ‖outerLiftedLog hmodel X G x‖) ^ N *
            Real.exp (-((N : ℝ) / X.denominator * L))) := by ring
      _ ≤ Cbt * ((1 + ‖outerLiftedLog hmodel X G x‖) ^ (P' + N) *
            (Real.exp (bβ * L) * Real.exp (-((N : ℝ) / X.denominator * L)))) :=
          mul_le_mul_of_nonneg_left hkey hCbt.le
  -- the fringe tail between `J_p` and `J'`
  have hpref : ∀ π ∈ X.prefactors word sign n',
      ‖chargeLiftedPrefactor X.denominator π (chartClock0Val G x) (outerLiftedLog hmodel X G x)‖ ≤
        |Mp π| * Real.exp (bβ * L) * (1 + ‖outerLiftedLog hmodel X G x‖) ^ P' := by
    intro π hπ
    have h1 : ‖chargePower X.denominator π.1 (chartClock0Val G x) * Complex.log (chartClock0Val G x) ^ π.2.2.1‖ ≤
        |Mp π| := by
      rw [hqeq]
      exact (hMp π hπ _ hball').trans (le_abs_self _)
    have h2 := hexpgen π.2.1 bβ (hβf π hπ)
    have h3 : ‖outerLiftedLog hmodel X G x ^ π.2.2.2‖ ≤ (1 + ‖outerLiftedLog hmodel X G x‖) ^ P' := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _).trans
        (pow_le_pow_right₀ hA1 (hPf π hπ))
    unfold chargeLiftedPrefactor
    rw [show chargePower X.denominator π.1 (chartClock0Val G x) * Complex.exp ((π.2.1 : ℂ) * outerLiftedLog hmodel X G x / X.denominator) *
        Complex.log (chartClock0Val G x) ^ π.2.2.1 * outerLiftedLog hmodel X G x ^ π.2.2.2 =
        (chargePower X.denominator π.1 (chartClock0Val G x) * Complex.log (chartClock0Val G x) ^ π.2.2.1) *
          Complex.exp ((π.2.1 : ℂ) * outerLiftedLog hmodel X G x / X.denominator) *
          outerLiftedLog hmodel X G x ^ π.2.2.2 by ring]
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)) h3 (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  have hTail1 : ∀ π ∈ X.prefactors word sign n',
      ‖chargeLiftedPrefactor X.denominator π (chartClock0Val G x) (outerLiftedLog hmodel X G x) *
        ((∑ j ∈ Finset.range Jp, X.fringe word sign n' π j (binAnchor p) (chartClock0Val G x)
            (chargeLiftedArguments X.denominator (chartClock0Val G x) (outerLiftedLog hmodel X G x))
            (chartBoundedOrd G (complexOrdinaryPart x)) * Complex.exp (-outerLiftedLog hmodel X G x) ^ j) -
          ∑ j ∈ Finset.range J', X.fringe word sign n' π j (binAnchor p) (chartClock0Val G x)
            (chargeLiftedArguments X.denominator (chartClock0Val G x) (outerLiftedLog hmodel X G x))
            (chartBoundedOrd G (complexOrdinaryPart x)) * Complex.exp (-outerLiftedLog hmodel X G x) ^ j)‖ ≤
        |Mp π| * (X.fringe_gevrey word sign n' π).choose * (8 / 5) *
          (Real.exp (bβ * L) * (1 + ‖outerLiftedLog hmodel X G x‖) ^ P' *
            Real.exp (-((N : ℝ) / X.denominator * L))) := by
    intro π hπ
    have hGpos := (X.fringe_gevrey word sign n' π).choose_spec.1
    have hexpm : ‖Complex.exp (-outerLiftedLog hmodel X G x)‖ = Real.exp (-L) := by
      rw [Complex.norm_exp, Complex.neg_re, hRe]
    have hg : ∀ j, min Jp J' ≤ j → j < max Jp J' →
        ‖X.fringe word sign n' π j (binAnchor p) (chartClock0Val G x)
            (chargeLiftedArguments X.denominator (chartClock0Val G x) (outerLiftedLog hmodel X G x))
            (chartBoundedOrd G (complexOrdinaryPart x)) * Complex.exp (-outerLiftedLog hmodel X G x) ^ j‖ ≤
          (X.fringe_gevrey word sign n' π).choose * (3 / 8) ^ j := by
      intro j _ hj2
      have hjle : (j : ℝ) ≤ 3 * s * Real.exp L := by
        have h1 : (j : ℝ) ≤ ((max Jp J' : ℕ) : ℝ) := Nat.cast_le.mpr hj2.le
        rw [Nat.cast_max] at h1
        exact h1.trans (max_le hJp_le hJ'_le)
      have hF' := (X.fringe_gevrey word sign n' π).choose_spec.2 j (binAnchor p) (chartClock0Val G x)
        (chargeLiftedArguments X.denominator (chartClock0Val G x) (outerLiftedLog hmodel X G x))
        (chartBoundedOrd G (complexOrdinaryPart x)) hq_mem hR hζ hw0
        (ordSB_zeta0_ratio X.denominator X.denominator_pos.ne' _ _ hq0 (binAnchor p) hR2' hR0)
      rw [norm_mul, norm_pow, hexpm]
      exact ordSB_gevrey_term_le _ s L hGpos hs_pos.le hL0 (hsG π hπ) j hjle _ hF'
    have hS := ordSB_fringe_tail_le
      (fun j => X.fringe word sign n' π j (binAnchor p) (chartClock0Val G x)
        (chargeLiftedArguments X.denominator (chartClock0Val G x) (outerLiftedLog hmodel X G x))
        (chartBoundedOrd G (complexOrdinaryPart x)) * Complex.exp (-outerLiftedLog hmodel X G x) ^ j)
      (X.fringe_gevrey word sign n' π).choose (3 / 8) hGpos.le (by norm_num) (by norm_num) Jp J' hg
    have hS2 : ‖(∑ j ∈ Finset.range Jp, X.fringe word sign n' π j (binAnchor p) (chartClock0Val G x)
            (chargeLiftedArguments X.denominator (chartClock0Val G x) (outerLiftedLog hmodel X G x))
            (chartBoundedOrd G (complexOrdinaryPart x)) * Complex.exp (-outerLiftedLog hmodel X G x) ^ j) -
          ∑ j ∈ Finset.range J', X.fringe word sign n' π j (binAnchor p) (chartClock0Val G x)
            (chargeLiftedArguments X.denominator (chartClock0Val G x) (outerLiftedLog hmodel X G x))
            (chartBoundedOrd G (complexOrdinaryPart x)) * Complex.exp (-outerLiftedLog hmodel X G x) ^ j‖ ≤
        (X.fringe_gevrey word sign n' π).choose * (8 / 5) * Real.exp (-((N : ℝ) / X.denominator * L)) := by
      refine hS.trans ?_
      have hc85 : (3 / 8 : ℝ) ^ min Jp J' / (1 - 3 / 8) = 8 / 5 * (3 / 8) ^ min Jp J' := by
        norm_num
        ring
      rw [hc85]
      calc (X.fringe_gevrey word sign n' π).choose * (8 / 5 * (3 / 8) ^ min Jp J')
          = (X.fringe_gevrey word sign n' π).choose * (8 / 5) * (3 / 8) ^ min Jp J' := by ring
        _ ≤ (X.fringe_gevrey word sign n' π).choose * (8 / 5) * Real.exp (-((N : ℝ) / X.denominator * L)) :=
          mul_le_mul_of_nonneg_left hTail (by positivity)
    rw [norm_mul]
    calc _ ≤ (|Mp π| * Real.exp (bβ * L) * (1 + ‖outerLiftedLog hmodel X G x‖) ^ P') *
          ((X.fringe_gevrey word sign n' π).choose * (8 / 5) * Real.exp (-((N : ℝ) / X.denominator * L))) :=
          mul_le_mul (hpref π hπ) hS2 (norm_nonneg _) (by positivity)
      _ = |Mp π| * (X.fringe_gevrey word sign n' π).choose * (8 / 5) *
          (Real.exp (bβ * L) * (1 + ‖outerLiftedLog hmodel X G x‖) ^ P' *
            Real.exp (-((N : ℝ) / X.denominator * L))) := by ring
  have hCFdiff : chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') Jp
        (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) -
      chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') J'
        (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) =
      ∑ π ∈ X.prefactors word sign n', chargeLiftedPrefactor X.denominator π (chartClock0Val G x)
          (outerLiftedLog hmodel X G x) *
        ((∑ j ∈ Finset.range Jp, X.fringe word sign n' π j (binAnchor p) (chartClock0Val G x)
            (chargeLiftedArguments X.denominator (chartClock0Val G x) (outerLiftedLog hmodel X G x))
            (chartBoundedOrd G (complexOrdinaryPart x)) * Complex.exp (-outerLiftedLog hmodel X G x) ^ j) -
          ∑ j ∈ Finset.range J', X.fringe word sign n' π j (binAnchor p) (chartClock0Val G x)
            (chargeLiftedArguments X.denominator (chartClock0Val G x) (outerLiftedLog hmodel X G x))
            (chartBoundedOrd G (complexOrdinaryPart x)) * Complex.exp (-outerLiftedLog hmodel X G x) ^ j) := by
    unfold chargeLiftedFringeTerm
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun π _ => (mul_sub _ _ _).symm
  have hT1 : ‖chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') Jp
        (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) -
      chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') J'
        (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x))‖ ≤
      (∑ π ∈ X.prefactors word sign n', |Mp π| * (X.fringe_gevrey word sign n' π).choose * (8 / 5)) * F := by
    rw [hCFdiff]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ π ∈ X.prefactors word sign n', |Mp π| * (X.fringe_gevrey word sign n' π).choose * (8 / 5) *
          (Real.exp (bβ * L) * (1 + ‖outerLiftedLog hmodel X G x‖) ^ P' *
            Real.exp (-((N : ℝ) / X.denominator * L))) := Finset.sum_le_sum hTail1
      _ = (∑ π ∈ X.prefactors word sign n', |Mp π| * (X.fringe_gevrey word sign n' π).choose * (8 / 5)) *
          (Real.exp (bβ * L) * (1 + ‖outerLiftedLog hmodel X G x‖) ^ P' *
            Real.exp (-((N : ℝ) / X.denominator * L))) := by rw [Finset.sum_mul]
      _ ≤ (∑ π ∈ X.prefactors word sign n', |Mp π| * (X.fringe_gevrey word sign n' π).choose * (8 / 5)) * F := by
          apply mul_le_mul_of_nonneg_left _ _
          · rw [hF]
            calc Real.exp (bβ * L) * (1 + ‖outerLiftedLog hmodel X G x‖) ^ P' *
                  Real.exp (-((N : ℝ) / X.denominator * L))
                = (1 + ‖outerLiftedLog hmodel X G x‖) ^ P' * (Real.exp (bβ * L) * Real.exp (-((N : ℝ) / X.denominator * L))) := by ring
              _ ≤ (1 + ‖outerLiftedLog hmodel X G x‖) ^ (P' + N) * Real.exp (-(((N : ℝ) / X.denominator - bβ) * L)) := by
                  rw [hFexp]
                  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 (by omega)) (by positivity)
          · exact Finset.sum_nonneg fun π _ => by
              have := (X.fringe_gevrey word sign n' π).choose_spec.1
              positivity
  -- the square minus the triangle of the bounded terms
  have hεpos : 0 ≤ Real.exp (-L / X.denominator) := (Real.exp_pos _).le
  have hε1 : Real.exp (-L / X.denominator) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  have hKdiff : ∀ π ∈ X.boundedPrefactors word sign n',
      ‖(∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            X.boundedFormal word sign n' π ![i, j] (chartClock0Val G x) (chartBoundedOrd G (complexOrdinaryPart x)) *
              Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) ^ i *
              (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x) ^ j) -
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
            X.boundedFormal word sign n' π ![i, j] (chartClock0Val G x) (chartBoundedOrd G (complexOrdinaryPart x)) *
              Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) ^ i *
              (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x) ^ j‖ ≤
        (N : ℝ) * N * Mtot * Real.exp (-L / X.denominator) ^ N * (1 + ‖outerLiftedLog hmodel X G x‖) ^ N := by
    intro π hπ
    have hu : ‖Complex.exp (-outerLiftedLog hmodel X G x / X.denominator)‖ ≤ Real.exp (-L / X.denominator) := by
      rw [Complex.norm_exp, Complex.div_natCast_re, Complex.neg_re, hRe]
    have hv : ‖Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x‖ ≤
        Real.exp (-L / X.denominator) * (1 + ‖outerLiftedLog hmodel X G x‖) := by
      rw [norm_mul]
      exact mul_le_mul hu (by linarith [norm_nonneg (outerLiftedLog hmodel X G x)]) (norm_nonneg _) hεpos
    refine ordSB_square_sub_triangle N
      (fun i j => X.boundedFormal word sign n' π ![i, j] (chartClock0Val G x) (chartBoundedOrd G (complexOrdinaryPart x)))
      (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator))
      (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x)
      (Real.exp (-L / X.denominator)) (1 + ‖outerLiftedLog hmodel X G x‖) Mtot hεpos hε1 hA1 hMtot0 ?_ hu hv
    intro i hi j hj
    rw [hqeq]
    exact hMtot π hπ i hi j hj _ hball'
  have hAbound : ∀ π ∈ X.boundedPrefactors word sign n',
      ‖Complex.exp ((π.1 : ℂ) * outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x ^ π.2‖ ≤
        Real.exp (bβ * L) * (1 + ‖outerLiftedLog hmodel X G x‖) ^ P' := by
    intro π hπ
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hexpgen π.1 bβ (hβb π hπ))
      ((pow_le_pow_left₀ (norm_nonneg _) (by linarith) _).trans (pow_le_pow_right₀ hA1 (hPb π hπ)))
      (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  have hDdiff : chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word sign n')
        (X.boundedFormal word sign n') (chartClock0Val G x) (outerLiftedLog hmodel X G x)
        (chartBoundedOrd G (complexOrdinaryPart x)) -
      ∑ π ∈ X.boundedPrefactors word sign n',
        (Complex.exp ((π.1 : ℂ) * outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x ^ π.2) *
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            X.boundedFormal word sign n' π ![i, j] (chartClock0Val G x) (chartBoundedOrd G (complexOrdinaryPart x)) *
              Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) ^ i *
              (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x) ^ j =
      ∑ π ∈ X.boundedPrefactors word sign n',
        (Complex.exp ((π.1 : ℂ) * outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x ^ π.2) *
          ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
              X.boundedFormal word sign n' π ![i, j] (chartClock0Val G x) (chartBoundedOrd G (complexOrdinaryPart x)) *
                Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) ^ i *
                (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x) ^ j) -
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              X.boundedFormal word sign n' π ![i, j] (chartClock0Val G x) (chartBoundedOrd G (complexOrdinaryPart x)) *
                Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) ^ i *
                (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x) ^ j) := by
    unfold chargeLiftedBoundedTerm
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun π _ => by ring
  have hT3 : ‖chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word sign n')
        (X.boundedFormal word sign n') (chartClock0Val G x) (outerLiftedLog hmodel X G x)
        (chartBoundedOrd G (complexOrdinaryPart x)) -
      ∑ π ∈ X.boundedPrefactors word sign n',
        (Complex.exp ((π.1 : ℂ) * outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x ^ π.2) *
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            X.boundedFormal word sign n' π ![i, j] (chartClock0Val G x) (chartBoundedOrd G (complexOrdinaryPart x)) *
              Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) ^ i *
              (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x) ^ j‖ ≤
      (∑ π ∈ X.boundedPrefactors word sign n', (N : ℝ) * N * Mtot) * F := by
    rw [hDdiff]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun π hπ => ?_
    rw [norm_mul, norm_sub_rev]
    calc _ ≤ (Real.exp (bβ * L) * (1 + ‖outerLiftedLog hmodel X G x‖) ^ P') *
          ((N : ℝ) * N * Mtot * Real.exp (-L / X.denominator) ^ N * (1 + ‖outerLiftedLog hmodel X G x‖) ^ N) :=
          mul_le_mul (hAbound π hπ) (hKdiff π hπ) (norm_nonneg _) (by positivity)
      _ = (N : ℝ) * N * Mtot * F := by
          rw [hF, hFexp, ← hεN]
          ring
  -- the three bounds combined
  have hfin : ‖chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') Jp
        (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) -
      ∑ π ∈ X.boundedPrefactors word sign n',
        (Complex.exp ((π.1 : ℂ) * outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x ^ π.2) *
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            X.boundedFormal word sign n' π ![i, j] (chartClock0Val G x) (chartBoundedOrd G (complexOrdinaryPart x)) *
              Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) ^ i *
              (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x) ^ j‖ ≤
      ((∑ π ∈ X.prefactors word sign n', |Mp π| * (X.fringe_gevrey word sign n' π).choose * (8 / 5)) + Cbt +
        ∑ π ∈ X.boundedPrefactors word sign n', (N : ℝ) * N * Mtot) * F := by
    have k1 := norm_add_le
      (chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') Jp
        (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) -
        chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') J'
          (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)))
      (chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') J'
          (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) -
        chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word sign n')
          (X.boundedFormal word sign n') (chartClock0Val G x) (outerLiftedLog hmodel X G x)
          (chartBoundedOrd G (complexOrdinaryPart x)))
    have k2 := norm_add_le
      (chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') Jp
          (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) -
        chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') J'
          (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) +
        (chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') J'
          (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) -
        chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word sign n')
          (X.boundedFormal word sign n') (chartClock0Val G x) (outerLiftedLog hmodel X G x)
          (chartBoundedOrd G (complexOrdinaryPart x))))
      (chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word sign n')
          (X.boundedFormal word sign n') (chartClock0Val G x) (outerLiftedLog hmodel X G x)
          (chartBoundedOrd G (complexOrdinaryPart x)) -
        ∑ π ∈ X.boundedPrefactors word sign n',
          (Complex.exp ((π.1 : ℂ) * outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x ^ π.2) *
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              X.boundedFormal word sign n' π ![i, j] (chartClock0Val G x) (chartBoundedOrd G (complexOrdinaryPart x)) *
                Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) ^ i *
                (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x) ^ j)
    have e : chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') Jp
          (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) -
        ∑ π ∈ X.boundedPrefactors word sign n',
          (Complex.exp ((π.1 : ℂ) * outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x ^ π.2) *
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              X.boundedFormal word sign n' π ![i, j] (chartClock0Val G x) (chartBoundedOrd G (complexOrdinaryPart x)) *
                Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) ^ i *
                (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x) ^ j =
        ((chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') Jp
          (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) -
        chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') J'
          (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x))) +
        (chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') J'
          (binAnchor p) (chartClock0Val G x) (outerLiftedLog hmodel X G x) (chartBoundedOrd G (complexOrdinaryPart x)) -
        chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word sign n')
          (X.boundedFormal word sign n') (chartClock0Val G x) (outerLiftedLog hmodel X G x)
          (chartBoundedOrd G (complexOrdinaryPart x))) +
        (chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word sign n')
          (X.boundedFormal word sign n') (chartClock0Val G x) (outerLiftedLog hmodel X G x)
          (chartBoundedOrd G (complexOrdinaryPart x)) -
        ∑ π ∈ X.boundedPrefactors word sign n',
          (Complex.exp ((π.1 : ℂ) * outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x ^ π.2) *
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              X.boundedFormal word sign n' π ![i, j] (chartClock0Val G x) (chartBoundedOrd G (complexOrdinaryPart x)) *
                Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) ^ i *
                (Complex.exp (-outerLiftedLog hmodel X G x / X.denominator) * outerLiftedLog hmodel X G x) ^ j)) := by
      ring
    rw [e]
    linarith [k1, k2, hT1, hT2, hT3]
  refine le_trans (mul_le_mul_of_nonneg_left hfin (norm_nonneg _)) (le_of_eq ?_)
  rw [hF]
  ring


/-- The estimate for one charge `N`: the constants and the pointwise bound on the outer bins. -/
private lemma ordSB_main_N (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (P : ℕ) (hP : ∀ (B : ℝ) (N : ℕ), 0 < N → ∀ proportion : ℝ, 0 < proportion →
      proportion ≤ X.liftedProportion word sign n' → ∃ T constant : ℝ, 0 < constant ∧
      ∀ q : ℂ, q ∈ additiveInnerRoom X.threshold X.angle sign → ‖q‖ ≤ B →
      ∀ Λ : ℂ, T < Λ.re → chargeLiftedArguments X.denominator q Λ ∈ Metric.ball 0 (X.radius / 2) →
      ∀ w ∈ X.room, ∀ R : ℝ, Real.exp Λ.re ≤ 4 * R → R ≤ 4 * Real.exp Λ.re →
      ∀ J : ℕ, proportion * Real.exp Λ.re ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * Real.exp Λ.re →
        ‖chargeLiftedFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n') J R q Λ w -
            chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word sign n')
              (X.boundedFormal word sign n') q Λ w‖ ≤
          constant * (1 + ‖Λ‖) ^ P * (Real.exp (-Λ.re / X.denominator) * (1 + ‖Λ‖)) ^ N)
    (P' : ℕ) (bβ : ℝ) (hPP : P ≤ P')
    (hPf : ∀ π ∈ X.prefactors word sign n', π.2.2.2 ≤ P')
    (hPb : ∀ π ∈ X.boundedPrefactors word sign n', π.2 ≤ P')
    (hβ0 : 0 ≤ bβ)
    (hβf : ∀ π ∈ X.prefactors word sign n', |(π.2.1 : ℝ)| / X.denominator ≤ bβ)
    (hβb : ∀ π ∈ X.boundedPrefactors word sign n', |(π.1 : ℝ)| / X.denominator ≤ bβ)
    (N : ℕ) (hN : 0 < N) :
    ∃ T C : ℝ, 0 ≤ C ∧ ∀ (p : ℤ) (x : ComplexSpace (n + k)),
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      additiveGeomPoint hmodel X G x ∈ additiveGeomMidRoom hmodel X G →
      ‖additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G x)‖ < X.radius / 2 →
      T < (outerLiftedLog hmodel X G x).re →
      |16 * (outerLeadLog hmodel G x).re - p| ≤ 4 →
      ‖chartClock0Val G x‖ < binAnchor p →
      ‖(∑ e ∈ fringeTermIndex X word sign n',
            flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' e.1.2.1 e.2) x *
              boundedPrefactorOrd hmodel X G n' e.1.2.1 e.2 (complexOrdinaryPart x) *
              additivePrefix_boundedFringeKernel hmodel X G word sign n' e.1 (logChoiceUnitCount e.2) p
                ((additiveGeomPoint hmodel X G x).1, ((0 : ℂ), complexOrdinaryPart x))) -
          ∑ e ∈ boundedTermIndex X word sign n',
            flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' e.1.1 e.2) x *
              boundedPrefactorOrd hmodel X G n' e.1.1 e.2 (complexOrdinaryPart x) *
              additiveBoundedInner hmodel X G word sign n' e.1 (logChoiceUnitCount e.2) N
                ((additiveGeomPoint hmodel X G x).1, ((0 : ℂ), complexOrdinaryPart x))‖ ≤
          C * ‖Complex.exp (-(n' : ℂ) * (chartClock1Val G x - chartClock0Val G x))‖ *
            (1 + ‖outerLiftedLog hmodel X G x‖) ^ (P' + N) *
            Real.exp (-(((N : ℝ) / X.denominator - bβ) * (outerLiftedLog hmodel X G x).re)) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = propOuter X G word sign n' := ⟨_, rfl⟩
  have hs_pos : 0 < s := by rw [hs]; exact propOuter_pos X G word sign n'
  have hsG : ∀ π ∈ X.prefactors word sign n', (X.fringe_gevrey word sign n' π).choose * s ≤ 1 / 8 := by
    intro π hπ
    have hG := (X.fringe_gevrey word sign n' π).choose_spec.1
    have hle := ordSB_propOuter_le_gevrey_inv X G word sign n' π hπ
    have hM : 0 < max 1 (X.fringe_gevrey word sign n' π).choose := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [hs]
    calc (X.fringe_gevrey word sign n' π).choose * propOuter X G word sign n' ≤
          (X.fringe_gevrey word sign n' π).choose * (1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose)) :=
          mul_le_mul_of_nonneg_left hle hG.le
      _ = ((X.fringe_gevrey word sign n' π).choose / max 1 (X.fringe_gevrey word sign n' π).choose) / 8 := by ring
      _ ≤ 1 / 8 := by
          have : (X.fringe_gevrey word sign n' π).choose / max 1 (X.fringe_gevrey word sign n' π).choose ≤ 1 :=
            (div_le_one hM).mpr (le_max_right _ _)
          linarith
  -- the compact bounds on the closed ball of ordinary parts
  obtain ⟨Bq, hBq⟩ := ordSB_bounded_on_ball X G (fun w => chartClock0Ord G w)
    (ordSB_clock0_continuousOn X G)
  have hMf : ∀ (π : ℤ × ℕ) (κ : Fin 2 → ℕ), ∃ M : ℝ, ∀ w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G),
      ‖X.boundedFormal word sign n' π κ (chartClock0Ord G w) (chartBoundedOrd G w)‖ ≤ M := fun π κ =>
    ordSB_bounded_on_ball X G (fun w => X.boundedFormal word sign n' π κ (chartClock0Ord G w) (chartBoundedOrd G w))
      (ordSB_formal_continuousOn X G hc sign word n' π κ)
  choose Mf hMf using hMf
  have hMp : ∀ (α : ℤ) (e : ℕ), ∃ M : ℝ, ∀ w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G),
      ‖chargePower X.denominator α (chartClock0Ord G w) * Complex.log (chartClock0Ord G w) ^ e‖ ≤ M := fun α e =>
    ordSB_bounded_on_ball X G (fun w => chargePower X.denominator α (chartClock0Ord G w) * Complex.log (chartClock0Ord G w) ^ e)
      (ordSB_prefactor_continuousOn X G hc sign α e)
  choose Mp0 hMp0 using hMp
  obtain ⟨Mtot, hMtot_def⟩ : ∃ M : ℝ, M = ∑ π ∈ X.boundedPrefactors word sign n',
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, |Mf π ![i, j]| := ⟨_, rfl⟩
  have hMtot0 : 0 ≤ Mtot := by
    rw [hMtot_def]
    exact Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hMtot : ∀ π ∈ X.boundedPrefactors word sign n', ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
      ∀ w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G),
        ‖X.boundedFormal word sign n' π ![i, j] (chartClock0Ord G w) (chartBoundedOrd G w)‖ ≤ Mtot := by
    intro π hπ i hi j hj w hw
    refine le_trans (hMf π ![i, j] w hw) (le_trans (le_abs_self _) ?_)
    rw [hMtot_def]
    calc |Mf π ![i, j]| ≤ ∑ j ∈ Finset.range N, |Mf π ![i, j]| :=
          Finset.single_le_sum (f := fun j => |Mf π ![i, j]|) (fun j _ => abs_nonneg _) hj
      _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, |Mf π ![i, j]| :=
          Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range N, |Mf π ![i, j]|)
            (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hi
      _ ≤ ∑ π' ∈ X.boundedPrefactors word sign n', ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, |Mf π' ![i, j]| :=
          Finset.single_le_sum (f := fun π' => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, |Mf π' ![i, j]|)
            (fun π' _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hπ
  -- the quadratic threshold of the exponential tail
  have hlog8 : 0 < Real.log (8 / 3) := Real.log_pos (by norm_num)
  obtain ⟨Tq, -, hTq⟩ := ordSB_quad_threshold (Real.log (8 / 3) * s / 32) ((N : ℝ) / X.denominator)
    (Real.log (8 / 3)) (div_pos (mul_pos hlog8 hs_pos) (by norm_num))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlog8.le
  -- the bounded transition at the proportion `s / 4`
  have hp0 : 0 < s / 4 := by linarith
  have hp0le : s / 4 ≤ X.liftedProportion word sign n' := by
    have := ordSB_propOuter_le_lifted X G word sign n'
    rw [← hs] at this
    linarith
  obtain ⟨Tbt, Cbt, hCbt, hbt⟩ := hP Bq N hN (s / 4) hp0 hp0le
  -- the threshold of the estimate
  obtain ⟨Tfin, hTfin_def⟩ : ∃ T : ℝ, T = max (max Tbt Tq) (max (Real.log (8 / s)) 0) := ⟨_, rfl⟩
  have hTfin : ∀ L : ℝ, Tfin < L → Tbt < L ∧ Tq ≤ L ∧ 0 ≤ L ∧ 8 ≤ s * Real.exp L := by
    intro L hL
    rw [hTfin_def] at hL
    have hb : Tbt ≤ max (max Tbt Tq) (max (Real.log (8 / s)) 0) := le_trans (le_max_left _ _) (le_max_left _ _)
    have hq : Tq ≤ max (max Tbt Tq) (max (Real.log (8 / s)) 0) := le_trans (le_max_right _ _) (le_max_left _ _)
    have hl : Real.log (8 / s) ≤ max (max Tbt Tq) (max (Real.log (8 / s)) 0) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h0 : 0 ≤ max (max Tbt Tq) (max (Real.log (8 / s)) 0) := le_trans (le_max_right _ _) (le_max_right _ _)
    have hbL : Tbt < L := lt_of_le_of_lt hb hL
    have hqL : Tq ≤ L := le_of_lt (lt_of_le_of_lt hq hL)
    have hL0 : 0 ≤ L := le_of_lt (lt_of_le_of_lt h0 hL)
    have hlogL : Real.log (8 / s) < L := lt_of_le_of_lt hl hL
    have h8 : 8 / s < Real.exp L := (Real.log_lt_iff_lt_exp (div_pos (by norm_num) hs_pos)).mp hlogL
    have h8' : 8 < Real.exp L * s := (div_lt_iff₀ hs_pos).mp h8
    exact ⟨hbL, hqL, hL0, by nlinarith⟩
  -- the constant
  have hC0 : 0 ≤ (∑ π ∈ X.prefactors word sign n', |(Mp0 π.1 π.2.2.1 : ℝ)| * (X.fringe_gevrey word sign n' π).choose * (8 / 5)) +
      Cbt + ∑ π ∈ X.boundedPrefactors word sign n', (N : ℝ) * N * Mtot := by
    refine add_nonneg (add_nonneg ?_ hCbt.le) ?_
    · exact Finset.sum_nonneg fun π _ => mul_nonneg (mul_nonneg (abs_nonneg _)
        (X.fringe_gevrey word sign n' π).choose_spec.1.le) (by norm_num)
    · exact Finset.sum_nonneg fun π _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hMtot0
  refine ⟨Tfin, _, hC0, ?_⟩
  exact ordSB_pointwise hmodel X G hc word sign n' N hN P P' bβ hPP hPf hPb hβ0 hβf hβb s hs hs_pos hsG
    Bq hBq Mtot hMtot0 hMtot (fun π => Mp0 π.1 π.2.2.1) (fun π _ w hw => hMp0 π.1 π.2.2.1 w hw)
    Tbt Cbt hCbt hbt Tq hTq Tfin hTfin

/-- For an ordinary inner clock and a charge `n'`: at the geometric point of an input (all small arguments at their actual
values), the fringe family of the outer bin `p` and the bounded formal family of order `N` differ by
`C ‖e^{-n'(Q − q)}‖ (1 + ‖Λ‖)^{P' + N} e^{-(N/d − bβ) Re Λ}`, with `Λ` the lifted logarithm of the outer clock and `P'`, `bβ` fixed
before `N`.

Proof sketch: write `Λ := outerLiftedLog`, `q := chartClock0Val G x` (`= q_ord`, in the inner room and bounded on the closed ball:
`ordinary_clock0_mem_innerRoom_on_geomOrd`, compactness, so `‖q‖ ≤ B`), `w := chartBoundedOrd G (ord x) ∈ X.room`.
(1) Values at the geometric point: `invClockQ = e^{-Λ}` (`invClockQ_geomPoint_lifted`, `InvClockLifted.lean`); the small arguments are
`chargeLiftedArguments d q Λ` (`additiveSmallArgs_geomPoint_lifted_ordinary`, `OrdLiftedArgs.lean`), so `y_{hQ} unitPower(−1/d) Θ_Q = e^{-Λ/d}`
and `ζ₂ = e^{-Λ/d} Λ`. With `Finset.sum_sigma` and the prefactor identities `boundedFringePrefactor_sum_lifted`
(`OrdPrefactorLifted.lean`) and `boundedPrefactor_sum_lifted` (`BdPrefactorLifted.lean`), the first sum is
`e^{-n'(Q−q)} · chargeLiftedFringeTerm d (prefactors) (fringe) J_p (binAnchor p) q Λ w` (`J_p := binOrderOuter … p`) and the second is
`e^{-n'(Q−q)} · Σ_π e^{βΛ/d} Λ^f Σ_{κ₀, κ₁ < N} c_{π,κ}(q, w) (e^{-Λ/d})^{κ₀} (e^{-Λ/d} Λ)^{κ₁}` (square of indices).
(2) Gevrey bridging of the order: with `prop := propOuter/4 ≤ X.liftedProportion` (`propOuter`'s `pGev` is the same fold) and
`J' := ⌊prop e^{Re Λ}⌋₊` (window of `bounded_transition_lifted` once `e^{Re Λ} ≥ 2/prop`), the terms `J' ≤ j < J_p` (or `J_p ≤ j < J'`) are at
most `G^{j+1} j! e^{-j Re Λ}` (`X.fringe_gevrey`: inner room, `‖q‖ < binAnchor p`, `ζ ∈ ball 0 X.radius`, ratio by
`additiveFringeRatio_ordinary`, `FringeRatioOrd.lean`), with ratio `≤ 1/2` for `j ≤ 2 J_p` (`binAnchor p ≤ e^{1/4 + Re L}`,
`propOuter ≤ 1/(8 max 1 G)`), so the tail is at most `C e^{|β| Re Λ/d} (1 + ‖Λ‖)^f 8^{-J'}`, below the claimed bound for `Re Λ ≥ T`.
(3) `X.bounded_transition_lifted word sign n'` (`Pending/ChargeBoundedLifted.lean:73`; its `P` gives `P'`) at `(q, Λ, w, R := binAnchor p, J')`
(`‖ζ‖ < X.radius / 2` is the premise; `e^{Re Λ} ≤ 4 binAnchor p ≤ 16 e^{Re Λ}` from the bin window and `‖Θ_Q‖ ≤ 3/32`) bounds the
difference with the triangular term `chargeLiftedBoundedTerm d N` by `C (1 + ‖Λ‖)^P (e^{-Re Λ/d}(1 + ‖Λ‖))^N`.
(4) Square versus triangle: the indices `κ₀, κ₁ < N` with `κ₀ + κ₁ ≥ N` give at most `C e^{|β|Re Λ/d}(1 + ‖Λ‖)^{f + 2N} e^{-N Re Λ/d}`
(`X.boundedFormal` bounded on the compact image of `(q, w)`, `X.boundedFormal_analytic`); take `bβ := max |β| / d` over the finitely many
bounded prefactors and `P' := P + max f`. Source: `06-additive.tex:1385–1410`. -/
theorem ordinary_sBand_charge_remainder (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) :
    ∃ (P' : ℕ) (bβ : ℝ), 0 ≤ bβ ∧ ∀ N : ℕ, 0 < N → ∃ T C : ℝ, 0 ≤ C ∧
      ∀ (p : ℤ) (x : ComplexSpace (n + k)),
        complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
        additiveGeomPoint hmodel X G x ∈ additiveGeomMidRoom hmodel X G →
        ‖additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G x)‖ < X.radius / 2 →
        T < (outerLiftedLog hmodel X G x).re →
        |16 * (outerLeadLog hmodel G x).re - p| ≤ 4 →
        ‖chartClock0Val G x‖ < binAnchor p →
        ‖(∑ e ∈ fringeTermIndex X word sign n',
            flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' e.1.2.1 e.2) x *
              boundedPrefactorOrd hmodel X G n' e.1.2.1 e.2 (complexOrdinaryPart x) *
              additivePrefix_boundedFringeKernel hmodel X G word sign n' e.1 (logChoiceUnitCount e.2) p
                ((additiveGeomPoint hmodel X G x).1, ((0 : ℂ), complexOrdinaryPart x))) -
          ∑ e ∈ boundedTermIndex X word sign n',
            flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' e.1.1 e.2) x *
              boundedPrefactorOrd hmodel X G n' e.1.1 e.2 (complexOrdinaryPart x) *
              additiveBoundedInner hmodel X G word sign n' e.1 (logChoiceUnitCount e.2) N
                ((additiveGeomPoint hmodel X G x).1, ((0 : ℂ), complexOrdinaryPart x))‖ ≤
          C * ‖Complex.exp (-(n' : ℂ) * (chartClock1Val G x - chartClock0Val G x))‖ *
            (1 + ‖outerLiftedLog hmodel X G x‖) ^ (P' + N) *
            Real.exp (-(((N : ℝ) / X.denominator - bβ) * (outerLiftedLog hmodel X G x).re)) := by
  obtain ⟨P, hP⟩ := X.bounded_transition_lifted word sign n'
  have hβ0 : 0 ≤ ∑ π ∈ X.prefactors word sign n', |(π.2.1 : ℝ)| / X.denominator +
      ∑ π ∈ X.boundedPrefactors word sign n', |(π.1 : ℝ)| / X.denominator :=
    add_nonneg (Finset.sum_nonneg fun π _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun π _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
  refine ⟨P + (∑ π ∈ X.prefactors word sign n', π.2.2.2) + ∑ π ∈ X.boundedPrefactors word sign n', π.2,
    ∑ π ∈ X.prefactors word sign n', |(π.2.1 : ℝ)| / X.denominator +
      ∑ π ∈ X.boundedPrefactors word sign n', |(π.1 : ℝ)| / X.denominator, hβ0, fun N hN => ?_⟩
  refine ordSB_main_N hmodel X G hc word sign n' P hP _ _ (by omega) ?_ ?_ hβ0 ?_ ?_ N hN
  · intro π hπ
    exact le_trans (Finset.single_le_sum (f := fun π => π.2.2.2) (fun _ _ => Nat.zero_le _) hπ)
      (by omega)
  · intro π hπ
    exact le_trans (Finset.single_le_sum (f := fun π => π.2) (fun _ _ => Nat.zero_le _) hπ)
      (by omega)
  · intro π hπ
    exact le_trans (Finset.single_le_sum (f := fun π => |(π.2.1 : ℝ)| / X.denominator)
      (fun _ _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) hπ)
      (le_add_of_nonneg_right (Finset.sum_nonneg fun π _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))
  · intro π hπ
    exact le_trans (Finset.single_le_sum (f := fun π => |(π.1 : ℝ)| / X.denominator)
      (fun _ _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) hπ)
      (le_add_of_nonneg_left (Finset.sum_nonneg fun π _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))

end Hilbert16.AdditiveA
