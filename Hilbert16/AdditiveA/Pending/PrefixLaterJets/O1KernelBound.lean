import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenOuterFringeBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Defs
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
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
/-! # Bounds of the finite-anchor kernels of an ordinary inner clock with the actual outer slot -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The closed ball of radius `3/2` of the ordinary radius lies in the ordinary domain of the chart. -/
private lemma closedBall_mid_subset_geomOrdDomain (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
      additiveGeomOrdDomain X G := by
  have hr := additiveOrdRadius_pos X G
  unfold additiveGeomOrdDomain
  exact Metric.closedBall_subset_ball (by linarith)

/-- The ordinary point of a point of the middle room lies in the ordinary domain. -/
private lemma mid_ordinary_mem_geomOrdDomain (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n} (hy : y ∈ additiveGeomMidRoom hmodel X G) :
    y.2 ∈ additiveGeomOrdDomain X G := by
  have hr := additiveOrdRadius_pos X G
  unfold additiveGeomOrdDomain
  exact Metric.ball_subset_ball (by linarith) hy.1

/-- The unit prefactor of the bounded fringe kernel is bounded on the middle room. The parameters are the
outer correction `θ_Q` and the ordinary point; the chart clock is in the slit plane on the closed ball of radius
`3/2` of the ordinary radius, so the compactness argument of `exists_largePrefactorUnit_bound` applies.
Source: `06-additive.tex:1209–1300,1436–1450`. -/
private lemma exists_boundedFringePrefactorUnit_mid_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (π : ℤ × ℤ × ℕ × ℕ) (vExp : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ additiveGeomMidRoom hmodel X G,
      ‖boundedFringePrefactorUnit hmodel X G π vExp y‖ ≤ M := by
  have hsub := closedBall_mid_subset_geomOrdDomain X G
  let K : Set (ℂ × ComplexSpace n) :=
    Metric.closedBall (0 : ℂ) (3 / 32) ×ˢ
      Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKdom : ∀ p ∈ K, p.2 ∈ (additiveChartExtension G).domain := fun p hp =>
    (additiveGeomOrdDomain_subset_target X G (hsub hp.2)).1.1.1.1.1
  have hKc0 : ∀ w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G),
      w ∈ (additiveChartData G).clock0.domain := fun w hw =>
    (additiveGeomOrdDomain_subset_target X G (hsub hw)).1.1.1.1.2
  have hbg : ∀ u : Fin m, ContinuousOn
      (fun p : ℂ × ComplexSpace n => (additiveChartExtension G).background p.2 u) K :=
    fun u => ((additiveChartExtension G).background_analytic u).continuousOn.comp
      continuous_snd.continuousOn fun p hp => hKdom p hp
  have hgc : ContinuousOn (chartClock0Ord G)
      (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) := fun w hw =>
    (analyticAt_chartClock0Ord G (hKc0 w hw)).continuousAt.continuousWithinAt
  have hcont0 : ContinuousOn (fun p : ℂ × ComplexSpace n => chartClock0Ord G p.2) K :=
    ContinuousOn.comp hgc continuous_snd.continuousOn fun p hp => hp.2
  have hslit : ∀ p ∈ K, chartClock0Ord G p.2 ∈ Complex.slitPlane := fun p hp =>
    (ordinary_clock0_mem_innerRoom_on_geomOrd X G hc true (hsub hp.2)).2
  have hlogT : ContinuousOn (fun p : ℂ × ComplexSpace n => Complex.log (1 + p.1)) K :=
    ContinuousOn.clog (by fun_prop) fun p hp =>
      slitPlane_one_add_of_norm_lt_half
        (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hp.1) (by norm_num))
  have hf1 : ContinuousOn
      (fun p : ℂ × ComplexSpace n => chargePower X.denominator π.1 (chartClock0Ord G p.2)) K := by
    unfold chargePower
    exact ContinuousOn.cpow_const hcont0 hslit
  have hf2 : ContinuousOn
      (fun p : ℂ × ComplexSpace n => Complex.log (chartClock0Ord G p.2) ^ π.2.2.1) K :=
    (ContinuousOn.clog hcont0 hslit).pow _
  have hf3 : ContinuousOn (fun p : ℂ × ComplexSpace n =>
      Complex.exp ((((π.2.1 : ℝ) / (X.denominator : ℝ) : ℝ) : ℂ) * Complex.log (1 + p.1))) K :=
    (continuousOn_const.mul hlogT).cexp
  have hf4 : ContinuousOn (fun p : ℂ × ComplexSpace n =>
      ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        (additiveChartExtension G).background p.2 (additiveOuterLeadNode hmodel G) +
        Complex.log (1 + p.1)) ^ vExp) K :=
    ((continuousOn_const.add (hbg _)).add hlogT).pow vExp
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn
    ((((hf1.mul hf2).mul hf3).mul hf4))
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  have hmem : (additiveThetaQ hmodel G y, y.2) ∈ K :=
    ⟨mem_closedBall_zero_iff.mpr hy.2.1, Metric.ball_subset_closedBall hy.1⟩
  have hbound := hC _ hmem
  unfold boundedFringePrefactorUnit unitLogFactorQ unitPower
  exact le_trans hbound (le_max_left _ _)

/-- The coefficient `invClockQ` of the outer fringe is bounded by `4 / binAnchor p` at a point of the middle
room whose outer slot is the outer argument at a point `y` in the bin `p`. Source: `06-additive.tex:1209–1300`. -/
private lemma norm_invClockQ_mid_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (y : ComplexSpace (n + k)) (p : ℤ)
    (hp : |16 * (outerLeadLog hmodel G y).re - p| ≤ 4)
    (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hmid : y' ∈ additiveGeomMidRoom hmodel X G)
    (hslot : y'.1 (slotHQ m) = (additiveGeomPresentation hmodel X G).argument (slotHQ m) y) :
    ‖invClockQ hmodel X G y'‖ ≤ 4 / binAnchor p := by
  have hdpos : 0 < X.denominator := X.denominator_pos
  have hdc : (X.denominator : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have harg : (additiveGeomPresentation hmodel X G).argument (slotHQ m) y =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G y) :=
    (additiveGeom_argument_formulas hmodel X G y).1
  have hpow : (Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G y)) ^
      X.denominator = Complex.exp (-outerLeadLog hmodel G y) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    field_simp
    try ring
  have hnorm1 : ‖y'.1 (slotHQ m) ^ X.denominator‖ =
      Real.exp (-(outerLeadLog hmodel G y).re) := by
    rw [hslot, harg, hpow, Complex.norm_exp, Complex.neg_re]
  -- `‖(1 + θ)⁻¹‖ ≤ 32/29` on the middle room
  have hθ : ‖additiveThetaQ hmodel G y'‖ ≤ 3 / 32 := hmid.2.1
  have hinv : ‖(1 + additiveThetaQ hmodel G y')⁻¹‖ ≤ 32 / 29 := by
    have h1 : 29 / 32 ≤ ‖1 + additiveThetaQ hmodel G y'‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-additiveThetaQ hmodel G y')
      rw [norm_neg, sub_neg_eq_add, norm_one] at this
      linarith
    rw [norm_inv]
    calc ‖1 + additiveThetaQ hmodel G y'‖⁻¹ ≤ (29 / 32 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) h1
      _ = 32 / 29 := by norm_num
  -- the bin estimate `exp (-Re L) ≤ exp (1/4) / binAnchor p`
  have hre : -(outerLeadLog hmodel G y).re ≤ -(p : ℝ) / 16 + 1 / 4 := by
    have h := abs_le.mp hp
    linarith [h.1]
  have hexp1 : Real.exp (-(outerLeadLog hmodel G y).re) ≤
      Real.exp (-(p : ℝ) / 16 + 1 / 4) := Real.exp_le_exp.mpr hre
  have hsplit : Real.exp (-(p : ℝ) / 16 + 1 / 4) =
      Real.exp (1 / 4) * (binAnchor p)⁻¹ := by
    rw [Real.exp_add, binAnchor, ← Real.exp_neg, neg_div]
    ring
  have he : Real.exp (1 / 4) ≤ 3 := by
    have h1 := Real.add_one_le_exp (-(1 / 4 : ℝ))
    have h2 : Real.exp (1 / 4) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 4 : ℝ)]
  have hA : 0 < (binAnchor p)⁻¹ := inv_pos.mpr (binAnchor_pos p)
  have e : ‖invClockQ hmodel X G y'‖ =
      ‖y'.1 (slotHQ m) ^ X.denominator‖ * ‖(1 + additiveThetaQ hmodel G y')⁻¹‖ := by
    unfold invClockQ
    rw [norm_mul]
  rw [e, hnorm1]
  calc Real.exp (-(outerLeadLog hmodel G y).re) * ‖(1 + additiveThetaQ hmodel G y')⁻¹‖
      ≤ (Real.exp (1 / 4) * (binAnchor p)⁻¹) * (32 / 29) :=
        mul_le_mul (hexp1.trans hsplit.le) hinv (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le hA.le)
    _ ≤ 3 * (binAnchor p)⁻¹ * (32 / 29) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hA.le) (by norm_num)
    _ ≤ 4 / binAnchor p := by
        rw [show (4 : ℝ) / binAnchor p = 4 * (binAnchor p)⁻¹ from div_eq_mul_inv _ _]
        linarith

/-- For an ordinary inner clock, the finite-anchor kernel of bin `p` is bounded at the points of its room in the
middle room whose outer inverse slot `h_Q` is the actual argument at an input `y` with `16 Re log (A₀ Z_i)(y)`
within `4` of `p`.

Proof sketch: `invClockQ y' = y'_{hQ}^d (1 + Θ_Q y')⁻¹` (`PrefixShifts.lean`) with
`y'_{hQ} = argument hQ y = exp (-(1/d) outerLeadLog hmodel G y)` (`additiveGeom_argument_formulas`,
`Pending/PrefixLeadJets/GeomArguments.lean`), so `‖y'_{hQ}^d‖ = exp (-Re outerLeadLog y) ≤ e^{1/4} / binAnchor p`
(`binAnchor p = exp (p/16)`, `p ≤ 16 Re outerLeadLog y + 4`) and `‖(1 + Θ_Q)⁻¹‖ ≤ 32/29` on the middle room: hence
`‖invClockQ y'‖ ≤ 4 / binAnchor p`. Then `norm_frozenOuterFringeSum_le`
(`PrefixColumnStructure/FrozenOuterFringeBound.lean:24`, `hπ`) at `q := chartClock0Ord G y'.2` (inner room by
`ordinary_clock0_mem_innerRoom_on_geomOrd`, `‖q‖ < binAnchor p` and the ratio from the room), `ζ` and `w` from the
middle room (`‖ζ‖ ≤ 3/4 X.radius`, `chartBoundedOrd` in `X.room` via `additiveOrdTarget`), `z := invClockQ` bounds the
sum by `2 G`; the unit `boundedFringePrefactorUnit` is bounded on the middle room (`chargePower`, `Complex.log` of the
bounded inner clock on the compact closed ordinary ball, `unitPower` and `unitLogFactorQ` as in
`exists_largePrefactorUnit_bound`, `PrefixColumnStructure/LargePrefactorUnitBound.lean`). Source: `06-additive.tex:1209–1300,1436–1450`. -/
theorem additivePrefix_boundedFringeKernel_late_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') (vExp : ℕ) (Y : ℝ) :
    ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ (y : ComplexSpace (n + k)) (p : ℤ)
      (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) (q : ℂ),
      |16 * (outerLeadLog hmodel G y).re - p| ≤ 4 →
      y' ∈ additiveGeomMidRoom hmodel X G → ‖y'.1‖ ≤ Y →
      y'.1 (slotHQ m) = (additiveGeomPresentation hmodel X G).argument (slotHQ m) y →
      (y'.1, (q, y'.2)) ∈ additiveFringeRoomOrd hmodel X G p →
      ‖additivePrefix_boundedFringeKernel hmodel X G word sign n' π vExp p (y'.1, (q, y'.2))‖ ≤ Mk := by
  obtain ⟨M, hM0, hM⟩ := exists_boundedFringePrefactorUnit_mid_bound hmodel X G hc π vExp
  have hG₀pos : 0 < (X.fringe_gevrey word sign n' π).choose :=
    (X.fringe_gevrey word sign n' π).choose_spec.1
  refine ⟨M * (2 * (X.fringe_gevrey word sign n' π).choose), mul_nonneg hM0 (by linarith), ?_⟩
  intro y p y' q hp hmid _hY hslot hfr
  have hwdom := mid_ordinary_mem_geomOrdDomain hmodel X G hmid
  have hq := (ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hwdom).1
  have hrad := X.radius_positive
  have hζ : additiveSmallArgs hmodel X G y' ∈ Metric.ball (0 : Fin 5 → ℂ) X.radius := by
    rw [mem_ball_zero_iff]
    have hs := hmid.2.2.2
    linarith
  have hw : chartBoundedOrd G y'.2 ∈ X.room :=
    (additiveGeomOrdDomain_subset_target X G hwdom).1.2
  have hqR : ‖chartClock0Ord G y'.2‖ < binAnchor p := hfr.2.1
  have hrat : ‖additiveSmallArgs hmodel X G y' 0‖ ^ X.denominator * binAnchor p <
      64 * ‖chartClock0Ord G y'.2‖ := hfr.2.2
  have hz := norm_invClockQ_mid_le hmodel X G y p hp y' hmid hslot
  have hsum := norm_frozenOuterFringeSum_le X G word sign n' π hπ p (chartClock0Ord G y'.2)
    (additiveSmallArgs hmodel X G y') (chartBoundedOrd G y'.2) (invClockQ hmodel X G y')
    hq hqR hζ hw hrat hz
  have hunit := hM y' hmid
  unfold additivePrefix_boundedFringeKernel
  dsimp only
  rw [norm_mul]
  exact mul_le_mul hunit hsum (norm_nonneg _) hM0

end Hilbert16.AdditiveA
