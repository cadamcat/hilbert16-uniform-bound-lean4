import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenOuterFringeBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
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
/-! # Bounds of the finite-anchor kernels of a primary inner clock with the actual outer slot -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- On the middle room the large prefactor unit is bounded. It is a product of fixed complex powers of two
corrections and of logarithms of analytic factors, all continuous on a compact parameter set that contains
the middle room. -/
private theorem largePrefactorUnit_bounded_midRoom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ additiveGeomMidRoom hmodel X G,
        ‖largePrefactorUnit hmodel X G r₀ π uExp vExp y‖ ≤ M := by
  have hRpos : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  have hsub : additiveGeomOrdDomain X G ⊆ (additiveChartExtension G).domain :=
    fun w hw => (additiveGeomOrdDomain_subset_target X G hw).1.1.1.1.1
  let K : Set (ℂ × ℂ × ComplexSpace n) :=
    Metric.closedBall (0 : ℂ) (3 / 32) ×ˢ
      (Metric.closedBall (0 : ℂ) (3 / 32) ×ˢ
        Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G))
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hKdom : ∀ p ∈ K, p.2.2 ∈ (additiveChartExtension G).domain := by
    intro p hp
    apply hsub
    exact Metric.closedBall_subset_ball (by linarith) hp.2.2
  have hbg : ∀ u : Fin m, ContinuousOn
      (fun p : ℂ × ℂ × ComplexSpace n => (additiveChartExtension G).background p.2.2 u) K :=
    fun u => ((additiveChartExtension G).background_analytic u).continuousOn.comp
      (continuous_snd.comp continuous_snd).continuousOn fun p hp => hKdom p hp
  have hlogT : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n => Complex.log (1 + p.1)) K :=
    ContinuousOn.clog (by fun_prop) fun p hp =>
      slitPlane_one_add_of_norm_lt_half
        (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hp.1) (by norm_num))
  have hlogS : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n => Complex.log (1 + p.2.1)) K :=
    ContinuousOn.clog (by fun_prop) fun p hp =>
      slitPlane_one_add_of_norm_lt_half
        (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hp.2.1) (by norm_num))
  have hA : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n =>
      Complex.exp ((((π.1 : ℝ) / (X.denominator : ℝ) : ℝ) : ℂ) * Complex.log (1 + p.1))) K :=
    (continuousOn_const.mul hlogT).cexp
  have hB : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n =>
      Complex.exp ((((π.2.1 : ℝ) / (X.denominator : ℝ) : ℝ) : ℂ) * Complex.log (1 + p.2.1))) K :=
    (continuousOn_const.mul hlogS).cexp
  have hI : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n =>
      (Real.log ((G.primary r₀).coefficient (primaryLead (G.primary r₀))) : ℂ) +
        (additiveChartExtension G).background p.2.2 (primaryLead (G.primary r₀)) +
        Complex.log (1 + p.1)) K :=
    (continuousOn_const.add (hbg _)).add hlogT
  have hQ : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n =>
      (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        (additiveChartExtension G).background p.2.2 (additiveOuterLeadNode hmodel G) +
        Complex.log (1 + p.2.1)) K :=
    (continuousOn_const.add (hbg _)).add hlogS
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn
    (((hA.mul hB).mul (hI.pow uExp)).mul (hQ.pow vExp))
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  have hmem : (additiveThetaInner G y, additiveThetaQ hmodel G y, y.2) ∈ K :=
    ⟨mem_closedBall_zero_iff.mpr hy.2.2.1, mem_closedBall_zero_iff.mpr hy.2.1,
      Metric.ball_subset_closedBall hy.1⟩
  have hbound := hC _ hmem
  simp only [Pi.mul_apply, Pi.pow_apply] at hbound
  unfold largePrefactorUnit unitPower unitLogFactorInner unitLogFactorQ
  exact le_trans hbound (le_max_left _ _)

/-- On the middle room, the outer inverse clock is at most `4 / binAnchor p` when the outer lead logarithm of
the input lies within `4` of `p`. The power of the outer slot has norm `exp (-Re outerLeadLog)`, and the
correction factor `(1 + θ)⁻¹` has norm at most `32/29` because `‖θ‖ ≤ 3/32`. -/
private theorem invClockQ_norm_le_of_outerLead_near (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (y : ComplexSpace (n + k)) (p : ℤ)
    (hp : |16 * (outerLeadLog hmodel G y).re - p| ≤ 4)
    (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hmid : y' ∈ additiveGeomMidRoom hmodel X G)
    (hslot : y'.1 (slotHQ m) = (additiveGeomPresentation hmodel X G).argument (slotHQ m) y) :
    ‖invClockQ hmodel X G y'‖ ≤ 4 / binAnchor p := by
  have hd : (X.denominator : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt X.denominator_pos)
  have harg : (additiveGeomPresentation hmodel X G).argument (slotHQ m) y =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G y) :=
    (additiveGeom_argument_formulas hmodel X G y).1
  have hpow : ‖y'.1 (slotHQ m) ^ X.denominator‖ = Real.exp (-(outerLeadLog hmodel G y).re) := by
    rw [hslot, harg, ← Complex.exp_nat_mul]
    have heq : (X.denominator : ℂ) * (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G y) =
        -outerLeadLog hmodel G y := by field_simp
    rw [heq, Complex.norm_exp, Complex.neg_re]
  have hθ : ‖additiveThetaQ hmodel G y'‖ ≤ 3 / 32 := hmid.2.1
  have hden : (29 / 32 : ℝ) ≤ ‖1 + additiveThetaQ hmodel G y'‖ := by
    have htri : (1 : ℝ) ≤ ‖1 + additiveThetaQ hmodel G y'‖ + ‖additiveThetaQ hmodel G y'‖ := by
      simpa using norm_sub_le (1 + additiveThetaQ hmodel G y') (additiveThetaQ hmodel G y')
    linarith
  have hinv : ‖1 + additiveThetaQ hmodel G y'‖⁻¹ ≤ (29 / 32 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hden
  have hnorm : ‖invClockQ hmodel X G y'‖ ≤
      Real.exp (-(outerLeadLog hmodel G y).re) * (29 / 32 : ℝ)⁻¹ := by
    unfold invClockQ
    rw [norm_mul, norm_inv, hpow]
    exact mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg _)
  have he14 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    calc Real.exp (1 / 4 : ℝ) ≤ 1 / (1 - 1 / 4 : ℝ) :=
          Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ 2 := by norm_num
  have hE : Real.exp (-(outerLeadLog hmodel G y).re) * binAnchor p ≤ 2 := by
    unfold binAnchor
    rw [← Real.exp_add]
    have hdiff : -(outerLeadLog hmodel G y).re + (p : ℝ) / 16 ≤ 1 / 4 := by
      linarith [(abs_le.mp hp).1]
    exact (Real.exp_le_exp.mpr hdiff).trans he14
  rw [le_div_iff₀ (binAnchor_pos p)]
  calc ‖invClockQ hmodel X G y'‖ * binAnchor p
      ≤ (Real.exp (-(outerLeadLog hmodel G y).re) * (29 / 32 : ℝ)⁻¹) * binAnchor p :=
        mul_le_mul_of_nonneg_right hnorm (binAnchor_pos p).le
    _ = (Real.exp (-(outerLeadLog hmodel G y).re) * binAnchor p) * (29 / 32 : ℝ)⁻¹ := by ring
    _ ≤ 2 * (29 / 32 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hE (by norm_num)
    _ ≤ 4 := by norm_num

/-- For a primary inner clock, the finite-anchor kernel of bin `p` is bounded at the points of its room in the
middle room whose outer inverse slot `h_Q` is the actual argument at an input `y` with `16 Re log (A₀ Z_i)(y)`
within `4` of `p`.

Proof sketch: as `additivePrefix_boundedFringeKernel_late_bound` (`O1KernelBound.lean`): `‖invClockQ y'‖ ≤ 4 / binAnchor p`;
`norm_frozenOuterFringeSum_le` (`hπ`) at `q := y.2.1` of the room (inner room, `‖q‖ < binAnchor p`, ratio), `ζ`, `w` from the
middle room, `z := invClockQ`, gives `2 G`; the unit by `exists_largePrefactorUnit_bound`
(`PrefixColumnStructure/LargePrefactorUnitBound.lean:23`). Source: `06-additive.tex:1209–1300,1436–1450`. -/
theorem additivePrefix_largeFringeKernel_late_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') (r₀ : Fin G.primaryCount) (uExp vExp : ℕ) (Y : ℝ) :
    ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ (y : ComplexSpace (n + k)) (p : ℤ)
      (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) (q : ℂ),
      |16 * (outerLeadLog hmodel G y).re - p| ≤ 4 →
      y' ∈ additiveGeomMidRoom hmodel X G → ‖y'.1‖ ≤ Y →
      y'.1 (slotHQ m) = (additiveGeomPresentation hmodel X G).argument (slotHQ m) y →
      (y'.1, (q, y'.2)) ∈ additiveFringeRoomPrim hmodel X G sign p →
      ‖additivePrefix_largeFringeKernel hmodel X G word sign n' π r₀ uExp vExp p (y'.1, (q, y'.2))‖ ≤ Mk := by
  obtain ⟨M, hM, hU⟩ := largePrefactorUnit_bounded_midRoom hmodel X G r₀ π uExp vExp
  have hG : 0 < (X.fringe_gevrey word sign n' π).choose :=
    (X.fringe_gevrey word sign n' π).choose_spec.1
  refine ⟨M * (2 * (X.fringe_gevrey word sign n' π).choose),
    mul_nonneg hM (mul_nonneg (by norm_num) hG.le), ?_⟩
  intro y p y' q hp hmid _hY hslot hroom
  have hQ := invClockQ_norm_le_of_outerLead_near hmodel X G y p hp y' hmid hslot
  have hwide : y'.2 ∈ additiveGeomOrdDomain X G := hroom.1.1
  have htarget := additiveGeomOrdDomain_subset_target X G hwide
  have hroomX : chartBoundedOrd G y'.2 ∈ X.room := htarget.1.2
  have hζ : additiveSmallArgs hmodel X G y' ∈ Metric.ball 0 X.radius := hroom.1.2.2.2
  have hsum := norm_frozenOuterFringeSum_le X G word sign n' π hπ p q
    (additiveSmallArgs hmodel X G y') (chartBoundedOrd G y'.2) (invClockQ hmodel X G y')
    hroom.2.1 hroom.2.2.1 hζ hroomX hroom.2.2.2 hQ
  unfold additivePrefix_largeFringeKernel
  rw [norm_mul]
  exact mul_le_mul (hU y' hmid) hsum (norm_nonneg _) hM

end Hilbert16.AdditiveA
