import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BoundedFringeUnitBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BoundedPrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.InnerClockMotion
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.InnerRoomMargin
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ShiftedOrdinaryAnalyticGrowth
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.FiniteBinDefect
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.OuterFringeExtractDifference
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.Pending.PrefixWeightedScaleBase
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Defects of the prefix values on the outer-bin bands of an ordinary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Neighbouring frozen outer fringe extractions of an ordinary inner clock differ by an amount
exponentially small in the outer clock. Source: `06-additive.tex:1436–1460`. -/
theorem additivePrefix_ordinaryOuterExtract_sub_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {v₀ : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') (vExp : ℕ) :
    ∃ ρ c K C cd : ℝ, 0 < ρ ∧ 0 ≤ c ∧ 0 ≤ K ∧ 0 ≤ C ∧ 0 < cd ∧
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        1 ≤ (outerLeadLog hmodel G x₀).re →
        ∀ p ∈ Finset.Icc (⌊16 * (outerLeadLog hmodel G x₀).re⌋ - 1)
            (⌊16 * (outerLeadLog hmodel G x₀).re⌋ + 2),
          ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
            ‖paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_outerFringeKernel hmodel X G word sign n' π
                (boundedFringePrefactorUnit hmodel X G π vExp)
                (fun y => chartClock0Ord G y.2) p) (fun _ => 0) j hj α x - paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_outerFringeKernel hmodel X G word sign n' π
                (boundedFringePrefactorUnit hmodel X G π vExp)
                (fun y => chartClock0Ord G y.2) ⌊16 * (outerLeadLog hmodel G x₀).re⌋) (fun _ => 0) j hj α x‖ ≤
              K * Real.exp (C * t) * Real.exp (-(cd * Real.exp (outerLeadLog hmodel G x₀).re)) := by
  classical
  obtain ⟨hv, _, _⟩ := ordinary_innerClock_mem_innerRoom X G hc D.ordinary_contains
  let Tq := (X.threshold + v₀.value b) / 2
  obtain ⟨η, hη, hmargin⟩ := additiveInnerRoom_exists_uniform_closedBall X.threshold Tq X.angle
    (by dsimp [Tq]; linarith) (by dsimp [Tq]; linarith [X.threshold_large]) X.angle_positive
  have hqmargin : ∀ w ∈ additiveGeomOrdDomain X G,
      Metric.closedBall (chartClock0Ord G w) η ⊆ additiveInnerRoom X.threshold X.angle sign := by
    intro w hw
    have hord := (additiveGeomOrdDomain_subset_target X G hw).2.2.2.2
    rw [hc] at hord
    have hre : 0 < (chartClock0Ord G w).re := by
      dsimp only at hord
      linarith [X.threshold_large]
    have him : |(chartClock0Ord G w).im| < (X.angle / 2) * (chartClock0Ord G w).re :=
      hord.2.1.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hre.le)
    apply hmargin sign _
    refine ⟨hord.1, ?_⟩
    have habs := abs_lt.mp him
    cases sign <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith
  obtain ⟨L, hL, hmotion⟩ := chartClock0Val_lipschitz_retained X G j (by
    intro u hu
    rw [hc, clockCoefficients_local]
    rfl)
  simp_rw [chartClock0Val_ordinary G hc] at hmotion
  obtain ⟨M, hM, hMbd⟩ := exists_boundedFringePrefactorUnit_bound hmodel X G hc π vExp
  have hUan : ∀ y ∈ additiveGeomWideRoom hmodel X G,
      AnalyticAt ℂ (boundedFringePrefactorUnit hmodel X G π vExp) y := by
    intro y hy
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hqv : AnalyticAt ℂ
        (fun z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n => chartClock0Ord G z.2) y :=
      analyticAt_comp_of (analyticAt_snd (p := y)) (analyticAt_chartClock0Ord G htarget.1.1.1.1.2)
    have hslit := (ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hy.1).2
    have hθ := analyticAt_additiveThetaQ hmodel X G hy.1
    have hlog : AnalyticAt ℂ (fun z => Complex.log (1 + additiveThetaQ hmodel G z)) y :=
      (analyticAt_const.add hθ).clog
        (slitPlane_one_add_of_norm_lt_half (hy.2.1.trans (by norm_num)))
    have hbg : AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n =>
        (additiveChartExtension G).background z.2 (additiveOuterLeadNode hmodel G)) y :=
      analyticAt_comp_of (analyticAt_snd (p := y))
        ((additiveChartExtension G).background_analytic _ _ htarget.1.1.1.1.1)
    exact ((((hqv.cpow analyticAt_const hslit).mul ((hqv.clog hslit).pow π.2.2.1)).mul
      ((analyticAt_const.mul hlog).cexp)).mul (((analyticAt_const.add hbg).add hlog).pow vExp))
  obtain ⟨ρ, c, K, C, cd, hρ, hc', hK, hC, hcd, hextract⟩ :=
    additivePrefix_outerFringeExtract_sub_bound hmodel X G word sign n' π hπ j hj α hjs
      (fun r0 h => by rw [hc] at h; cases h)
      (boundedFringePrefactorUnit hmodel X G π vExp) (fun y => chartClock0Ord G y.2) (fun _ => 0)
      M L η hM hL hη hUan hMbd
      (fun z w hw => analyticAt_comp_of (f := Prod.snd) (g := chartClock0Ord G)
        (analyticAt_snd (p := (z, w)))
        (analyticAt_chartClock0Ord G (additiveGeomOrdDomain_subset_target X G hw).1.1.1.1.2))
      (fun _ _ => analyticAt_const) (fun x => (chartClock0Val_ordinary G hc x).symm) hmotion
  refine ⟨ρ, c, K, C, cd, hρ, hc', hK, hC, hcd, ?_⟩
  intro x₀ hx₀ hord t ht hscales hre hL1 p hp x hxb
  have hx := hx₀
  unfold additivePrefixDomain at hx
  rw [hc] at hx
  dsimp only at hx
  rw [ite_eq_left hjs] at hx
  change x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j ∧
    (‖chartClock0Val G x₀‖ < (1 / 2) * Real.exp (outerLeadLog hmodel G x₀).re ∧
      additiveRatioMargin hmodel X G j x₀) at hx
  rw [chartClock0Val_ordinary G hc] at hx
  have hordgeom : complexOrdinaryPart x₀ ∈ additiveGeomOrdDomain X G :=
    Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hord
  have hqin := (ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hordgeom).1
  have hqnorm : 1 < ‖chartClock0Ord G (complexOrdinaryPart x₀)‖ :=
    (X.threshold_large.trans hqin.1).trans_le (Complex.re_le_norm _)
  have houter : 0 ≤ (outerLeadLog hmodel G x₀).re := by
    have he : Real.exp 0 < Real.exp (outerLeadLog hmodel G x₀).re := by
      rw [Real.exp_zero]
      linarith [hx.2.1]
    exact (Real.exp_lt_exp.mp he).le
  exact hextract t ht x₀ hx.1 hord hscales hre hL1 hx.2.1
    (hqmargin _ hordgeom) hx.2.2 p hp x hxb

/-- The independent defects of the prefix values on the outer-bin bands of an ordinary inner clock
(`j ≤ s`) are exponentially small in the outer clock, up to a factor exponential in the scale bound.
Source: `06-additive.tex:1436–1460,1519–1550`. -/
theorem additivePrefix_ordinaryOuterDefectBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {v₀ : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) (N : ℕ) :
    ∃ A B cd : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < cd ∧
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        1 ≤ (outerLeadLog hmodel G x₀).re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ∀ c : Fin (n + k),
          ‖complexIndependentJet ((c, true) :: w) (additivePrefixValue hmodel X G word sign j hj α) x₀ -
            Complex.I * complexIndependentJet ((c, false) :: w) (additivePrefixValue hmodel X G word sign j hj α) x₀‖ ≤
            A * Real.exp (B * t) * Real.exp (-(cd * Real.exp (outerLeadLog hmodel G x₀).re)) := by
  classical
  let n' := additiveCharge hmodel G α
  let I := Σ π : {π // π ∈ X.prefactors word sign n'},
    Fin π.val.2.2.2 → Option (Fin m)
  let ν (e : I) := boundedPrefactorShift hmodel X G n' e.1.val.2.1 e.2
  let α' (e : I) := α - restrictSpacePrefix j hj (ν e)
  let f (e : I) := boundedPrefactorOrd hmodel X G n' e.1.val.2.1 e.2
  let pref (e : I) (x : ComplexSpace (n + k)) :=
    flagShiftFrom (additiveChartExtension G) j (ν e) x * f e (complexOrdinaryPart x)
  let term (e : I) (p : ℤ) := paramExtract (additiveGeomPresentation hmodel X G)
    (additivePrefix_outerFringeKernel hmodel X G word sign n' e.1.val
      (boundedFringePrefactorUnit hmodel X G e.1.val (logChoiceUnitCount e.2))
      (fun y => chartClock0Ord G y.2) p) (fun _ => 0) j hj (α' e)
  choose ρ₀ c₀ K₀ C₀ hρ₀ hc₀ hK₀ hC₀ hcoeff using fun e : I =>
    additivePrefix_ordinaryOuterExtract_bound hmodel X G word hc sign j hj (α' e) hjs
      n' e.1.val e.1.property (logChoiceUnitCount e.2)
  choose ρ₂ c₂ K₂ C₂ cd₂ hρ₂ hc₂ hK₂ hC₂ hcd₂ hsub using fun e : I =>
    additivePrefix_ordinaryOuterExtract_sub_bound hmodel X G word hc sign j hj (α' e) hjs
      n' e.1.val e.1.property (logChoiceUnitCount e.2)
  choose ρ₁ c₁ K₁ C₁ hρ₁ hc₁ hK₁ hC₁ hpre using fun e : I =>
    shiftedOrdinary_exists_analytic_ball_bound hmodel X G j (ν e) (f e)
      (analyticOnNhd_boundedPrefactorOrd hmodel X G n' e.1.val.2.1 e.2)
  let cd : ℝ := if hI : Nonempty I then
    (Finset.univ : Finset I).inf' (Finset.univ_nonempty_iff.mpr hI) cd₂ else 1
  have hcd : 0 < cd := by
    by_cases hI : Nonempty I
    · simp only [cd, dif_pos hI]
      exact (Finset.lt_inf'_iff _).mpr fun e _ => hcd₂ e
    · simp only [cd, dif_neg hI]; norm_num
  have hcd_le : ∀ e : I, cd ≤ cd₂ e := by
    intro e
    have hI : Nonempty I := ⟨e⟩
    simp only [cd, dif_pos hI]
    exact Finset.inf'_le _ (Finset.mem_univ e)
  obtain ⟨A, B, hA, hB, hbin⟩ :=
    binWindow_finite_product_defect_bound N (fun e => min (ρ₀ e) (ρ₂ e)) ρ₁ K₂ K₁
      (fun e => max (c₀ e) (c₂ e)) c₁ C₂ C₁
      (fun e => lt_min (hρ₀ e) (hρ₂ e)) hρ₁ hK₂ (fun e => le_trans zero_le_one (hK₁ e))
      (fun e => le_trans (hc₀ e) (le_max_left _ _)) hc₁ hC₂ hC₁
  have hfun : additivePrefixValue hmodel X G word sign j hj α =
      fun x => ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ e : I, pref e x * term e p x := by
    funext x
    simp only [additivePrefixValue, hc, if_pos hjs]
    apply finsum_congr
    intro p
    congr 1
    symm
    dsimp only [I, pref, term, ν, α', f, n', additivePrefix_outerFringeKernel]
    rw [Fintype.sum_sigma]
    symm
    exact Finset.sum_subtype (X.prefactors word sign (additiveCharge hmodel G α))
      (fun _ => Iff.rfl) _
  refine ⟨A, B, cd, hA, hB, hcd, ?_⟩
  intro x₀ hx hord t ht hscales hre hL1 w hw c
  rw [hfun]
  refine hbin (n + k) (outerLeadLog hmodel G) pref term x₀ t _ ht
    (Real.exp_pos _).le ?_ w hw c
  intro e
  have hF := hcoeff e x₀ hx hord t ht hscales hre
  have hD := hsub e x₀ hx hord t ht hscales hre hL1
  have hP := hpre e x₀ hord t ht hscales hre
  set p₀ : ℤ := ⌊16 * (outerLeadLog hmodel G x₀).re⌋
  have hp₀ : p₀ ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by
    simp only [Finset.mem_Icc]; omega
  have hsub₀ : Metric.ball x₀ (min (ρ₀ e) (ρ₂ e) * Real.exp (-(max (c₀ e) (c₂ e) * t))) ⊆
      Metric.ball x₀ (ρ₀ e * Real.exp (-(c₀ e * t))) := by
    apply Metric.ball_subset_ball
    exact mul_le_mul (min_le_left _ _)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)))
      (Real.exp_nonneg _) (hρ₀ e).le
  have hsub₂ : Metric.ball x₀ (min (ρ₀ e) (ρ₂ e) * Real.exp (-(max (c₀ e) (c₂ e) * t))) ⊆
      Metric.ball x₀ (ρ₂ e * Real.exp (-(c₂ e * t))) := by
    apply Metric.ball_subset_ball
    exact mul_le_mul (min_le_right _ _)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)))
      (Real.exp_nonneg _) (hρ₂ e).le
  have hF₀ := hF p₀ hp₀
  refine ⟨hF₀.1.mono hsub₀, fun y hy => hF₀.2.1 y (hsub₀ hy), hP.1, hP.2, ?_⟩
  intro p hp
  refine ⟨(hF p hp).2.2.1.mono hsub₀, fun y hy => ?_⟩
  refine (hD p hp y (hsub₂ hy)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hK₂ e) (Real.exp_pos _).le)
  apply Real.exp_le_exp.mpr
  have := hcd_le e
  have hpos := Real.exp_pos (outerLeadLog hmodel G x₀).re
  nlinarith

end Hilbert16.AdditiveA
