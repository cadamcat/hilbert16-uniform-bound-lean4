import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.InnerClockMotion
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorUnitBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.PlanInputOrdinaryRoom
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ShiftedOrdinaryAnalyticGrowth
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.FiniteBinDefect
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.Pending.PrefixWeightedScaleBase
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
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAdditiveFringeRate
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # The prescribed additive defect rate at a primary outer clock

The family-dependent inner margin determines the local extraction
radii. The finitely many formal outer fringe terms determine their
common decay exponent before the family.
Source: 06-additive.tex:1436–1460; 04-calculus.tex:42–77.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The primary clock margin leaves the outer extraction rate unchanged. -/
theorem additivePrefix_primaryOuterExtract_sub_bound_atRate (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : Fin m) (α : Space j.val) (hj : 0 < j.val)
    (hjmin : j.val ≤ min (primaryLead (G.primary r₀)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r₀)))))
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n')
    (uExp vExp : ℕ) :
    ∃ ρ c K C : ℝ, 0 < ρ ∧ 0 ≤ c ∧ 0 ≤ K ∧ 0 ≤ C ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), z ∈ ((T.test i).geometry.room sign j).domain →
        H.Ready (T.test i).path z.re →
        (T.test i).input z ∈ additivePrefixDomain hmodel X G sign j.val →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l →
          ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l →
          |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) →
        1 ≤ (outerLeadLog hmodel G ((T.test i).input z)).re →
        ∀ p ∈ Finset.Icc (⌊16 * (outerLeadLog hmodel G ((T.test i).input z)).re⌋ - 1)
            (⌊16 * (outerLeadLog hmodel G ((T.test i).input z)).re⌋ + 2),
          ∀ x ∈ Metric.ball ((T.test i).input z) (ρ * Real.exp (-(c * t))),
            ‖paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_outerFringeKernel hmodel X G word sign n' π
                (largePrefactorUnit hmodel X G r₀ π uExp vExp) Prod.fst p)
              (chartClock0Val G) j.val j.isLt.le α x -
              paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_outerFringeKernel hmodel X G word sign n' π
                (largePrefactorUnit hmodel X G r₀ π uExp vExp) Prod.fst ⌊16 * (outerLeadLog hmodel G ((T.test i).input z)).re⌋)
              (chartClock0Val G) j.val j.isLt.le α x‖ ≤
              K * Real.exp (C * t) *
                Real.exp (-(outerFringeExtractRate (G := G) hπ * Real.exp (outerLeadLog hmodel G ((T.test i).input z)).re)) := by
  classical
  have hjl := hjmin.trans (Nat.min_le_left _ _)
  have hjr := hjmin.trans (Nat.min_le_right _ _)
  have hjs : j.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
    by_cases hsl : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) <
        (primaryLead (G.primary r₀)).val
    · exact hjr.trans_eq ((inner_retirement_order_local hmodel G hc).2.2.2.2 hsl)
    · exact hjl.trans (not_lt.mp hsl)
  obtain ⟨η, hη, H, hH, hmargin⟩ :=
    additivePrefix_primaryInnerMargin hmodel X G word R O hO T hrooms r₀ hc j hj hjl
  obtain ⟨L, hL, hmotion⟩ := chartClock0Val_lipschitz_retained X G j.val (by
    intro u hu
    rw [hc, clockCoefficients_local]
    exact (Classical.choose_spec (G.primary r₀).positive_leading).2 u
      (Fin.lt_def.mpr (hu.trans_le hjl)))
  obtain ⟨M, hM, hMbd⟩ := exists_largePrefactorUnit_bound hmodel X G r₀ π uExp vExp
  have hUan : ∀ y ∈ additiveGeomWideRoom hmodel X G,
      AnalyticAt ℂ (largePrefactorUnit hmodel X G r₀ π uExp vExp) y := by
    intro y hy
    have hemb : AnalyticAt ℂ
        (fun y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n => (y.1, ((0 : ℂ), y.2))) y :=
      analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
    have hlift := analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp
      (y := (y.1, ((0 : ℂ), y.2))) hy
    exact analyticAt_comp_of
      (f := fun y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n => (y.1, ((0 : ℂ), y.2)))
      (g := fun y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        largePrefactorUnit hmodel X G r₀ π uExp vExp (y.1, y.2.2)) hemb hlift
  obtain ⟨ρ, c, K, C, hρ, hc', hK, hC, hextract⟩ :=
    additivePrefix_outerFringeExtract_sub_bound_atRate hmodel X G word sign n' π hπ j.val j.isLt.le α hjs
      (fun r0 h => by rw [hc] at h; cases h; exact hjr)
      (largePrefactorUnit hmodel X G r₀ π uExp vExp) Prod.fst (chartClock0Val G)
      M L η hM hL hη hUan hMbd (fun _ _ _ => analyticAt_fst)
      (fun x hx => analyticAt_chartClock0Val G (additiveGeomOrdDomain_subset_target X G hx).1.1)
      (fun _ => rfl) hmotion
  refine ⟨ρ, c, K, C, hρ, hc', hK, hC, H, hH, ?_⟩
  intro i z hz hr hx t ht hscales hre hL1 p hp x hxb
  have hx' := hx
  unfold additivePrefixDomain at hx'
  rw [hc] at hx'
  dsimp only at hx'
  rw [ite_eq_left hjmin] at hx'
  have hqnorm : 1 < ‖chartClock0Val G ((T.test i).input z)‖ :=
    (X.threshold_large.trans hx'.2.1.1).trans_le (Complex.re_le_norm _)
  have houter : 0 ≤ (outerLeadLog hmodel G ((T.test i).input z)).re := by
    have he : Real.exp 0 < Real.exp (outerLeadLog hmodel G ((T.test i).input z)).re := by
      rw [Real.exp_zero]
      linarith [hx'.2.2.2.1]
    exact (Real.exp_lt_exp.mp he).le
  exact hextract t ht ((T.test i).input z) hx'.1
    (additivePrefix_plan_input_ordinaryBall hmodel X G word R O hO (T.test i) sign j z hz)
    hscales hre hL1 hx'.2.2.2.1 (hmargin i sign z hz hr) hx'.2.2.2.2 p hp x hxb

/-- Take the common rate of the finite outer fringe terms before the test family. -/
theorem additivePrefix_primaryOuterDefectBound_atRate (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : Fin m) (α : Space j.val) (hj : 0 < j.val)
    (hjmin : j.val ≤ min (primaryLead (G.primary r₀)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r₀))))) (N : ℕ) :
    ∃ cd : ℝ, 0 < cd ∧ ∀ (R O : PacketRequest m n k b),
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O →
      ∀ {ι : Type} (T : ControlledPacketTests F b O ι),
      (∀ i, ChartTestRooms (additiveChartExtension G) (T.test i)) →
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), z ∈ ((T.test i).geometry.room sign j).domain →
        H.Ready (T.test i).path z.re →
        (T.test i).input z ∈ additivePrefixDomain hmodel X G sign j.val →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l →
          ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l →
          |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) →
        1 ≤ (outerLeadLog hmodel G ((T.test i).input z)).re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ∀ c : Fin (n + k),
          ‖complexIndependentJet ((c, true) :: w) (additivePrefixValue hmodel X G word sign j.val j.isLt.le α) ((T.test i).input z) -
            Complex.I * complexIndependentJet ((c, false) :: w) (additivePrefixValue hmodel X G word sign j.val j.isLt.le α) ((T.test i).input z)‖ ≤
            A * Real.exp (B * t) *
              Real.exp (-(cd * Real.exp (outerLeadLog hmodel G ((T.test i).input z)).re)) := by
  classical
  let n' := additiveCharge hmodel G α
  let I := Σ π : {π // π ∈ X.prefactors word sign n'},
    (Fin π.val.2.2.1 → Option (Fin m)) × (Fin π.val.2.2.2 → Option (Fin m))
  let ν (e : I) := largePrefactorShift hmodel X G r₀ n' e.1.val e.2.1 e.2.2
  let α' (e : I) := α - restrictSpacePrefix j.val j.isLt.le (ν e)
  let f (e : I) := largePrefactorOrd hmodel X G r₀ n' e.1.val e.2.1 e.2.2
  let pref (e : I) (x : ComplexSpace (n + k)) :=
    flagShiftFrom (additiveChartExtension G) j.val (ν e) x * f e (complexOrdinaryPart x)
  let term (e : I) (p : ℤ) := paramExtract (additiveGeomPresentation hmodel X G)
    (additivePrefix_outerFringeKernel hmodel X G word sign n' e.1.val
      (largePrefactorUnit hmodel X G r₀ e.1.val
        (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)) Prod.fst p)
      (chartClock0Val G) j.val j.isLt.le (α' e)
  let cd₂ (e : I) : ℝ := outerFringeExtractRate (G := G) e.1.property
  let cd : ℝ := if hI : Nonempty I then
    (Finset.univ : Finset I).inf' (Finset.univ_nonempty_iff.mpr hI) cd₂ else 1
  have hcd : 0 < cd := by
    by_cases hI : Nonempty I
    · simp only [cd, dif_pos hI]
      exact (Finset.lt_inf'_iff _).mpr fun e _ => outerFringeExtractRate_positive (G := G) e.1.property
    · simp only [cd, dif_neg hI]; norm_num
  have hcd_le : ∀ e : I, cd ≤ cd₂ e := by
    intro e
    have hI : Nonempty I := ⟨e⟩
    simp only [cd, dif_pos hI]
    exact Finset.inf'_le _ (Finset.mem_univ e)
  refine ⟨cd, hcd, ?_⟩
  intro R O hO ι T hrooms
  choose ρ₀ c₀ K₀ C₀ hρ₀ hc₀ hK₀ hC₀ Hs hHs hcoeff using fun e : I =>
    additivePrefix_primaryOuterExtract_bound hmodel X G word R O hO T hrooms
      r₀ hc sign j (α' e) hj hjmin n' e.1.val e.1.property
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
  choose ρ₂ c₂ K₂ C₂ hρ₂ hc₂ hK₂ hC₂ Hd hHd hsub using fun e : I =>
    additivePrefix_primaryOuterExtract_sub_bound_atRate hmodel X G word R O hO T hrooms
      r₀ hc sign j (α' e) hj hjmin n' e.1.val e.1.property
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
  choose ρ₁ c₁ K₁ C₁ hρ₁ hc₁ hK₁ hC₁ hpre using fun e : I =>
    shiftedOrdinary_exists_analytic_ball_bound hmodel X G j.val (ν e) (f e)
      (analyticOnNhd_largePrefactorOrd hmodel X G r₀ n' e.1.val e.2.1 e.2.2)
  obtain ⟨A, B, hA, hB, hbin⟩ :=
    binWindow_finite_product_defect_bound N (fun e => min (ρ₀ e) (ρ₂ e)) ρ₁ K₂ K₁
      (fun e => max (c₀ e) (c₂ e)) c₁ C₂ C₁
      (fun e => lt_min (hρ₀ e) (hρ₂ e)) hρ₁ hK₂ (fun e => le_trans zero_le_one (hK₁ e))
      (fun e => le_trans (hc₀ e) (le_max_left _ _)) hc₁ hC₂ hC₁
  let H : RateThreshold m :=
    ⟨(Finset.univ : Finset I).toList.flatMap (fun e => (Hs e).comparisons ++ (Hd e).comparisons)⟩
  have hfun : additivePrefixValue hmodel X G word sign j.val j.isLt.le α =
      fun x => ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ e : I, pref e x * term e p x := by
    funext x
    simp only [additivePrefixValue, hc, if_pos hjmin]
    apply finsum_congr
    intro p
    congr 1
    symm
    dsimp only [I, pref, term, ν, α', f, n', additivePrefix_outerFringeKernel]
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    symm
    exact Finset.sum_subtype (X.prefactors word sign (additiveCharge hmodel G α))
      (fun _ => Iff.rfl) _
  refine ⟨A, B, hA, hB, H, ?_, ?_⟩
  · intro e he
    obtain ⟨idx, _, hidx⟩ := List.mem_flatMap.mp he
    rcases List.mem_append.mp hidx with h | h
    · exact hHs idx e h
    · exact hHd idx e h
  intro i z hz hr hx t ht hscales hre hL1 w hw c
  rw [hfun]
  refine hbin (n + k) (outerLeadLog hmodel G) pref term ((T.test i).input z) t _ ht
    (Real.exp_pos _).le ?_ w hw c
  intro e
  have hreadyS : (Hs e).Ready (T.test i).path z.re := by
    intro q hq
    exact hr q (List.mem_flatMap.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e),
      List.mem_append_left _ hq⟩)
  have hreadyD : (Hd e).Ready (T.test i).path z.re := by
    intro q hq
    exact hr q (List.mem_flatMap.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e),
      List.mem_append_right _ hq⟩)
  have hF := hcoeff e i z hz hreadyS hx t ht hscales hre
  have hD := hsub e i z hz hreadyD hx t ht hscales hre hL1
  have hP := hpre e ((T.test i).input z)
    (additivePrefix_plan_input_ordinaryBall hmodel X G word R O hO (T.test i) sign j z hz)
    t ht (fun l hl => hscales l (Fin.le_def.mpr hl))
      (fun l hl => hre l (Fin.le_def.mpr hl))
  set x₀ := (T.test i).input z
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

#print axioms additivePrefix_primaryOuterDefectBound_atRate

end Hilbert16.AdditiveA
