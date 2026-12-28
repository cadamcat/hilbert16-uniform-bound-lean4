import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FiniteBinGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.InnerClockMotion
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorUnitBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ShiftedOrdinaryAnalyticGrowth
import Hilbert16.AdditiveA.Pending.PrefixOuterFringeExtract
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.Pending.PrefixWeightedScaleBase
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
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
# The primary outer-bin scale bound on the prefix domain alone
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A closed disc of radius `1/4` about a point of the margin room
`additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) sign` lies in the inner room of
threshold `X.threshold` and angle `X.angle`. -/
private theorem closedBall_quarter_subset_innerRoom (X : AdditiveChargeData K model)
    (sign : Bool) {q₀ : ℂ}
    (hq₀ : q₀ ∈ additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) sign) :
    Metric.closedBall q₀ (1 / 4) ⊆ additiveInnerRoom X.threshold X.angle sign := by
  intro q hq
  rw [Metric.mem_closedBall, dist_eq_norm] at hq
  have hre_n : |(q - q₀).re| ≤ ‖q - q₀‖ := Complex.abs_re_le_norm _
  have him_n : |(q - q₀).im| ≤ ‖q - q₀‖ := Complex.abs_im_le_norm _
  rw [Complex.sub_re] at hre_n
  rw [Complex.sub_im] at him_n
  obtain ⟨hr1, _⟩ := abs_le.mp (le_trans hre_n hq)
  obtain ⟨hi1, hi2⟩ := abs_le.mp (le_trans him_n hq)
  have ha := X.angle_positive
  have hM1 : X.threshold + 1 ≤ additiveInnerMargin X := le_max_left _ _
  have hM2 : 4 / X.angle + 2 ≤ additiveInnerMargin X := le_max_right _ _
  obtain ⟨hq₀re, hq₀im⟩ := hq₀
  have hq₀re' : 4 / X.angle + 2 < q₀.re := lt_of_le_of_lt hM2 hq₀re
  have h4 : X.angle * (4 / X.angle) = 4 := by field_simp
  have hre₀ : 4 + 2 * X.angle < X.angle * q₀.re := by
    have h := mul_lt_mul_of_pos_left hq₀re' ha
    rw [mul_add, h4] at h
    linarith
  have k1 : X.angle * (q₀.re - 1 / 4) ≤ X.angle * q.re :=
    mul_le_mul_of_nonneg_left (by linarith) ha.le
  show X.threshold < q.re ∧ -(X.angle * q.re) < (if sign then q.im else -q.im)
  refine ⟨by linarith, ?_⟩
  split_ifs at hq₀im ⊢ <;> nlinarith

/-- The primary-clock outer-bin extraction at a point of the prefix domain on the band `j`.
The inner-room margin comes from the margin conjunct of `additivePrefixDomain`, not from a
planned family, so the constants depend only on the prefactor `π` and the unit exponents.
Source: `06-additive.tex:1209–1300,1436–1450`; `07-regular.tex:528–557`. -/
private theorem additivePrefix_primaryOuterExtract_free (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjmin : j ≤ min (primaryLead (G.primary r₀)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r₀)))))
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n')
    (uExp vExp : ℕ) :
    ∃ ρ c K C : ℝ, 0 < ρ ∧ 0 ≤ c ∧ 1 ≤ K ∧ 0 ≤ C ∧
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        ∀ p ∈ Finset.Icc (⌊16 * (outerLeadLog hmodel G x₀).re⌋ - 1)
            (⌊16 * (outerLeadLog hmodel G x₀).re⌋ + 2),
          AnalyticOnNhd ℂ (outerLeadLog hmodel G)
            (Metric.ball x₀ (ρ * Real.exp (-(c * t)))) ∧
          (∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
            ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ ≤ 1 / 64) ∧
          AnalyticOnNhd ℂ
            (paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_outerFringeKernel hmodel X G word sign n' π
                (largePrefactorUnit hmodel X G r₀ π uExp vExp) Prod.fst p)
              (chartClock0Val G) j hj α)
            (Metric.ball x₀ (ρ * Real.exp (-(c * t)))) ∧
          ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
            ‖paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_outerFringeKernel hmodel X G word sign n' π
                (largePrefactorUnit hmodel X G r₀ π uExp vExp) Prod.fst p)
              (chartClock0Val G) j hj α x‖ ≤ K * Real.exp (C * t) := by
  classical
  have hjl := hjmin.trans (Nat.min_le_left _ _)
  have hjr := hjmin.trans (Nat.min_le_right _ _)
  have hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
    by_cases hsl : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) <
        (primaryLead (G.primary r₀)).val
    · exact hjr.trans_eq ((inner_retirement_order_local hmodel G hc).2.2.2.2 hsl)
    · exact hjl.trans (not_lt.mp hsl)
  obtain ⟨L, hL, hmotion⟩ := chartClock0Val_lipschitz_retained X G j (by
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
    additivePrefix_outerFringeExtract_bound hmodel X G word sign n' π hπ j hj α hjs
      (fun r0 h => by rw [hc] at h; cases h; exact hjr)
      (largePrefactorUnit hmodel X G r₀ π uExp vExp) Prod.fst (chartClock0Val G)
      M L (1 / 4) hM hL (by norm_num) hUan hMbd (fun _ _ _ => analyticAt_fst)
      (fun x hx => analyticAt_chartClock0Val G (additiveGeomOrdDomain_subset_target X G hx).1.1)
      (fun _ => rfl) hmotion
  refine ⟨ρ, c, K, C, hρ, hc', hK, hC, ?_⟩
  intro x₀ hx hord t ht hscales hre p hp
  have hx' := hx
  unfold additivePrefixDomain at hx'
  rw [hc] at hx'
  dsimp only at hx'
  rw [ite_eq_left hjmin] at hx'
  have hqnorm : 1 < ‖chartClock0Val G x₀‖ :=
    (X.threshold_large.trans hx'.2.1.1).trans_le (Complex.re_le_norm _)
  have houter : 0 ≤ (outerLeadLog hmodel G x₀).re := by
    have he : Real.exp 0 < Real.exp (outerLeadLog hmodel G x₀).re := by
      rw [Real.exp_zero]
      linarith [hx'.2.2.2.1]
    exact (Real.exp_lt_exp.mp he).le
  exact hextract t ht x₀ hx'.1 hord hscales hre houter hx'.2.2.2.1
    (closedBall_quarter_subset_innerRoom X sign hx'.2.2.1) hx'.2.2.2.2 p hp

/-- Before the inner leading node retires, the primary-clock prefix value on an outer-bin band has
independent jets of logarithmic size affine in a common bound `t` of the retained scales, at every
point of the prefix domain whose ordinary part lies in the prefix ball.
Source: `06-additive.tex:1209–1300,1436–1450,1534–1550`; `07-regular.tex:459–477,528–557`. -/
theorem additivePrefix_primaryOuterWeightedScaleBound_free (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j) (hj0 : 0 < j)
    (hjmin : j ≤ min (primaryLead (G.primary r₀)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r₀))))) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (complexIndependentJet w
            (additivePrefixValue hmodel X G word sign j hj α) x₀) ≤ A + B * t := by
  classical
  let n' := additiveCharge hmodel G α
  let I := Σ π : {π // π ∈ X.prefactors word sign n'},
    (Fin π.val.2.2.1 → Option (Fin m)) × (Fin π.val.2.2.2 → Option (Fin m))
  let ν (e : I) := largePrefactorShift hmodel X G r₀ n' e.1.val e.2.1 e.2.2
  let α' (e : I) := α - restrictSpacePrefix j hj (ν e)
  let f (e : I) := largePrefactorOrd hmodel X G r₀ n' e.1.val e.2.1 e.2.2
  let pref (e : I) (x : ComplexSpace (n + k)) :=
    flagShiftFrom (additiveChartExtension G) j (ν e) x * f e (complexOrdinaryPart x)
  let term (e : I) (p : ℤ) := paramExtract (additiveGeomPresentation hmodel X G)
    (additivePrefix_outerFringeKernel hmodel X G word sign n' e.1.val
      (largePrefactorUnit hmodel X G r₀ e.1.val
        (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)) Prod.fst p)
      (chartClock0Val G) j hj (α' e)
  choose ρ₀ c₀ K₀ C₀ hρ₀ hc₀ hK₀ hC₀ hcoeff using fun e : I =>
    additivePrefix_primaryOuterExtract_free hmodel X G word r₀ hc sign j hj (α' e) hjmin
      n' e.1.val e.1.property (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
  choose ρ₁ c₁ K₁ C₁ hρ₁ hc₁ hK₁ hC₁ hpre using fun e : I =>
    shiftedOrdinary_exists_analytic_ball_bound hmodel X G j (ν e) (f e)
      (analyticOnNhd_largePrefactorOrd hmodel X G r₀ n' e.1.val e.2.1 e.2.2)
  obtain ⟨A, B, hA, hB, hbin⟩ :=
    binWindow_finite_product_logPlusNorm_bound N ρ₀ ρ₁ K₀ K₁ c₀ c₁ C₀ C₁
      hρ₀ hρ₁ hK₀ hK₁ hc₀ hc₁ hC₀ hC₁
  let L : ComplexSpace (n + k) → ℂ := fun x => (16 : ℂ) * outerLeadLog hmodel G x
  have hLre (x : ComplexSpace (n + k)) : (L x).re = 16 * (outerLeadLog hmodel G x).re := by
    simp [L, Complex.mul_re]
  have hfun : additivePrefixValue hmodel X G word sign j hj α =
      fun x => ∑ᶠ p : ℤ, (binBump ((L x).re - p) : ℂ) *
        ∑ e : I, pref e x * term e p x := by
    funext x
    simp only [additivePrefixValue, hc, ite_eq_left hjmin, hLre]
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
  refine ⟨A, B, hA, hB, ?_⟩
  intro x₀ hx hord t ht hscales hre w hw
  rw [hfun]
  apply hbin (n + k) L pref term x₀ t ht ?_ w hw
  intro e
  have hF := hcoeff e x₀ hx hord t ht hscales hre
  have hP := hpre e x₀ hord t ht hscales hre
  let p₀ : ℤ := ⌊16 * (outerLeadLog hmodel G x₀).re⌋
  have hp₀ : p₀ ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by
    simp only [Finset.mem_Icc]; omega
  have hF₀ := hF p₀ hp₀
  refine ⟨?_, ?_, hP.1, hP.2, ?_⟩
  · intro x hxball
    exact analyticAt_const.mul (hF₀.1 x hxball)
  · intro x hxball
    calc
      ‖L x - L x₀‖ = 16 * ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ := by
        dsimp [L]
        rw [← mul_sub, norm_mul]
        norm_num
      _ ≤ 16 * (1 / 64) :=
        mul_le_mul_of_nonneg_left (hF₀.2.1 x hxball) (by norm_num)
      _ ≤ 1 := by norm_num
  · intro p hp
    have hp' : p ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by
      simpa only [hLre] using hp
    have hFp := hF p hp'
    exact ⟨hFp.2.2.1, hFp.2.2.2⟩

end Hilbert16.AdditiveA
