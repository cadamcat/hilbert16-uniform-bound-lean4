import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ShiftedOrdinaryAnalyticGrowth
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.DoubleFormalExtractDifference
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.FiniteDoubleBinDefect
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # Defects of the prefix values on the double-bin bands -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The independent defects of the prefix values on the double-bin bands (`l < j ≤ s`) are
exponentially small in the outer clock plus exponentially small in the inner clock, up to a factor
exponential in the scale bound. Source: `06-additive.tex:1436–1460,1519–1550`. -/
theorem additivePrefix_doubleDefectBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjl : (primaryLead (G.primary r₀)).val < j)
    (hjsQ : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hcap : ∀ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
      (X.formal_bound word sign (additiveCharge hmodel G α) π).choose *
        propOuter X G word sign (additiveCharge hmodel G α) ≤ 1 / 8) (N : ℕ) :
    ∃ A B cd : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < cd ∧
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        1 ≤ (outerLeadLog hmodel G x₀).re → 1 ≤ (innerLeadLog G r₀ x₀).re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ∀ c : Fin (n + k),
          ‖complexIndependentJet ((c, true) :: w) (additivePrefixValue hmodel X G word sign j hj α) x₀ -
            Complex.I * complexIndependentJet ((c, false) :: w) (additivePrefixValue hmodel X G word sign j hj α) x₀‖ ≤
            A * Real.exp (B * t) * (Real.exp (-(cd * Real.exp (outerLeadLog hmodel G x₀).re)) +
              Real.exp (-(cd * Real.exp (innerLeadLog G r₀ x₀).re))) := by
  classical
  let n' := additiveCharge hmodel G α
  let P := additiveGeomPresentation hmodel X G
  let I := Σ π : {π // π ∈ X.prefactors word sign n'},
    (Fin π.val.2.2.1 → Option (Fin m)) × (Fin π.val.2.2.2 → Option (Fin m))
  let ν (e : I) := largePrefactorShift hmodel X G r₀ n' e.1.val e.2.1 e.2.2
  let α' (e : I) := α - restrictSpacePrefix j hj (ν e)
  let f (e : I) := largePrefactorOrd hmodel X G r₀ n' e.1.val e.2.1 e.2.2
  let pref (e : I) (x : ComplexSpace (n + k)) :=
    flagShiftFrom (additiveChartExtension G) j (ν e) x * f e (complexOrdinaryPart x)
  let term (e : I) (p q : ℤ) := paramExtract P
    (additivePrefix_doubleFormalKernel hmodel X G word sign n' e.1.val r₀
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q)
    (fun _ => 0) j hj (α' e)
  have hfun : additivePrefixValue hmodel X G word sign j hj α =
      fun x => ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ᶠ q : ℤ, (binBump (16 * (innerLeadLog G r₀ x).re - q) : ℂ) *
          ∑ e : I, pref e x * term e p q x := by
    funext x
    have hfirst : ¬ j ≤ min (primaryLead (G.primary r₀)).val
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r₀)))) := by omega
    have hdouble : (primaryLead (G.primary r₀)).val < j ∧
        j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := ⟨hjl, hjsQ⟩
    simp only [additivePrefixValue, hc, if_neg hfirst, if_pos hdouble]
    apply finsum_congr
    intro p
    congr 1
    apply finsum_congr
    intro q
    congr 1
    symm
    dsimp only [I, pref, term, ν, α', f, P, n', additivePrefix_doubleFormalKernel]
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    symm
    exact Finset.sum_subtype (X.prefactors word sign (additiveCharge hmodel G α))
      (fun _ => Iff.rfl) _
  have hjsq : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r₀))) :=
    hjsQ.trans (inner_retirement_order_local hmodel G hc).2.2.1
  choose ρ₀ c₀ K₀ C₀ hρ₀ hc₀ hK₀ hC₀ hcoeff using fun e : I =>
    additivePrefix_doubleFormalExtract_bound hmodel X G word r₀ hc sign j hj (α' e)
      hjsQ hjsq n' e.1.val e.1.property (hcap e.1.val e.1.property)
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
  choose ρ₂ c₂ K₂ C₂ cd₂ hρ₂ hc₂ hK₂ hC₂ hcd₂ hsub using fun e : I =>
    additivePrefix_doubleFormalExtract_sub_bound hmodel X G word r₀ hc sign j hj (α' e)
      hjsQ hjsq n' e.1.val e.1.property (hcap e.1.val e.1.property)
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
  choose ρ₁ c₁ K₁ C₁ hρ₁ hc₁ hK₁ hC₁ hpre using fun e : I =>
    shiftedOrdinary_exists_analytic_ball_bound hmodel X G j (ν e) (f e)
      (analyticOnNhd_largePrefactorOrd hmodel X G r₀ n' e.1.val e.2.1 e.2.2)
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
    binWindow_finite_product_double_defect_bound N (fun e => min (ρ₀ e) (ρ₂ e)) ρ₁ K₂ K₁
      (fun e => max (c₀ e) (c₂ e)) c₁ C₂ C₁
      (fun e => lt_min (hρ₀ e) (hρ₂ e)) hρ₁ hK₂ (fun e => le_trans zero_le_one (hK₁ e))
      (fun e => le_trans (hc₀ e) (le_max_left _ _)) hc₁ hC₂ hC₁
  refine ⟨A, B, cd, hA, hB, hcd, ?_⟩
  intro x₀ hx hord t ht hscales hre hLQ1 hLq1 w hw c
  rw [hfun]
  refine hbin (n + k) (outerLeadLog hmodel G) (innerLeadLog G r₀) pref term x₀ t _ _ ht
    (Real.exp_pos _).le (Real.exp_pos _).le ?_ w hw c
  intro e
  have hxe := additivePrefixDomain_subset_extractDomain hmodel X G sign j hx
  set pQ : ℤ := ⌊16 * (outerLeadLog hmodel G x₀).re⌋
  set pq : ℤ := ⌊16 * (innerLeadLog G r₀ x₀).re⌋
  have hpQ : pQ ∈ Finset.Icc (pQ - 1) (pQ + 2) := by simp only [Finset.mem_Icc]; omega
  have hpq : pq ∈ Finset.Icc (pq - 1) (pq + 2) := by simp only [Finset.mem_Icc]; omega
  have hP := hpre e x₀ hord t ht hscales hre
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
  have hF₀ := hcoeff e x₀ hxe hord t ht hscales hre pQ hpQ pq hpq
  refine ⟨hF₀.1.mono hsub₀, hF₀.2.1.mono hsub₀, fun y hy => hF₀.2.2.1 y (hsub₀ hy),
    fun y hy => hF₀.2.2.2.1 y (hsub₀ hy), hP.1, hP.2, ?_⟩
  intro p hp p' hp'
  have hFp := hcoeff e x₀ hxe hord t ht hscales hre p hp p' hp'
  have hDp := hsub e x₀ hxe hord t ht hscales hre hLQ1 hLq1 p hp p' hp'
  have hle : ∀ L : ℝ, Real.exp (-(cd₂ e * Real.exp L)) ≤ Real.exp (-(cd * Real.exp L)) := by
    intro L
    apply Real.exp_le_exp.mpr
    have := hcd_le e
    have hpos := Real.exp_pos L
    nlinarith
  refine ⟨hFp.2.2.2.2.1.mono hsub₀, fun y hy => ?_, fun y hy => ?_⟩
  · refine ((hDp y (hsub₂ hy)).1).trans ?_
    exact mul_le_mul_of_nonneg_left (hle _) (mul_nonneg (hK₂ e) (Real.exp_pos _).le)
  · refine ((hDp y (hsub₂ hy)).2).trans ?_
    exact mul_le_mul_of_nonneg_left (hle _) (mul_nonneg (hK₂ e) (Real.exp_pos _).le)

end Hilbert16.AdditiveA
