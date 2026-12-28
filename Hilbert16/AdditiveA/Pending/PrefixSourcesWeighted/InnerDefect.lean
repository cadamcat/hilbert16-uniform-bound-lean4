import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ShiftedOrdinaryAnalyticGrowth
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.FiniteBinDefect
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.InnerFormalExtractDifference
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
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
/-! # Defects of the prefix values on the inner-bin bands after the outer retirement -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The independent defects of the prefix values on the inner-bin bands after the outer clock retires
(`l < j`, `s < j ≤ σ(l)`) are exponentially small in the inner clock, up to a factor exponential in the
scale bound. Source: `06-additive.tex:1436–1460,1519–1550`. -/
theorem additivePrefix_innerDefectBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjl : (primaryLead (G.primary r₀)).val < j)
    (hret : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hjs : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r₀)))) (N : ℕ) :
    ∃ A B cd : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < cd ∧
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        1 ≤ (innerLeadLog G r₀ x₀).re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ∀ c : Fin (n + k),
          ‖complexIndependentJet ((c, true) :: w) (additivePrefixValue hmodel X G word sign j hj α) x₀ -
            Complex.I * complexIndependentJet ((c, false) :: w) (additivePrefixValue hmodel X G word sign j hj α) x₀‖ ≤
            A * Real.exp (B * t) * Real.exp (-(cd * Real.exp (innerLeadLog G r₀ x₀).re)) := by
  classical
  let n' := additiveCharge hmodel G α
  let P := additiveGeomPresentation hmodel X G
  let I := Σ π : {π // π ∈ X.prefactors word sign n'},
    (Fin π.val.2.2.1 → Option (Fin m)) × (Fin π.val.2.2.2 → Option (Fin m))
  let ν (e : I) := largePrefactorShift hmodel X G r₀ n' e.1.val e.2.1 e.2.2
  let α' (e : I) := α - restrictSpacePrefix j hj (ν e)
  let outerDegree (e : I) := matchesBoundAux P j hj (α' e) j + 1
  let f (e : I) := largePrefactorOrd hmodel X G r₀ n' e.1.val e.2.1 e.2.2
  let pref (e : I) (x : ComplexSpace (n + k)) :=
    flagShiftFrom (additiveChartExtension G) j (ν e) x * f e (complexOrdinaryPart x)
  let term (e : I) (p : ℤ) := paramExtract P
    (additivePrefix_innerFormalKernel hmodel X G word sign n' e.1.val r₀
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (outerDegree e) p)
      (fun _ => 0) j hj (α' e)
  choose ρ₀ c₀ K₀ C₀ hρ₀ hc₀ hK₀ hC₀ hcoeff using fun e : I =>
    additivePrefix_innerFormalExtract_bound hmodel X G word r₀ hc sign j hj (α' e) hret hjs
      n' e.1.val e.1.property (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (outerDegree e)
  choose ρ₂ c₂ K₂ C₂ cd₂ hρ₂ hc₂ hK₂ hC₂ hcd₂ hsub using fun e : I =>
    additivePrefix_innerFormalExtract_sub_bound hmodel X G word r₀ hc sign j hj (α' e) hret hjs
      n' e.1.val e.1.property (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (outerDegree e)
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
    binWindow_finite_product_defect_bound N (fun e => min (ρ₀ e) (ρ₂ e)) ρ₁ K₂ K₁
      (fun e => max (c₀ e) (c₂ e)) c₁ C₂ C₁
      (fun e => lt_min (hρ₀ e) (hρ₂ e)) hρ₁ hK₂ (fun e => le_trans zero_le_one (hK₁ e))
      (fun e => le_trans (hc₀ e) (le_max_left _ _)) hc₁ hC₂ hC₁
  have hfun : additivePrefixValue hmodel X G word sign j hj α =
      fun x => ∑ᶠ p : ℤ, (binBump (16 * (innerLeadLog G r₀ x).re - p) : ℂ) *
        ∑ e : I, pref e x * term e p x := by
    funext x
    have hfirst : ¬ j ≤ min (primaryLead (G.primary r₀)).val
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r₀)))) := by omega
    have hdouble : ¬ ((primaryLead (G.primary r₀)).val < j ∧
        j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) := by omega
    have hbefore : ¬ j ≤ (primaryLead (G.primary r₀)).val := by omega
    simp only [additivePrefixValue, hc, if_neg hfirst, if_neg hdouble,
      if_neg hbefore, if_pos hjs]
    apply finsum_congr
    intro p
    congr 1
    symm
    dsimp only [I, pref, term, ν, α', f, n', P, outerDegree,
      additivePrefix_innerFormalKernel]
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    symm
    exact Finset.sum_subtype (X.prefactors word sign (additiveCharge hmodel G α))
      (fun _ => Iff.rfl) _
  refine ⟨A, B, cd, hA, hB, hcd, ?_⟩
  intro x₀ hx hord t ht hscales hre hL1 w hw c
  rw [hfun]
  refine hbin (n + k) (innerLeadLog G r₀) pref term x₀ t _ ht
    (Real.exp_pos _).le ?_ w hw c
  intro e
  have hxe := additivePrefixDomain_subset_extractDomain hmodel X G sign j hx
  have hF := hcoeff e x₀ hxe hord t ht hscales hre
  have hD := hsub e x₀ hxe hord t ht hscales hre hL1
  have hP := hpre e x₀ hord t ht hscales hre
  set p₀ : ℤ := ⌊16 * (innerLeadLog G r₀ x₀).re⌋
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
  have hpos := Real.exp_pos (innerLeadLog G r₀ x₀).re
  nlinarith

end Hilbert16.AdditiveA
