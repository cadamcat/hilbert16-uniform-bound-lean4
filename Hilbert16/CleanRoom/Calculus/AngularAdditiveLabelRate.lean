import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.PlanInputOrdinaryRoom
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.DoubleDefect
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.InnerDefect
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.OrdinaryOuterDefect
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.WeightedDefectLabel
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAdditivePrimaryOuterRate
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # The prescribed cutoff rate of an additive label

The outer, inner and double weighted bands use the formal rates of
their bin extractions. Converting the clock cost to a sum over cutoff
nodes uses the least positive leading clock coefficient.
Source: 06-additive.tex:1436–1460,1519–1550; 04-calculus.tex:42–77.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Fix the positive cutoff exponent of a finite label before the test family. -/
theorem additivePrefix_weightedDefect_label_atRate (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hlead : (additiveOuterLeadNode hmodel G).val < j.val)
    (hweighted : additiveWeightedBand hmodel G j.val) (N : ℕ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (R' : PacketRequest m n k b) {ι : Type}
      (T : ControlledPacketTests F b
        (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι),
      (∀ i, ChartTestRooms (additiveChartExtension G) (T.test i)) →
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), z ∈ ((T.test i).geometry.room sign j).domain →
        H.Ready (T.test i).path z.re →
        (T.test i).input z ∈ additivePrefixDomain hmodel X G sign j.val →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l → ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l → |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) →
        (∀ r ∈ cutoffNodes F j, Real.exp 1 ≤ additiveClockCoeffMin hmodel G * ‖flagScales (additiveChartExtension G) ((T.test i).input z) r‖) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ∀ c : Fin (n + k),
          ‖complexIndependentJet ((c, true) :: w) (additivePrefixValue hmodel X G word sign j.val j.isLt.le α) ((T.test i).input z) -
            Complex.I * complexIndependentJet ((c, false) :: w) (additivePrefixValue hmodel X G word sign j.val j.isLt.le α) ((T.test i).input z)‖ ≤
            A * Real.exp (B * t) * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ * ‖flagScales (additiveChartExtension G) ((T.test i).input z) r‖)) := by
  classical
  set cmin := additiveClockCoeffMin hmodel G with hcmin
  have hcmin0 : 0 < cmin := additiveClockCoeffMin_pos hmodel G
  set i₀ := additiveOuterLeadNode hmodel G with hi₀
  have hconv {R' : PacketRequest m n k b} {ι : Type}
      (T : ControlledPacketTests F b
        (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι) :
      ∀ (i : ι) (z : ℂ) (cd A' : ℝ) (r : Fin m) (hr : r ∈ cutoffNodes F j), 0 ≤ cd →
      A' ≥ cmin → 0 ≤ ‖flagScales (additiveChartExtension G) ((T.test i).input z) r‖ →
      Real.exp (-(cd * (A' * ‖flagScales (additiveChartExtension G) ((T.test i).input z) r‖))) ≤
        ∑ r' ∈ cutoffNodes F j, Real.exp (-((cd * cmin) * ‖flagScales (additiveChartExtension G) ((T.test i).input z) r'‖)) := by
    intro i z cd A' r hr hcd hA' hS
    refine le_trans ?_ (Finset.single_le_sum (f := fun r' => Real.exp (-((cd * cmin) * ‖flagScales (additiveChartExtension G) ((T.test i).input z) r'‖)))
      (fun _ _ => (Real.exp_pos _).le) hr)
    apply Real.exp_le_exp.mpr
    have : cd * cmin * ‖flagScales (additiveChartExtension G) ((T.test i).input z) r‖ ≤ cd * (A' * ‖flagScales (additiveChartExtension G) ((T.test i).input z) r‖) := by
      have := mul_le_mul_of_nonneg_right hA' hS
      nlinarith
    linarith
  have hreL : ∀ (L : ℝ) (A' : ℝ) (Sv : ℝ), Real.exp L = A' * Sv → cmin ≤ A' → 0 ≤ Sv →
      Real.exp 1 ≤ cmin * Sv → 1 ≤ L := by
    intro L A' Sv hL hA' hSv hbig
    have : Real.exp 1 ≤ Real.exp L := by
      rw [hL]; exact hbig.trans (mul_le_mul_of_nonneg_right hA' hSv)
    exact Real.exp_le_exp.mp this
  cases hc : G.clockExpression 0 with
  | ordinary v₀ =>
      have hjs : j.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
        simpa only [additiveWeightedBand, hc] using hweighted
      have hi₀mem : i₀ ∈ cutoffNodes F j :=
        primaryLead_mem_cutoffNodes _ (Fin.lt_def.mpr hlead) hjs
      obtain ⟨A, B, cd, hA, hB, hcd, hbound⟩ := additivePrefix_ordinaryOuterDefectBound
        hmodel X G word hc sign j.val j.isLt.le α hjs N
      refine ⟨cd * cmin, mul_pos hcd hcmin0, ?_⟩
      intro R' ι T hrooms
      refine ⟨A, B, hA, hB, ⟨[]⟩, fun e he => by simp at he, ?_⟩
      intro i z hz _ hx t ht hscales hre hbig w hw c
      have hL1 := hreL _ _ _ (exp_re_outerLeadLog hmodel G ((T.test i).input z))
        (additiveClockCoeffMin_le_outer hmodel G) (norm_nonneg _) (hbig i₀ hi₀mem)
      refine (hbound ((T.test i).input z) hx
        (additivePrefix_plan_input_ordinaryBall hmodel X G word R' _ (PacketRequest.refines_refl _)
          (T.test i) sign j z hz)
        t ht (fun l hl => hscales l (Fin.le_def.mpr hl))
          (fun l hl => hre l (Fin.le_def.mpr hl)) hL1 w hw c).trans ?_
      rw [exp_re_outerLeadLog]
      exact mul_le_mul_of_nonneg_left (hconv T i z cd _ i₀ hi₀mem hcd.le
        (additiveClockCoeffMin_le_outer hmodel G) (norm_nonneg _))
        (mul_nonneg hA (Real.exp_pos _).le)
  | primary r₀ =>
      set l₀ := primaryLead (G.primary r₀) with hl₀
      have hord := inner_retirement_order_local hmodel G hc
      by_cases hjmin : j.val ≤ min (primaryLead (G.primary r₀)).val
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r₀))))
      · have hjl := hjmin.trans (Nat.min_le_left _ _)
        have hjr := hjmin.trans (Nat.min_le_right _ _)
        have hjs : j.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
          by_cases hsl : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) <
              (primaryLead (G.primary r₀)).val
          · exact hjr.trans_eq (hord.2.2.2.2 hsl)
          · exact hjl.trans (not_lt.mp hsl)
        have hi₀mem : i₀ ∈ cutoffNodes F j :=
          primaryLead_mem_cutoffNodes _ (Fin.lt_def.mpr hlead) hjs
        obtain ⟨cd, hcd, read⟩ :=
          additivePrefix_primaryOuterDefectBound_atRate hmodel X G word r₀ hc sign j α (by omega) hjmin N
        refine ⟨cd * cmin, mul_pos hcd hcmin0, ?_⟩
        intro R' ι T hrooms
        obtain ⟨A, B, hA, hB, H, hH, hbound⟩ :=
          read R' _ (PacketRequest.refines_refl _) T hrooms
        refine ⟨A, B, hA, hB, H, hH, ?_⟩
        intro i z hz hr hx t ht hscales hre hbig w hw c
        have hL1 := hreL _ _ _ (exp_re_outerLeadLog hmodel G ((T.test i).input z))
          (additiveClockCoeffMin_le_outer hmodel G) (norm_nonneg _) (hbig i₀ hi₀mem)
        refine (hbound i z hz hr hx t ht hscales hre hL1 w hw c).trans ?_
        rw [exp_re_outerLeadLog]
        exact mul_le_mul_of_nonneg_left (hconv T i z cd _ i₀ hi₀mem hcd.le
          (additiveClockCoeffMin_le_outer hmodel G) (norm_nonneg _))
          (mul_nonneg hA (Real.exp_pos _).le)
      · have hcases : j.val ≤ min (primaryLead (G.primary r₀)).val
            (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
              F.coefficient (primaryLead (G.primary r₀)))) ∨
            ((primaryLead (G.primary r₀)).val < j.val ∧
              j.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) ∨
            ((primaryLead (G.primary r₀)).val < j.val ∧
              flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j.val ∧
              j.val ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r₀)))) := by
          simpa only [additiveWeightedBand, hc] using hweighted
        rcases hcases with hfirst | hdouble | ⟨hjl, hret, hjs⟩
        · exact (hjmin hfirst).elim
        · have hcap : ∀ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
              (X.formal_bound word sign (additiveCharge hmodel G α) π).choose *
                propOuter X G word sign (additiveCharge hmodel G α) ≤ 1 / 8 := by
            intro π hπ
            let G₀ := (X.formal_bound word sign (additiveCharge hmodel G α) π).choose
            have hG₀pos : 0 < G₀ :=
              (X.formal_bound word sign (additiveCharge hmodel G α) π).choose_spec.1
            have hprop_le : propOuter X G word sign (additiveCharge hmodel G α) ≤
                1 / (8 * max 1 G₀) := by
              unfold propOuter
              dsimp only
              refine (min_le_right _ _).trans ?_
              have hmem : 1 / (8 * max 1 G₀) ∈
                  (X.prefactors word sign (additiveCharge hmodel G α)).image
                    (fun π => 1 / (8 * max 1
                      (X.formal_bound word sign (additiveCharge hmodel G α) π).choose)) :=
                Finset.mem_image_of_mem _ hπ
              exact (Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)
            have hMpos : 0 < max 1 G₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
            have hM : G₀ ≤ max 1 G₀ := le_max_right _ _
            calc
              G₀ * propOuter X G word sign (additiveCharge hmodel G α) ≤
                  G₀ * (1 / (8 * max 1 G₀)) :=
                mul_le_mul_of_nonneg_left hprop_le hG₀pos.le
              _ ≤ 1 / 8 := by
                rw [mul_one_div, div_le_iff₀ (mul_pos (by norm_num) hMpos)]
                linarith
          have hi₀mem : i₀ ∈ cutoffNodes F j :=
            primaryLead_mem_cutoffNodes _ (Fin.lt_def.mpr hlead) hdouble.2
          have hl₀mem : l₀ ∈ cutoffNodes F j :=
            primaryLead_mem_cutoffNodes _ (Fin.lt_def.mpr hdouble.1) (hdouble.2.trans hord.2.2.1)
          obtain ⟨A, B, cd, hA, hB, hcd, hbound⟩ := additivePrefix_doubleDefectBound
            hmodel X G word r₀ hc sign j.val j.isLt.le α hdouble.1 hdouble.2 hcap N
          refine ⟨cd * cmin, mul_pos hcd hcmin0, ?_⟩
          intro R' ι T hrooms
          refine ⟨A, B, hA, hB, ⟨[]⟩, fun e he => by simp at he, ?_⟩
          intro i z hz _ hx t ht hscales hre hbig w hw c
          have hL1 := hreL _ _ _ (exp_re_outerLeadLog hmodel G ((T.test i).input z))
            (additiveClockCoeffMin_le_outer hmodel G) (norm_nonneg _) (hbig i₀ hi₀mem)
          have hLq1 := hreL _ _ _ (exp_re_innerLeadLog G r₀ ((T.test i).input z))
            (additiveClockCoeffMin_le_inner hmodel G hc) (norm_nonneg _) (hbig l₀ hl₀mem)
          refine (hbound ((T.test i).input z) hx
            (additivePrefix_plan_input_ordinaryBall hmodel X G word R' _
              (PacketRequest.refines_refl _) (T.test i) sign j z hz)
            t ht (fun l hl => hscales l (Fin.le_def.mpr hl))
              (fun l hl => hre l (Fin.le_def.mpr hl)) hL1 hLq1 w hw c).trans ?_
          rw [exp_re_outerLeadLog, exp_re_innerLeadLog]
          have h1 := hconv T i z cd _ i₀ hi₀mem hcd.le (additiveClockCoeffMin_le_outer hmodel G)
            (norm_nonneg _)
          have h2 := hconv T i z cd _ l₀ hl₀mem hcd.le (additiveClockCoeffMin_le_inner hmodel G hc)
            (norm_nonneg _)
          have hdisj : i₀ ≠ l₀ := ne_of_lt hord.1
          have hpair : Real.exp (-(cd * (additiveOuterLeadCoeff hmodel G * ‖flagScales (additiveChartExtension G) ((T.test i).input z) i₀‖))) +
              Real.exp (-(cd * ((G.primary r₀).coefficient (primaryLead (G.primary r₀)) * ‖flagScales (additiveChartExtension G) ((T.test i).input z) l₀‖))) ≤
              ∑ r' ∈ cutoffNodes F j, Real.exp (-((cd * cmin) * ‖flagScales (additiveChartExtension G) ((T.test i).input z) r'‖)) := by
            have hsub : ({i₀, l₀} : Finset (Fin m)) ⊆ cutoffNodes F j := by
              intro r hr
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl
              · exact hi₀mem
              · exact hl₀mem
            refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => (Real.exp_pos _).le))
            rw [Finset.sum_pair hdisj]
            apply add_le_add
            · apply Real.exp_le_exp.mpr
              have := mul_le_mul_of_nonneg_right (additiveClockCoeffMin_le_outer hmodel G)
                (norm_nonneg (flagScales (additiveChartExtension G) ((T.test i).input z) i₀))
              nlinarith
            · apply Real.exp_le_exp.mpr
              have := mul_le_mul_of_nonneg_right (additiveClockCoeffMin_le_inner hmodel G hc)
                (norm_nonneg (flagScales (additiveChartExtension G) ((T.test i).input z) l₀))
              nlinarith
          exact mul_le_mul_of_nonneg_left hpair (mul_nonneg hA (Real.exp_pos _).le)
        · have hl₀mem : l₀ ∈ cutoffNodes F j :=
            primaryLead_mem_cutoffNodes _ (Fin.lt_def.mpr hjl) hjs
          obtain ⟨A, B, cd, hA, hB, hcd, hbound⟩ := additivePrefix_innerDefectBound
            hmodel X G word r₀ hc sign j.val j.isLt.le α hjl hret hjs N
          refine ⟨cd * cmin, mul_pos hcd hcmin0, ?_⟩
          intro R' ι T hrooms
          refine ⟨A, B, hA, hB, ⟨[]⟩, fun e he => by simp at he, ?_⟩
          intro i z hz _ hx t ht hscales hre hbig w hw c
          have hLq1 := hreL _ _ _ (exp_re_innerLeadLog G r₀ ((T.test i).input z))
            (additiveClockCoeffMin_le_inner hmodel G hc) (norm_nonneg _) (hbig l₀ hl₀mem)
          refine (hbound ((T.test i).input z) hx
            (additivePrefix_plan_input_ordinaryBall hmodel X G word R' _
              (PacketRequest.refines_refl _) (T.test i) sign j z hz)
            t ht (fun l hl => hscales l (Fin.le_def.mpr hl))
              (fun l hl => hre l (Fin.le_def.mpr hl)) hLq1 w hw c).trans ?_
          rw [exp_re_innerLeadLog]
          exact mul_le_mul_of_nonneg_left (hconv T i z cd _ l₀ hl₀mem hcd.le
            (additiveClockCoeffMin_le_inner hmodel G hc) (norm_nonneg _))
            (mul_nonneg hA (Real.exp_pos _).le)

#print axioms additivePrefix_weightedDefect_label_atRate

end Hilbert16.AdditiveA
