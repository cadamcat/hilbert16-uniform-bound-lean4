import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffCostLarge
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.DefectIndependent
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.WeightedDefectLabel
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAdditiveLabelRate
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.Retest.PrefixSupport
/-! # The common prescribed rate of independent additive defects

Choose the formal rates of the finite labels before the family.
The combined prefactor and far threshold use the member estimates
on the selected chart.
Source: 06-additive.tex:1436–1460,1519–1550; 04-calculus.tex:42–77.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

open private weightedJet_eq ready_re_ge'
  from Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.DefectIndependent

/-- Fixed labels and a bound on the derivative order supply a common exponent. -/
theorem additivePrefix_weightedDefect_independent_atRate (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (labels : Finset (Bool × PacketLabel m)) (N : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (R' : PacketRequest m n k b),
      requestedMainLabels (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ⊆ labels →
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives.sup List.length ≤ N →
      ∀ {ι : Type} (T : ControlledPacketTests F b
        (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
      (seed E' : ∀ i, PacketEvaluation
        ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G)) (T.test i)),
      (∀ i, ChartTestRooms (additiveChartExtension G) (T.test i)) →
      (∀ i, ChartReevaluation
        (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
        (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i)) →
      ∃ B : ℝ, 0 ≤ B ∧ EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α →
        additiveWeightedBand hmodel G j.val →
        ∀ w ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
        ∀ (c : Fin (n + k)) z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w (.independent c) z‖ ≤
            K * Real.exp (B * chartScaleMass (additiveChartExtension G) ((T.test i).input z) j.val) *
              ∑ r ∈ cutoffNodes F j, Real.exp (-(c₀ *
                Real.exp (((T.test i).geometry.determination sign j).logarithm r z).re)) := by
  classical
  let localRate (sign : Bool) (j : Fin m) (α : Space j.val) : ℝ :=
    if h : (additiveOuterLeadNode hmodel G).val < j.val ∧ additiveWeightedBand hmodel G j.val
    then (additivePrefix_weightedDefect_label_atRate hmodel X G word sign j α h.1 h.2 N).choose else 1
  let rateFor (L : Bool × PacketLabel m) : ℝ :=
    if h : L.2.1.val < m then localRate L.1 ⟨L.2.1.val, h⟩ L.2.2 else 1
  have hLocal (sign : Bool) (j : Fin m) (α : Space j.val) : 0 < localRate sign j α := by
    unfold localRate
    split_ifs with h
    · exact (additivePrefix_weightedDefect_label_atRate hmodel X G word sign j α h.1 h.2 N).choose_spec.1
    · exact one_pos
  have hRate (L : Bool × PacketLabel m) : 0 < rateFor L := by
    unfold rateFor
    split_ifs
    · exact hLocal _ _ _
    · exact one_pos
  let invSum : ℝ := ∑ L ∈ labels, 1 / rateFor L
  have hInv : 0 ≤ invSum := Finset.sum_nonneg fun L _ => (one_div_pos.mpr (hRate L)).le
  let c₀ : ℝ := 1 / (1 + invSum)
  have hc₀ : 0 < c₀ := one_div_pos.mpr (by linarith)
  have c_le (L : Bool × PacketLabel m) (hL : L ∈ labels) : c₀ ≤ rateFor L := by
    have h1 : 1 / rateFor L ≤ invSum :=
      Finset.single_le_sum (f := fun L => 1 / rateFor L)
        (fun L _ => (one_div_pos.mpr (hRate L)).le) hL
    dsimp only [c₀]
    rw [div_le_iff₀ (by linarith)]
    have hp := hRate L
    have hinv : rateFor L * (1 / rateFor L) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]
  refine ⟨c₀, hc₀, ?_⟩
  intro R' hlabels hN ι T seed E' hrooms hE
  have hm : 0 < m := additiveMap_nodes_pos hmodel G
  let W := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working
  have hside : ∀ i (u : Fin m) (hu : u ∉ Set.range F.freeNode),
      dominanceSideWeight (F.coefficient u)
        ⟨flagFirstIndex (F.coefficient u),
          flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hu).1⟩ ≤
        (T.test i).geometry.sideWeight := by
    intro i u hu
    let Pinit := buildInitialPlan_local
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) R'
    have hwplan : additivePrefixSideWeight hmodel X G word Pinit.working ≤ W.minimumSideWeight :=
      le_max_right _ _
    exact (additivePrefixSideWeight_bounds hmodel X G word Pinit.working
      (hwplan.trans (T.test i).side_weight_guard)).2.2.2.2.1 u hu
  -- the data of every label
  have hdata : ∀ (sign : Bool) (j : Fin m) (α : Space j.val),
      ∃ d : ℝ × ℝ × ℝ × RateThreshold m, (0 ≤ d.1 ∧ 0 ≤ d.2.1 ∧ 0 < d.2.2.1 ∧
        (∀ e ∈ d.2.2.2.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
        ((additiveOuterLeadNode hmodel G).val < j.val → additiveWeightedBand hmodel G j.val →
          ∀ i (z : ℂ), z ∈ ((T.test i).geometry.room sign j).domain →
            d.2.2.2.Ready (T.test i).path z.re →
            (T.test i).input z ∈ additivePrefixDomain hmodel X G sign j.val →
            ∀ t : ℝ, 0 ≤ t →
            (∀ l : Fin m, j ≤ l →
              ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) →
            (∀ l : Fin m, j ≤ l →
              |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) →
            (∀ r ∈ cutoffNodes F j, Real.exp 1 ≤ additiveClockCoeffMin hmodel G *
              ‖flagScales (additiveChartExtension G) ((T.test i).input z) r‖) →
            ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ∀ c : Fin (n + k),
              ‖complexIndependentJet ((c, true) :: w)
                  (additivePrefixValue hmodel X G word sign j.val j.isLt.le α) ((T.test i).input z) -
                Complex.I * complexIndependentJet ((c, false) :: w)
                  (additivePrefixValue hmodel X G word sign j.val j.isLt.le α) ((T.test i).input z)‖ ≤
                d.1 * Real.exp (d.2.1 * t) * ∑ r ∈ cutoffNodes F j,
                  Real.exp (-(d.2.2.1 *
                    ‖flagScales (additiveChartExtension G) ((T.test i).input z) r‖)))) ∧
        d.2.2.1 = localRate sign j α := by
    intro sign j α
    by_cases h : (additiveOuterLeadNode hmodel G).val < j.val ∧ additiveWeightedBand hmodel G j.val
    · let inputRate := additivePrefix_weightedDefect_label_atRate hmodel X G word sign j α h.1 h.2 N
      obtain ⟨A, B, hA, hB, H, hH, hbound⟩ := inputRate.choose_spec.2 R' T hrooms
      refine ⟨(A, B, inputRate.choose, H),
        ⟨hA, hB, inputRate.choose_spec.1, hH, fun _ _ => hbound⟩, ?_⟩
      simp only [localRate, dif_pos h, inputRate]
    · refine ⟨(0, 0, 1, ⟨[]⟩), ⟨le_rfl, le_rfl, one_pos, ?_, ?_⟩, ?_⟩
      · intro e he
        simp at he
      · exact fun h1 h2 => absurd ⟨h1, h2⟩ h
      · simp only [localRate, dif_neg h]
  choose d hData using hdata
  have hd := fun (sign : Bool) (j : Fin m) (α : Space j.val) => (hData sign j α).1
  let dl : (Bool × PacketLabel m) → ℝ × ℝ × ℝ × RateThreshold m := fun L =>
    if h : L.2.1.val < m then d L.1 ⟨L.2.1.val, h⟩ L.2.2 else (0, 0, 1, ⟨[]⟩)
  have hdl : ∀ (sign : Bool) (j : Fin m) (α : Space j.val),
      dl (sign, ⟨j.castSucc, α⟩) = d sign j α := by
    intro sign j α
    simp only [dl, Fin.val_castSucc, dif_pos j.isLt]
  have dlRate (L : Bool × PacketLabel m) : (dl L).2.2.1 = rateFor L := by
    simp only [dl, rateFor]
    split_ifs
    · exact (hData _ _ _).2
    · rfl
  have hdl_A : ∀ L, 0 ≤ (dl L).1 := by
    intro L
    simp only [dl]
    split_ifs with h
    · exact (hd L.1 ⟨L.2.1.val, h⟩ L.2.2).1
    · exact le_rfl
  have hdl_B : ∀ L, 0 ≤ (dl L).2.1 := by
    intro L
    simp only [dl]
    split_ifs with h
    · exact (hd L.1 ⟨L.2.1.val, h⟩ L.2.2).2.1
    · exact le_rfl
  have hdl_H : ∀ L, ∀ e ∈ (dl L).2.2.2.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro L
    simp only [dl]
    split_ifs with h
    · exact (hd L.1 ⟨L.2.1.val, h⟩ L.2.2).2.2.2.1
    · intro e he; simp at he
  set Atot : ℝ := ∑ L ∈ requestedMainLabels W, (dl L).1 with hAtot
  set Btot : ℝ := ∑ L ∈ requestedMainLabels W, (dl L).2.1 with hBtot
  have hc₀le : ∀ L ∈ requestedMainLabels W, c₀ ≤ (dl L).2.2.1 :=
    fun L hL => (dlRate L).symm ▸ c_le L (hlabels hL)
  have hBtot0 : 0 ≤ Btot := Finset.sum_nonneg fun L _ => hdl_B L
  -- the cost lower bound and a time after which the clocks are large
  obtain ⟨ψ, Hc, hHc, hcost⟩ := chart_cutoffCost_large (additiveChartExtension G) T hrooms hside
  have hcmin := additiveClockCoeffMin_pos hmodel G
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, ∀ u ≥ u₀, ψ.value u ≤ additiveClockCoeffMin hmodel G / Real.exp 1 :=
    Filter.eventually_atTop.mp (ψ.tends_zero.eventually (Iic_mem_nhds (by positivity)))
  let last : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨tL, htL, htL1⟩ := T.logarithm_comparisons last
  let eL : RateExpression m × ℝ := (RateExpression.logarithm last, Real.exp u₀)
  refine ⟨Btot, hBtot0, Atot,
    ⟨eL :: (Hc.comparisons ++ (requestedMainLabels W).toList.flatMap (fun L => (dl L).2.2.2.comparisons))⟩,
    ?_, fun K H hK hH => ?_⟩
  · intro e he
    simp only [List.mem_cons, List.mem_append] at he
    rcases he with he | he | he
    · exact ⟨tL, htL, by rw [he, htL1]⟩
    · exact hHc e he
    · obtain ⟨L, _, hL⟩ := List.mem_flatMap.mp he
      exact hdl_H L e hL
  intro i sign j α hα hp hb w hw c z hz admitted hready
  have listed : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ requestedMainLabels W :=
    mem_requestedMainLabels.mpr hα
  have hL' : eL ∈ H.comparisons := hH eL List.mem_cons_self
  have hHc' : ∀ e ∈ Hc.comparisons, e ∈ H.comparisons := fun e he =>
    hH e (List.mem_cons_of_mem _ (List.mem_append_left _ he))
  have hdl' : ∀ e ∈ (d sign j α).2.2.2.comparisons, e ∈ H.comparisons := by
    intro e he
    refine hH e (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
    refine List.mem_flatMap.mpr ⟨(sign, ⟨j.castSucc, α⟩), Finset.mem_toList.mpr listed, ?_⟩
    rw [hdl]; exact he
  have hu : u₀ ≤ z.re := ready_re_ge' hm u₀ hL' hz hready
  set S := flagScales (additiveChartExtension G) ((T.test i).input z) with hS
  have hU : ∀ r, Real.exp (((T.test i).geometry.determination sign j).logarithm r z).re = ‖S r‖ := by
    intro r
    rw [hS, flagScales_input_eq_scale (additiveChartExtension G) (T.test i) hz
      ((hrooms i).1 sign j z hz) r, BandDetermination.scale, Complex.norm_exp]
  simp only [hU]
  set mass := chartScaleMass (additiveChartExtension G) ((T.test i).input z) j.val with hmass
  have hmass0 : 0 ≤ mass := chartScaleMass_nonneg _ _ _
  have hterm_le : ∀ l : Fin m, j ≤ l → |(S l).re| + logPlusNorm (S l) ≤ mass := by
    intro l hl
    rw [hmass]
    unfold chartScaleMass
    exact Finset.single_le_sum
      (f := fun l : Fin m => |(S l).re| + logPlusNorm (S l))
      (fun l _ => add_nonneg (abs_nonneg _) (Real.log_nonneg (le_max_left _ _)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Fin.le_def.mp hl⟩)
  have hscales : ∀ l : Fin m, j ≤ l → ‖S l‖ ≤ Real.exp mass := by
    intro l hl
    have h1 := hterm_le l hl
    have h2 : logPlusNorm (S l) ≤ mass := by linarith [abs_nonneg (S l).re]
    calc ‖S l‖ ≤ max 1 ‖S l‖ := le_max_right _ _
      _ = Real.exp (logPlusNorm (S l)) := by
          unfold logPlusNorm; rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
      _ ≤ Real.exp mass := Real.exp_le_exp.mpr h2
  have hre : ∀ l : Fin m, j ≤ l → |(S l).re| ≤ mass := by
    intro l hl
    have := hterm_le l hl
    have h0 : 0 ≤ logPlusNorm (S l) := Real.log_nonneg (le_max_left _ _)
    linarith
  have hbig : ∀ r ∈ cutoffNodes F j, Real.exp 1 ≤ additiveClockCoeffMin hmodel G * ‖S r‖ := by
    intro r hr
    have h1 := (hcost H hHc' i sign j r hr z hz hready).1
    have h2 := hu₀ z.re hu
    have h3 : 1 ≤ additiveClockCoeffMin hmodel G / Real.exp 1 * ‖S r‖ :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have he := Real.exp_pos 1
    rw [div_mul_eq_mul_div, le_div_iff₀ he, one_mul] at h3
    exact h3
  obtain ⟨hxdom, hjet⟩ := weightedJet_eq hmodel X G word R' (E' i) hp admitted
  have hwlen : w.length ≤ N := (Finset.le_sup (f := List.length) hw).trans hN
  obtain ⟨hA, hB, hc₁, -, hbound⟩ := hd sign j α
  have hD := hbound hp.2.2 hb i z hz (fun e he => hready e (hdl' e he)) hxdom mass hmass0
    hscales hre hbig w hwlen c
  change ‖((E' i).raw sign ⟨j.castSucc, α⟩).jet ((c, true) :: w) z -
      Complex.I * ((E' i).raw sign ⟨j.castSucc, α⟩).jet ((c, false) :: w) z‖ ≤ _
  rw [hjet, hjet]
  refine hD.trans ?_
  have hA_le : (d sign j α).1 ≤ K := by
    have := Finset.single_le_sum (f := fun L => (dl L).1) (fun L _ => hdl_A L) listed
    rw [hdl] at this
    exact this.trans (by rw [← hAtot] at *; linarith)
  have hB_le : (d sign j α).2.1 ≤ Btot := by
    have := Finset.single_le_sum (f := fun L => (dl L).2.1) (fun L _ => hdl_B L) listed
    rw [hdl] at this
    exact this
  have hc_le : c₀ ≤ (d sign j α).2.2.1 := by
    have := hc₀le _ listed
    rw [hdl] at this
    exact this
  have hsum : ∑ r ∈ cutoffNodes F j, Real.exp (-((d sign j α).2.2.1 * ‖S r‖)) ≤
      ∑ r ∈ cutoffNodes F j, Real.exp (-(c₀ * ‖S r‖)) := by
    refine Finset.sum_le_sum fun r _ => Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right hc_le (norm_nonneg (S r))
    linarith
  have hsum0 : 0 ≤ ∑ r ∈ cutoffNodes F j, Real.exp (-((d sign j α).2.2.1 * ‖S r‖)) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hexp : Real.exp ((d sign j α).2.1 * mass) ≤ Real.exp (Btot * mass) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB_le hmass0)
  calc (d sign j α).1 * Real.exp ((d sign j α).2.1 * mass) *
        ∑ r ∈ cutoffNodes F j, Real.exp (-((d sign j α).2.2.1 * ‖S r‖))
      ≤ K * Real.exp (Btot * mass) *
        ∑ r ∈ cutoffNodes F j, Real.exp (-((d sign j α).2.2.1 * ‖S r‖)) := by
        apply mul_le_mul_of_nonneg_right _ hsum0
        exact mul_le_mul hA_le hexp (Real.exp_pos _).le (le_trans hA hA_le)
    _ ≤ K * Real.exp (Btot * mass) * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₀ * ‖S r‖)) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (le_trans hA hA_le) (Real.exp_pos _).le)

#print axioms additivePrefix_weightedDefect_independent_atRate

end Hilbert16.AdditiveA
