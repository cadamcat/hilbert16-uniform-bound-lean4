import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.PrefixSupport
/-! # The plan side weight pays the lead transition budgets -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem dominanceSideWeight_chargeBaseShift_ge (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) :
    2 + 4 * ((∑ u : Fin m, if additiveOuterLeadNode hmodel G < u then
        |chargeBaseShift hmodel G u| else 0) / additiveOuterLeadCoeff hmodel G) ≤
      dominanceSideWeight (chargeBaseShift hmodel G) (additiveOuterLeadNode hmodel G) := by
  have hlead := chargeBaseShift_leading_local hmodel G
  have hA₀ : 0 < additiveOuterLeadCoeff hmodel G := additiveOuterLeadCoeff_pos hmodel G
  unfold dominanceSideWeight
  rw [hlead.2.1]
  have hsum : (∑ u : Fin m, if additiveOuterLeadNode hmodel G < u then
        |chargeBaseShift hmodel G u| else 0) / additiveOuterLeadCoeff hmodel G ≤
      ∑ l : Fin m, |if l = additiveOuterLeadNode hmodel G then 0 else
        chargeBaseShift hmodel G l / additiveOuterLeadCoeff hmodel G| := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro l _
    by_cases hl : additiveOuterLeadNode hmodel G < l
    · rw [if_pos hl, if_neg (ne_of_gt hl), abs_div, abs_of_pos hA₀]
    · rw [if_neg hl, zero_div]
      exact abs_nonneg _
  linarith

/-- The minimal side weight of the plan pays the later coefficients of the charge shift against
the budget of every transition: `⌈cut / A₀⌉ S < (⌈cut / A₀⌉ A₀ − budget) sw`, with `cut` the
truncation cutoff `max 0 budget + 1` and `S` the mass of the later coefficients of the charge
shift. The budget part `additivePrefixBudgetSideWeight` of the side weight is at least
`(2 + 2 max 0 budget)(2 + 4 S / A₀)`. Source: `02-flags.tex:602–615`;
`06-additive.tex:1300–1365`. -/
theorem lead_sideWeight_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions) :
    (⌈((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation
          t ht).cutoff / additiveOuterLeadCoeff hmodel G⌉₊ : ℝ) *
        (∑ u : Fin m, if additiveOuterLeadNode hmodel G < u then |chargeBaseShift hmodel G u| else 0) <
      ((⌈((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation
          t ht).cutoff / additiveOuterLeadCoeff hmodel G⌉₊ : ℝ) * additiveOuterLeadCoeff hmodel G -
          t.budget) *
        (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight := by
  classical
  set P0 := buildInitialPlan_local
    ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G)) R' with hP0
  set W := P0.working with hWdef
  have hw : additivePrefixSideWeight hmodel X G word W ≤
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
    fitPlanRoom_sideWeight _ _ _ _ _
  set swmin := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight
    with hswmin
  set A₀ := additiveOuterLeadCoeff hmodel G with hA₀def
  have hA₀ : 0 < A₀ := additiveOuterLeadCoeff_pos hmodel G
  set S : ℝ := ∑ u : Fin m, if additiveOuterLeadNode hmodel G < u then
    |chargeBaseShift hmodel G u| else 0 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun u _ => by split_ifs <;> positivity
  set Bp : ℝ := max 0 t.budget with hBp
  have hBp0 : 0 ≤ Bp := le_max_left _ _
  have hBle : t.budget ≤ Bp := le_max_right _ _
  -- the transition lies in the initial plan
  have htW : t ∈ W.transitions := ht
  have hBW : Bp ≤ maxTransitionBudget_local W := by
    unfold maxTransitionBudget_local
    generalize W.transitions = l at htW ⊢
    induction l with
    | nil => simp at htW
    | cons u l ih =>
        simp only [List.mem_cons] at htW
        simp only [List.foldr]
        rcases htW with rfl | htW
        · exact le_max_left _ _
        · exact le_max_of_le_right (ih htW)
  -- the side weight is at least the budget part
  have hsplit : additivePrefixSideWeight hmodel X G word W =
      16 + additivePrefixDominanceWeight hmodel X G + maxTransitionBudget_local W +
        maxPrefixMass_local W + (maxDerivativeLength_local W : ℝ) +
        additivePrefixBudgetSideWeight hmodel X G W + additivePrefixTransitionSideWeight hmodel X G word W := by
    simp only [additivePrefixSideWeight, additivePrefixDominanceWeight]
    ring
  have hdomW : dominanceSideWeight (chargeBaseShift hmodel G) (additiveOuterLeadNode hmodel G) ≤
      additivePrefixDominanceWeight hmodel X G := by
    have h := additivePrefixSideWeight_bounds hmodel X G word W (le_refl _)
    have hnn := additivePrefixDominanceWeight_nonneg hmodel X G
    -- the dominance weight contains the charge term among nonnegative terms
    have haux_nn : ∀ e (hc' : G.clockExpression 0 = e), 0 ≤ innerSideWeightAux hmodel G e hc' := by
      rintro (r0 | _) hc'
      · exact add_nonneg (dominanceSideWeight_nonneg_local _ _) (dominanceSideWeight_nonneg_local _ _)
      · exact le_rfl
    have hfDep_nn : ∀ u : Fin m, 0 ≤ depNodeSideWeightAux F u := fun u => by
      unfold depNodeSideWeightAux
      by_cases hu : u ∉ Set.range F.freeNode
      · rw [dif_pos hu]; exact dominanceSideWeight_nonneg_local _ _
      · rw [dif_neg hu]
    have h1 : 0 ≤ ∑ t : Fin (additiveGeomPresentation hmodel X G).count,
        dominanceSideWeight ((additiveGeomPresentation hmodel X G).exponent t)
          ⟨flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent t),
            flagFirstIndex_lt_of_pos_local ((additiveGeomPresentation hmodel X G).exponent_positive t)⟩ :=
      Finset.sum_nonneg fun t _ => dominanceSideWeight_nonneg_local _ _
    have h2 := dominanceSideWeight_nonneg_local
      (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient (additiveOuterLeadNode hmodel G)
    have h3 := haux_nn (G.clockExpression 0) rfl
    have h4 : 0 ≤ ∑ u : Fin m, depNodeSideWeightAux F u := Finset.sum_nonneg fun u _ => hfDep_nn u
    have _ := h
    have _ := hnn
    simp only [additivePrefixDominanceWeight]
    linarith
  have hcharge := dominanceSideWeight_chargeBaseShift_ge hmodel G
  have hmass := additivePrefixExponentMass_nonneg hmodel X G
  have hdom0 := additivePrefixDominanceWeight_nonneg hmodel X G
  have hbudget : (2 + 2 * Bp) * (2 + 4 * (S / A₀)) ≤ additivePrefixBudgetSideWeight hmodel X G W := by
    unfold additivePrefixBudgetSideWeight
    have hDL : (1 : ℝ) ≤ 1 + (maxDerivativeLength_local W : ℝ) := by
      have : (0 : ℝ) ≤ (maxDerivativeLength_local W : ℝ) := Nat.cast_nonneg _
      linarith
    have hPM : (1 : ℝ) ≤ 1 + maxPrefixMass_local W := by
      have := maxPrefixMass_nonneg_local W; linarith
    have hm3 : (1 : ℝ) ≤ (m : ℝ) + 3 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _; linarith
    have hT : 2 + 2 * Bp ≤ 2 + 2 * maxTransitionBudget_local W := by linarith
    have hinner : 2 + 4 * (S / A₀) ≤ 16 + additivePrefixDominanceWeight hmodel X G +
        additivePrefixExponentMass hmodel X G := by linarith
    have hpos1 : 0 ≤ 2 + 2 * Bp := by linarith
    have hpos2 : 0 ≤ 2 + 4 * (S / A₀) := by positivity
    calc (2 + 2 * Bp) * (2 + 4 * (S / A₀))
        ≤ (2 + 2 * maxTransitionBudget_local W) * 1 * 1 * 1 *
            (16 + additivePrefixDominanceWeight hmodel X G + additivePrefixExponentMass hmodel X G) := by
          rw [mul_one, mul_one, mul_one]
          exact mul_le_mul hT hinner hpos2 (by linarith)
      _ ≤ (2 + 2 * maxTransitionBudget_local W) * (1 + (maxDerivativeLength_local W : ℝ)) *
            (1 + maxPrefixMass_local W) * ((m : ℝ) + 3) *
            (16 + additivePrefixDominanceWeight hmodel X G + additivePrefixExponentMass hmodel X G) := by
          have hc : 0 ≤ 16 + additivePrefixDominanceWeight hmodel X G +
              additivePrefixExponentMass hmodel X G := by linarith
          have hT0 : 0 ≤ 2 + 2 * maxTransitionBudget_local W := by linarith
          gcongr
  have hsw : (2 + 2 * Bp) * (2 + 4 * (S / A₀)) ≤ swmin := by
    have h1 := maxTransitionBudget_nonneg_local W
    have h2 := maxPrefixMass_nonneg_local W
    have h3 : (0 : ℝ) ≤ (maxDerivativeLength_local W : ℝ) := Nat.cast_nonneg _
    have h4 := additivePrefixTransitionSideWeight_nonneg hmodel X G word W
    linarith
  -- the final inequality
  set cut := ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation
    t ht).cutoff with hcutdef
  have hcut : cut = max 0 t.budget + 1 := rfl
  set N : ℕ := ⌈cut / A₀⌉₊ with hNdef
  have hNA : cut ≤ (N : ℝ) * A₀ := by
    have h := Nat.le_ceil (cut / A₀)
    rwa [div_le_iff₀ hA₀] at h
  set x : ℝ := S / A₀ with hxdef
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hNS : (N : ℝ) * S = ((N : ℝ) * A₀) * x := by rw [hxdef]; field_simp
  rw [hNS]
  set g : ℝ := (N : ℝ) * A₀ - t.budget with hgdef
  have hg1 : 1 ≤ g := by rw [hgdef]; linarith
  have hNg : (N : ℝ) * A₀ = g + t.budget := by rw [hgdef]; ring
  rw [hNg]
  have hmain : (g + t.budget) * x < g * ((2 + 2 * Bp) * (2 + 4 * x)) := by
    have h1 : (g + t.budget) * x ≤ (g + Bp) * x := mul_le_mul_of_nonneg_right (by linarith) hx0
    have h2 : 0 ≤ (g - 1) * x := mul_nonneg (by linarith) hx0
    have h3 : 0 ≤ Bp * x := mul_nonneg hBp0 hx0
    have h4 : 0 ≤ (g - 1) * Bp * x := mul_nonneg (mul_nonneg (by linarith) hBp0) hx0
    have h5 : 0 ≤ (g - 1) * Bp := mul_nonneg (by linarith) hBp0
    nlinarith
  calc (g + t.budget) * x < g * ((2 + 2 * Bp) * (2 + 4 * x)) := hmain
    _ ≤ g * swmin := mul_le_mul_of_nonneg_left hsw (by linarith)

end Hilbert16.AdditiveA
