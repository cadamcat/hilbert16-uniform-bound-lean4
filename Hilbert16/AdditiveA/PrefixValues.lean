import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixGeomLeftFinite
import Hilbert16.AdditiveA.Pending.PrefixShiftLeftFinite
import Hilbert16.AdditiveA.Pending.PrefixShiftsBeforeLead
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.BackgroundJetsBounded
import Hilbert16.OneRateLayers.Pending.ChartPrimaryNorm
import Hilbert16.OneRateLayers.Pending.FlagBackgroundGerm
import Hilbert16.OneRateLayers.Pending.FlagConstantZero
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.NextRoomAboveSide
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.OneRateLayers.Pending.TransitionWindow
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
import Hilbert16.Separation.GoodPhase
/-!
# Prefix data of an additive charge dispersal: values, raws and proved estimates

The prefix data (`additivePrefixData_mk`): retained shifts, prefix values on the bands of the two
clocks, cutoffs, rooms and side weights; the central, absent and pre-lead estimates.
Source: `06-additive.tex:1209–1587`; `07-regular.tex:433–641`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

theorem additivePrefixShifts_prefixLeftFinite (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    Retest.PrefixLeftFinite (additivePrefixShifts hmodel X G word) :=
  (additiveGeomShifts_prefixLeftFinite hmodel X G).union
    ((additivePrefactorShifts_prefixLeftFinite hmodel X G word).add
      (additiveGeomShifts_prefixLeftFinite hmodel X G))

def additivePrefixData_mk (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) : AdditivePrefixData F n b where
  shifts := additivePrefixShifts hmodel X G word
  shifts_prefixLeftFinite := additivePrefixShifts_prefixLeftFinite hmodel X G word
  raw := additivePrefixRaw hmodel X G word
  raw_independent := additivePrefixRaw_independent hmodel X G word
  Cutoff := Fin (n + k) × Bool
  cutoff := additivePrefixCutoff G
  cutoff_real := additivePrefixCutoff_real G
  room := additivePrefixOrdRoom X G
  room_open := fun _ => Metric.isOpen_ball
  germ_mem_room := fun _ => Metric.mem_ball_self (additiveOrdRadius_pos X G)
  sideWeight := additivePrefixSideWeight hmodel X G word

/-! ### Prefix data estimates -/

theorem complexOrdinaryPart_test_input_local {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext q
  simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]

theorem dominanceSideWeight_nonneg_local (ν : Space m) (j : Fin m) :
    0 ≤ dominanceSideWeight ν j := by
  unfold dominanceSideWeight
  have hsum : 0 ≤ ∑ l : Fin m, |if l = j then 0 else ν l / ν j| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem additivePrefixDominanceWeight_nonneg (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    0 ≤ additivePrefixDominanceWeight hmodel X G := by
  have haux_nn : ∀ e (hc' : G.clockExpression 0 = e), 0 ≤ innerSideWeightAux hmodel G e hc' := by
    rintro (r0 | _) hc'
    · exact add_nonneg (dominanceSideWeight_nonneg_local _ _) (dominanceSideWeight_nonneg_local _ _)
    · exact le_rfl
  have hfDep_nn : ∀ u : Fin m, 0 ≤ depNodeSideWeightAux F u := fun u => by
    unfold depNodeSideWeightAux
    classical
    by_cases hu : u ∉ Set.range F.freeNode
    · rw [dif_pos hu]; exact dominanceSideWeight_nonneg_local _ _
    · rw [dif_neg hu]
  have hwPres_nn : 0 ≤ ∑ t : Fin (additiveGeomPresentation hmodel X G).count,
      dominanceSideWeight ((additiveGeomPresentation hmodel X G).exponent t)
        ⟨flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent t),
          flagFirstIndex_lt_of_pos_local ((additiveGeomPresentation hmodel X G).exponent_positive t)⟩ :=
    Finset.sum_nonneg fun t _ => dominanceSideWeight_nonneg_local _ _
  have hwOuter_nn := dominanceSideWeight_nonneg_local
    (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient (additiveOuterLeadNode hmodel G)
  have hwCharge_nn := dominanceSideWeight_nonneg_local (chargeBaseShift hmodel G)
    (additiveOuterLeadNode hmodel G)
  have hwInner_nn := haux_nn (G.clockExpression 0) rfl
  have hwDep_nn : 0 ≤ ∑ u : Fin m, depNodeSideWeightAux F u :=
    Finset.sum_nonneg fun u _ => hfDep_nn u
  unfold additivePrefixDominanceWeight
  linarith

theorem additivePrefixBudgetSideWeight_nonneg (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (W : PacketRequest m n k b) : 0 ≤ additivePrefixBudgetSideWeight hmodel X G W := by
  unfold additivePrefixBudgetSideWeight
  have := maxTransitionBudget_nonneg_local W
  have := maxPrefixMass_nonneg_local W
  have := additivePrefixExponentMass_nonneg hmodel X G
  have := additivePrefixDominanceWeight_nonneg hmodel X G
  positivity

theorem additivePrefixSideWeight_bounds (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (W : PacketRequest m n k b) {w : ℝ} (hw : additivePrefixSideWeight hmodel X G word W ≤ w) :
    let P := additiveGeomPresentation hmodel X G
    let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
    let i := additiveOuterLeadNode hmodel G
    16 ≤ w ∧
    (∀ t : Fin P.count,
      dominanceSideWeight (P.exponent t)
        ⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos_local (P.exponent_positive t)⟩ ≤ w) ∧
    dominanceSideWeight P1.coefficient i ≤ w ∧
    dominanceSideWeight (chargeBaseShift hmodel G) i ≤ w ∧
    (∀ u : Fin m, ∀ hu : u ∉ Set.range F.freeNode,
      dominanceSideWeight (F.coefficient u)
        ⟨flagFirstIndex (F.coefficient u),
          flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hu).1⟩ ≤ w) ∧
    (∀ r0 : Fin G.primaryCount, ∀ hc : G.clockExpression 0 = .primary r0,
      dominanceSideWeight (G.primary r0).coefficient (primaryLead (G.primary r0)) ≤ w ∧
      dominanceSideWeight (F.coefficient i - F.coefficient (primaryLead (G.primary r0)))
        ⟨flagFirstIndex (F.coefficient i - F.coefficient (primaryLead (G.primary r0))),
          flagFirstIndex_lt_of_pos_local (inner_retirement_order_local hmodel G hc).2.1⟩ ≤ w) := by
  let P := additiveGeomPresentation hmodel X G
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  let fPres : Fin P.count → ℝ := fun t =>
    dominanceSideWeight (P.exponent t)
      ⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos_local (P.exponent_positive t)⟩
  let wPres : ℝ := ∑ t : Fin P.count, fPres t
  let wOuter : ℝ := dominanceSideWeight P1.coefficient i
  let wCharge : ℝ := dominanceSideWeight (chargeBaseShift hmodel G) i
  let wInner : ℝ := innerSideWeightAux hmodel G (G.clockExpression 0) rfl
  let wDep : ℝ := ∑ u : Fin m, depNodeSideWeightAux F u
  have hw_eq : additivePrefixSideWeight hmodel X G word W =
      16 + wPres + wOuter + wCharge + wInner + wDep +
        maxTransitionBudget_local W + maxPrefixMass_local W + (maxDerivativeLength_local W : ℝ) +
          additivePrefixBudgetSideWeight hmodel X G W +
            additivePrefixTransitionSideWeight hmodel X G word W :=
    rfl
  rw [hw_eq] at hw
  have hwPres_nn : 0 ≤ wPres := Finset.sum_nonneg fun t _ => dominanceSideWeight_nonneg_local _ _
  have hwOuter_nn : 0 ≤ wOuter := dominanceSideWeight_nonneg_local _ _
  have hwCharge_nn : 0 ≤ wCharge := dominanceSideWeight_nonneg_local _ _
  have haux_nn : ∀ e (hc' : G.clockExpression 0 = e), 0 ≤ innerSideWeightAux hmodel G e hc' := by
    rintro (r0 | _) hc'
    · exact add_nonneg (dominanceSideWeight_nonneg_local _ _) (dominanceSideWeight_nonneg_local _ _)
    · exact le_rfl
  have hwInner_nn : 0 ≤ wInner := haux_nn (G.clockExpression 0) rfl
  have hfDep_nn : ∀ u : Fin m, 0 ≤ depNodeSideWeightAux F u := fun u => by
    unfold depNodeSideWeightAux
    classical
    by_cases hu : u ∉ Set.range F.freeNode
    · rw [dif_pos hu]; exact dominanceSideWeight_nonneg_local _ _
    · rw [dif_neg hu]
  have hwDep_nn : 0 ≤ wDep := Finset.sum_nonneg fun u _ => hfDep_nn u
  have hB_nn := maxTransitionBudget_nonneg_local W
  have hM_nn := maxPrefixMass_nonneg_local W
  have hD_nn : (0 : ℝ) ≤ (maxDerivativeLength_local W : ℝ) := Nat.cast_nonneg _
  have hBud_nn := additivePrefixBudgetSideWeight_nonneg hmodel X G W
  have hTr_nn := additivePrefixTransitionSideWeight_nonneg hmodel X G word W
  refine ⟨by linarith, fun t => ?_, by linarith, by linarith, fun u hu => ?_, fun r0 hc => ?_⟩
  · have ht : fPres t ≤ wPres :=
      Finset.single_le_sum (f := fPres)
        (fun s _ => dominanceSideWeight_nonneg_local _ _) (Finset.mem_univ t)
    linarith
  · have hu_le : depNodeSideWeightAux F u ≤ wDep :=
      Finset.single_le_sum (f := depNodeSideWeightAux F)
        (fun s _ => hfDep_nn s) (Finset.mem_univ u)
    have hf_eq : depNodeSideWeightAux F u = dominanceSideWeight (F.coefficient u)
        ⟨flagFirstIndex (F.coefficient u),
          flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hu).1⟩ := by
      unfold depNodeSideWeightAux
      classical
      exact dif_pos hu
    linarith
  · have haux_prim : ∀ e (hc1 : G.clockExpression 0 = e) (hc2 : e = .primary r0),
        innerSideWeightAux hmodel G (.primary r0) (hc1.trans hc2) =
          innerSideWeightAux hmodel G e hc1 := by
      rintro _ hc1 rfl
      rfl
    have hwInner_eq : wInner =
        dominanceSideWeight (G.primary r0).coefficient (primaryLead (G.primary r0)) +
          dominanceSideWeight (F.coefficient i - F.coefficient (primaryLead (G.primary r0)))
            ⟨flagFirstIndex (F.coefficient i - F.coefficient (primaryLead (G.primary r0))),
              flagFirstIndex_lt_of_pos_local (inner_retirement_order_local hmodel G hc).2.1⟩ :=
      (haux_prim (G.clockExpression 0) rfl hc).symm
    have h1 := dominanceSideWeight_nonneg_local (G.primary r0).coefficient (primaryLead (G.primary r0))
    have h2 := dominanceSideWeight_nonneg_local
      (F.coefficient i - F.coefficient (primaryLead (G.primary r0)))
      ⟨flagFirstIndex (F.coefficient i - F.coefficient (primaryLead (G.primary r0))),
        flagFirstIndex_lt_of_pos_local (inner_retirement_order_local hmodel G hc).2.1⟩
    exact ⟨by linarith, by linarith⟩

theorem exp_div_pow_linear_bound_local {a_pos : ℝ} (ha : 0 < a_pos)
    {A : ℝ} (hA : 0 ≤ A) (B : ℝ) (p : ℕ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ x : ℝ, T₀ ≤ x →
      A * x + B < a_pos * (Real.exp x / (1 + x) ^ p) := by
  let Cp : ℝ := Real.exp 1 * (p + 2 : ℝ) ^ (p + 2)
  have hCp : 0 < Cp := by positivity
  let M_lin : ℝ := A + |B| + 1
  have hM : 0 < M_lin := by positivity
  refine ⟨max 1 (M_lin * Cp / a_pos), le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxM : M_lin * Cp / a_pos ≤ x := (le_max_right _ _).trans hx
  have h1x : 0 < 1 + x := by linarith
  have hm : (0 : ℝ) < (p + 2 : ℝ) := by positivity
  have hle1 : (1 + x) / (p + 2 : ℝ) ≤ Real.exp ((1 + x) / (p + 2 : ℝ)) := by
    linarith [Real.add_one_le_exp ((1 + x) / (p + 2 : ℝ))]
  have hle2 : ((1 + x) / (p + 2 : ℝ)) ^ (p + 2) ≤ Real.exp 1 * Real.exp x := by
    calc ((1 + x) / (p + 2 : ℝ)) ^ (p + 2)
      _ ≤ (Real.exp ((1 + x) / (p + 2 : ℝ))) ^ (p + 2) :=
          pow_le_pow_left₀ (by positivity) hle1 _
      _ = Real.exp (((p + 2 : ℕ) : ℝ) * ((1 + x) / (p + 2 : ℝ))) :=
          (Real.exp_nat_mul _ _).symm
      _ = Real.exp (1 + x) := by
          push_cast
          rw [mul_div_cancel₀ _ hm.ne']
      _ = Real.exp 1 * Real.exp x := Real.exp_add 1 x
  have hpow_le : (1 + x) ^ (p + 2) ≤ Cp * Real.exp x := by
    rw [div_pow, div_le_iff₀ (pow_pos hm _)] at hle2
    calc (1 + x) ^ (p + 2)
      _ ≤ Real.exp 1 * Real.exp x * (p + 2 : ℝ) ^ (p + 2) := hle2
      _ = Cp * Real.exp x := by dsimp [Cp]; ring
  have hsq_le : (1 + x) ^ 2 / Cp ≤ Real.exp x / (1 + x) ^ p := by
    rw [div_le_div_iff₀ hCp (pow_pos h1x p)]
    calc (1 + x) ^ 2 * (1 + x) ^ p
      _ = (1 + x) ^ (p + 2) := by rw [← pow_add, Nat.add_comm 2 p]
      _ ≤ Cp * Real.exp x := hpow_le
      _ = Real.exp x * Cp := mul_comm _ _
  have hMCp : M_lin * Cp < a_pos * (1 + x) := by
    have h1 : M_lin * Cp ≤ x * a_pos := (div_le_iff₀ ha).mp hxM
    linarith
  have hMdiv : M_lin < a_pos * ((1 + x) / Cp) := by
    rw [← mul_div_assoc]
    exact (lt_div_iff₀ hCp).mpr hMCp
  have hmain : M_lin * (1 + x) < a_pos * (Real.exp x / (1 + x) ^ p) := by
    calc M_lin * (1 + x)
      _ < (a_pos * ((1 + x) / Cp)) * (1 + x) := mul_lt_mul_of_pos_right hMdiv h1x
      _ = a_pos * ((1 + x) ^ 2 / Cp) := by ring
      _ ≤ a_pos * (Real.exp x / (1 + x) ^ p) := mul_le_mul_of_nonneg_left hsq_le ha.le
  have hB : B ≤ |B| := le_abs_self B
  have hBx : 0 ≤ |B| * x := mul_nonneg (abs_nonneg B) (by linarith)
  have hlin : A * x + B ≤ M_lin * (1 + x) := by
    dsimp [M_lin]
    linarith
  exact lt_of_le_of_lt hlin hmain

theorem chart_primary_modulus_lower_local (c : Space m) (i : Fin m)
    (hci : 0 < c i) (hlow : ∀ u, u < i → c u = 0) :
    let g₁ : ℝ := Real.log (1 + 2 * Real.exp 2 * (∑ u : Fin m, |c u|) / c i)
    0 ≤ g₁ ∧ ∀ {R : PacketRequest m n k b} (T : PacketTest F n b R) {sign : Bool}
      {j : Fin m} {z : ℂ},
      j ≤ i → z ∈ (T.geometry.room sign j).domain →
      T.geometry.error.value z.re ≤ 1 →
      (∀ u, i < u → g₁ ≤ T.path.referenceLog i z.re - T.path.referenceLog u z.re) →
      (c i / 2) * Real.exp (-1) * Real.exp (T.path.referenceLog i z.re) ≤
        ‖∑ u : Fin m, (c u : ℂ) * (T.geometry.determination sign j).scale u z‖ := by
  let S_abs : ℝ := ∑ u : Fin m, |c u|
  have hS_nn : 0 ≤ S_abs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let D_den : ℝ := 1 + 2 * Real.exp 2 * S_abs / c i
  have hD_ge : 1 ≤ D_den := by
    dsimp [D_den]
    have : 0 ≤ 2 * Real.exp 2 * S_abs / c i := by positivity
    linarith
  have hD_pos : 0 < D_den := by linarith
  let g₁ : ℝ := Real.log D_den
  refine ⟨Real.log_nonneg hD_ge, fun {R} T {sign j z} hji hz herr hgap => ?_⟩
  let Z : Fin m → ℂ := fun u => (T.geometry.determination sign j).scale u z
  let Li : ℝ := T.path.referenceLog i z.re
  have hZi_norm : Real.exp (-1) * Real.exp Li ≤ ‖Z i‖ := by
    have har := T.geometry.angular_real sign j i z hji hz
    have hre : Li - 1 ≤ ((T.geometry.determination sign j).logarithm i z).re := by
      linarith [(abs_le.mp har).1]
    have hn : ‖Z i‖ = Real.exp (((T.geometry.determination sign j).logarithm i z).re) := by
      dsimp [Z, BandDetermination.scale]
      exact Complex.norm_exp _
    rw [hn, ← Real.exp_add, show -1 + Li = Li - 1 by ring]
    exact Real.exp_le_exp.mpr hre
  let rest : ℂ := ∑ u ∈ Finset.univ.erase i, (c u : ℂ) * Z u
  have hsplit : (∑ u : Fin m, (c u : ℂ) * Z u) = (c i : ℂ) * Z i + rest :=
    (Finset.add_sum_erase Finset.univ (fun u => (c u : ℂ) * Z u) (Finset.mem_univ i)).symm
  have hrest_norm : ‖rest‖ ≤ (c i / 2) * Real.exp (-1) * Real.exp Li := by
    have hterm : ∀ u ∈ Finset.univ.erase i,
        ‖(c u : ℂ) * Z u‖ ≤ |c u| * (Real.exp 1 * D_den⁻¹ * Real.exp Li) := by
      intro u hu
      have hne : u ≠ i := (Finset.mem_erase.mp hu).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hlow u hlt, Complex.ofReal_zero, zero_mul, norm_zero, abs_zero, zero_mul]
      · have hju : j ≤ u := hji.trans hgt.le
        have har := T.geometry.angular_real sign j u z hju hz
        have hgu := hgap u hgt
        have hre : ((T.geometry.determination sign j).logarithm u z).re ≤ 1 + (-g₁) + Li := by
          linarith [(abs_le.mp har).2]
        have hn : ‖Z u‖ = Real.exp (((T.geometry.determination sign j).logarithm u z).re) := by
          dsimp [Z, BandDetermination.scale]
          exact Complex.norm_exp _
        have hexp_g : Real.exp (-g₁) = D_den⁻¹ := by
          dsimp [g₁]
          rw [Real.exp_neg, Real.exp_log hD_pos]
        have hZu : ‖Z u‖ ≤ Real.exp 1 * D_den⁻¹ * Real.exp Li := by
          rw [hn, ← hexp_g, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr hre
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hZu (abs_nonneg _)
    have hsum1 : ‖rest‖ ≤ ∑ u ∈ Finset.univ.erase i,
        |c u| * (Real.exp 1 * D_den⁻¹ * Real.exp Li) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    have hsum2 : (∑ u ∈ Finset.univ.erase i, |c u| * (Real.exp 1 * D_den⁻¹ * Real.exp Li)) ≤
        S_abs * (Real.exp 1 * D_den⁻¹ * Real.exp Li) := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
    have hcoef : S_abs * (Real.exp 1 * D_den⁻¹) ≤ (c i / 2) * Real.exp (-1) := by
      rw [← mul_assoc, mul_inv_le_iff₀ hD_pos]
      have hexp1 : Real.exp (-1) * Real.exp 1 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hcalc : (c i / 2) * Real.exp (-1) * D_den =
          (c i / 2) * Real.exp (-1) + S_abs * Real.exp 1 := by
        dsimp [D_den]
        have hcne : c i ≠ 0 := hci.ne'
        calc (c i / 2) * Real.exp (-1) * (1 + 2 * Real.exp 2 * S_abs / c i)
          _ = (c i / 2) * Real.exp (-1) +
              ((c i * (2 * S_abs)) / (2 * c i)) * (Real.exp (-1) * Real.exp 1) * Real.exp 1 := by
              rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
              ring
          _ = (c i / 2) * Real.exp (-1) + S_abs * Real.exp 1 := by
              rw [hexp1, mul_one]
              field_simp [hcne]
      linarith [show 0 ≤ (c i / 2) * Real.exp (-1) by positivity]
    calc ‖rest‖
      _ ≤ S_abs * (Real.exp 1 * D_den⁻¹ * Real.exp Li) := hsum1.trans hsum2
      _ = (S_abs * (Real.exp 1 * D_den⁻¹)) * Real.exp Li := by ring
      _ ≤ ((c i / 2) * Real.exp (-1)) * Real.exp Li :=
          mul_le_mul_of_nonneg_right hcoef (Real.exp_pos Li).le
  have hrev : c i * ‖Z i‖ - ‖rest‖ ≤ ‖(c i : ℂ) * Z i + rest‖ := by
    have hci_norm : ‖(c i : ℂ) * Z i‖ = c i * ‖Z i‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hci]
    have htri : ‖(c i : ℂ) * Z i‖ ≤ ‖(c i : ℂ) * Z i + rest‖ + ‖rest‖ := by
      calc ‖(c i : ℂ) * Z i‖
        _ = ‖((c i : ℂ) * Z i + rest) - rest‖ := by ring_nf
        _ ≤ ‖(c i : ℂ) * Z i + rest‖ + ‖rest‖ := norm_sub_le _ _
    linarith
  rw [hsplit]
  have hci_Zi : c i * (Real.exp (-1) * Real.exp Li) ≤ c i * ‖Z i‖ :=
    mul_le_mul_of_nonneg_left hZi_norm hci.le
  linarith

def effectiveLateralSign (sign : Bool) (z : ℂ) : Bool :=
  if 0 ≤ signedHeight sign z then sign else !sign

theorem effectiveLateralSign_of_pos_band {P_path : FreePath F}
    (geom : AngularGeometry P_path) {sign : Bool} {j : Fin m} (hj : 0 < j.val)
    {z : ℂ} (hz : z ∈ (geom.room sign j).domain) :
    effectiveLateralSign sign z = sign := by
  unfold effectiveLateralSign
  exact ite_eq_left (Hilbert16.Separation.signedHeight_positive_of_nonroot geom hj hz).le

theorem if_im_eq_lateralSign_mul_im (upper : Bool) (w : ℂ) :
    (if upper then w.im else -w.im) = lateralSign upper * w.im := by
  cases upper <;> simp [lateralSign]

theorem primary_signed_im_nonneg_of_phases (c : Space m) (l : Fin m)
    (hcl : 0 < c l) (hlow : ∀ u, u < l → c u = 0)
    (upper : Bool) (ℓ : Fin m → ℂ)
    (hphase : ∀ u : Fin m, l ≤ u →
      0 ≤ lateralSign upper * (ℓ u).im ∧
      lateralSign upper * (ℓ u).im ≤ lateralSign upper * (ℓ l).im ∧
      lateralSign upper * (ℓ l).im < Real.pi / 2)
    (hratio : ∀ u : Fin m, l < u →
      (∑ v : Fin m, |if v = l then 0 else c v / c l|) * (Complex.exp (ℓ u)).re ≤
        (Complex.exp (ℓ l)).re) :
    0 ≤ lateralSign upper * (∑ u : Fin m, (c u : ℂ) * Complex.exp (ℓ u)).im := by
  let Z : Fin m → ℂ := fun u => Complex.exp (ℓ u)
  let φ : Fin m → ℝ := fun u => lateralSign upper * (ℓ u).im
  have hcos_eq : ∀ u : Fin m, Real.cos ((ℓ u).im) = Real.cos (φ u) := fun u => by
    dsimp [φ]; cases upper <;> simp [lateralSign, Real.cos_neg]
  have hsin_eq : ∀ u : Fin m, lateralSign upper * Real.sin ((ℓ u).im) = Real.sin (φ u) := fun u => by
    dsimp [φ]; cases upper <;> simp [lateralSign, Real.sin_neg]
  have hZre : ∀ u : Fin m, (Z u).re = Real.exp ((ℓ u).re) * Real.cos (φ u) := fun u => by
    dsimp [Z]; rw [Complex.exp_re, hcos_eq u]
  have hZim : ∀ u : Fin m, lateralSign upper * (Z u).im = Real.exp ((ℓ u).re) * Real.sin (φ u) := fun u => by
    dsimp [Z]; rw [Complex.exp_im, ← mul_assoc, mul_comm (lateralSign upper), mul_assoc, hsin_eq u]
  obtain ⟨hφl0, -, hφl_pi⟩ := hphase l le_rfl
  have hcos_l_pos : 0 < Real.cos (φ l) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφl_pi⟩
  have hZl_pos : 0 < (Z l).re := by rw [hZre l]; positivity
  have hZl_im_nn : 0 ≤ lateralSign upper * (Z l).im := by
    rw [hZim l]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi hφl0 (hφl_pi.le.trans (by linarith [Real.pi_pos])))
  have hcross : ∀ u : Fin m, l < u →
      0 ≤ lateralSign upper * (Z u).im ∧
        (Z l).re * (lateralSign upper * (Z u).im) ≤
          (lateralSign upper * (Z l).im) * (Z u).re := by
    intro u hlu
    obtain ⟨hφu0, hφul, _⟩ := hphase u hlu.le
    have hsin_u_nn : 0 ≤ Real.sin (φ u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφu0 (by linarith [Real.pi_pos])
    have hdiff_sin : 0 ≤ Real.sin (φ l - φ u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_sub] at hdiff_sin
    refine ⟨by rw [hZim u]; positivity, ?_⟩
    rw [hZre l, hZim u, hZim l, hZre u]
    have htrig : Real.cos (φ l) * Real.sin (φ u) ≤ Real.sin (φ l) * Real.cos (φ u) := by
      linarith
    calc (Real.exp ((ℓ l).re) * Real.cos (φ l)) * (Real.exp ((ℓ u).re) * Real.sin (φ u))
      _ = (Real.exp ((ℓ l).re) * Real.exp ((ℓ u).re)) * (Real.cos (φ l) * Real.sin (φ u)) := by ring
      _ ≤ (Real.exp ((ℓ l).re) * Real.exp ((ℓ u).re)) * (Real.sin (φ l) * Real.cos (φ u)) :=
          mul_le_mul_of_nonneg_left htrig (by positivity)
      _ = (Real.exp ((ℓ l).re) * Real.sin (φ l)) * (Real.exp ((ℓ u).re) * Real.cos (φ u)) := by ring
  let K_rat : ℝ := ∑ v : Fin m, |if v = l then 0 else c v / c l|
  have hsum_im : lateralSign upper * (∑ u : Fin m, (c u : ℂ) * Z u).im =
      ∑ u : Fin m, c u * (lateralSign upper * (Z u).im) := by
    have him : (∑ u : Fin m, (c u : ℂ) * Z u).im = ∑ u : Fin m, c u * (Z u).im := by
      trans (∑ u : Fin m, ((c u : ℂ) * Z u).im)
      · exact map_sum Complex.imCLM _ _
      · apply Finset.sum_congr rfl
        intro u _
        simp
    rw [him, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [hsum_im]
  have hterm_lb : ∀ u : Fin m,
      (if l = u then c l * (Z l).re * (lateralSign upper * (Z l).im)
        else if l < u then -(|c u| * ((lateralSign upper * (Z l).im) * (Z u).re))
        else 0) ≤
        (Z l).re * (c u * (lateralSign upper * (Z u).im)) := by
    intro u
    rcases lt_trichotomy u l with hul | rfl | hlu
    · rw [ite_eq_right (ne_of_gt hul), ite_eq_right (not_lt_of_gt hul), hlow u hul, zero_mul, mul_zero]
    · rw [ite_eq_left rfl]; exact le_of_eq (by ring)
    · rw [ite_eq_right (ne_of_lt hlu), ite_eq_left hlu]
      obtain ⟨hYu_nn, hYu_le⟩ := hcross u hlu
      have h1 : -(|c u| * (lateralSign upper * (Z u).im)) ≤ c u * (lateralSign upper * (Z u).im) := by
        have := neg_abs_le (c u)
        nlinarith
      have h2 : -(|c u| * ((Z l).re * (lateralSign upper * (Z u).im))) ≤
          (Z l).re * (c u * (lateralSign upper * (Z u).im)) := by
        have := mul_le_mul_of_nonneg_left h1 hZl_pos.le
        linarith
      have h3 : |c u| * ((Z l).re * (lateralSign upper * (Z u).im)) ≤
          |c u| * ((lateralSign upper * (Z l).im) * (Z u).re) :=
        mul_le_mul_of_nonneg_left hYu_le (abs_nonneg _)
      linarith
  have hsum_lb := Finset.sum_le_sum (s := Finset.univ) fun u _ => hterm_lb u
  rw [← Finset.mul_sum] at hsum_lb
  have htail_le : (∑ u : Fin m, if l < u then |c u| * (Z u).re else 0) ≤ c l * (Z l).re := by
    by_cases hK0 : K_rat = 0
    · have hall0 : ∀ u : Fin m, l < u → c u = 0 := by
        intro u hlu
        have hnn : ∀ v ∈ (Finset.univ : Finset (Fin m)),
            0 ≤ |if v = l then 0 else c v / c l| := fun _ _ => abs_nonneg _
        have hu0 : |if u = l then 0 else c u / c l| = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hK0 u (Finset.mem_univ u)
        rw [ite_eq_right (ne_of_gt hlu), abs_eq_zero, div_eq_zero_iff] at hu0
        exact hu0.resolve_right hcl.ne'
      have hzero : (∑ u : Fin m, if l < u then |c u| * (Z u).re else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro u _
        split_ifs with hlu
        · rw [hall0 u hlu, abs_zero, zero_mul]
        · rfl
      rw [hzero]
      positivity
    · have hK_nn : 0 ≤ K_rat := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hK_pos : 0 < K_rat := lt_of_le_of_ne hK_nn (Ne.symm hK0)
      have hle_each : ∀ u : Fin m,
          (if l < u then |c u| * (Z u).re else 0) ≤
            (c l * (Z l).re / K_rat) * |if u = l then 0 else c u / c l| := by
        intro u
        by_cases hlu : l < u
        · rw [if_pos hlu, if_neg (ne_of_gt hlu), abs_div, abs_of_pos hcl]
          have hru : (Z u).re ≤ (Z l).re / K_rat := (le_div_iff₀ hK_pos).mpr (by linarith [hratio u hlu])
          have hZu_nn : 0 ≤ |c u| := abs_nonneg _
          calc |c u| * (Z u).re
            _ ≤ |c u| * ((Z l).re / K_rat) := mul_le_mul_of_nonneg_left hru hZu_nn
            _ = (c l * (Z l).re / K_rat) * (|c u| / c l) := by
                field_simp [hcl.ne', hK_pos.ne']
        · rw [if_neg hlu]
          exact mul_nonneg (div_nonneg (mul_nonneg hcl.le hZl_pos.le) hK_pos.le) (abs_nonneg _)
      calc (∑ u : Fin m, if l < u then |c u| * (Z u).re else 0)
        _ ≤ ∑ u : Fin m, (c l * (Z l).re / K_rat) * |if u = l then 0 else c u / c l| :=
            Finset.sum_le_sum fun u _ => hle_each u
        _ = (c l * (Z l).re / K_rat) * K_rat := (Finset.mul_sum _ _ _).symm
        _ = c l * (Z l).re := div_mul_cancel₀ _ hK_pos.ne'
  have hlhs_nn : 0 ≤ ∑ u : Fin m,
      (if l = u then c l * (Z l).re * (lateralSign upper * (Z l).im)
        else if l < u then -(|c u| * ((lateralSign upper * (Z l).im) * (Z u).re))
        else 0) := by
    have hsplit_lhs : (∑ u : Fin m,
        (if l = u then c l * (Z l).re * (lateralSign upper * (Z l).im)
          else if l < u then -(|c u| * ((lateralSign upper * (Z l).im) * (Z u).re))
          else 0)) =
        (lateralSign upper * (Z l).im) *
          (c l * (Z l).re - ∑ u : Fin m, if l < u then |c u| * (Z u).re else 0) := by
      have h1 : (∑ u : Fin m,
          (if l = u then c l * (Z l).re * (lateralSign upper * (Z l).im)
            else if l < u then -(|c u| * ((lateralSign upper * (Z l).im) * (Z u).re))
            else 0)) =
          (∑ u : Fin m, if l = u then c l * (Z l).re * (lateralSign upper * (Z l).im) else 0) -
          (∑ u : Fin m, if l < u then |c u| * ((lateralSign upper * (Z l).im) * (Z u).re) else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro u _
        by_cases heq : l = u
        · subst heq; simp
        · rw [ite_eq_right heq, ite_eq_right heq]
          by_cases hlu : l < u <;> simp [hlu]
      have h2 : (∑ u : Fin m, if l = u then c l * (Z l).re * (lateralSign upper * (Z l).im) else 0) =
          c l * (Z l).re * (lateralSign upper * (Z l).im) := by
        simp [Finset.sum_ite_eq]
      have h3 : (∑ u : Fin m, if l < u then |c u| * ((lateralSign upper * (Z l).im) * (Z u).re) else 0) =
          (lateralSign upper * (Z l).im) * ∑ u : Fin m, if l < u then |c u| * (Z u).re else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        split_ifs <;> ring
      rw [h1, h2, h3]
      ring
    rw [hsplit_lhs]
    exact mul_nonneg hZl_im_nn (sub_nonneg.mpr htail_le)
  have hprod_nn : 0 ≤ (Z l).re * ∑ u : Fin m, c u * (lateralSign upper * (Z u).im) :=
    hlhs_nn.trans hsum_lb
  exact nonneg_of_mul_nonneg_right hprod_nn hZl_pos

theorem band_room_phases_nonneg_height {R : PacketRequest m n k b}
    {E : FlagChartExtension D} {T : PacketTest F n b R} (hT : ChartTestRooms E T)
    {sign : Bool} {j l : Fin m} (hjl : j ≤ l) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (h0 : 0 ≤ signedHeight sign z)
    (he : T.geometry.error.value z.re ≤ 1 / 10)
    (hgap0 : ∀ a b' : Fin m, a < b' → T.path.referenceLog b' z.re ≤ T.path.referenceLog a z.re) :
    ∃ j' : Fin m, j' ≤ l ∧ z ∈ (T.geometry.room sign j').domain ∧
      ∀ u : Fin m, l ≤ u →
        0 ≤ lateralSign sign * ((T.geometry.determination sign j').logarithm u z).im ∧
        lateralSign sign * ((T.geometry.determination sign j').logarithm u z).im ≤
          lateralSign sign * ((T.geometry.determination sign j').logarithm l z).im ∧
        lateralSign sign * ((T.geometry.determination sign j').logarithm l z).im <
          Real.pi / 2 := by
  have main : ∀ d : ℕ, ∀ j₀ : Fin m, l.val - j₀.val = d → j₀ ≤ l →
      z ∈ (T.geometry.room sign j₀).domain →
      ∃ j' : Fin m, j' ≤ l ∧ z ∈ (T.geometry.room sign j').domain ∧
        ∀ u : Fin m, l ≤ u →
          0 ≤ lateralSign sign * ((T.geometry.determination sign j').logarithm u z).im ∧
          lateralSign sign * ((T.geometry.determination sign j').logarithm u z).im ≤
            lateralSign sign * ((T.geometry.determination sign j').logarithm l z).im ∧
          lateralSign sign * ((T.geometry.determination sign j').logarithm l z).im <
            Real.pi / 2 := by
    intro d
    induction d with
    | zero =>
      intro j₀ hd hj₀l hz₀
      have hj_eq : j₀ = l := Fin.ext (by have := Fin.le_def.mp hj₀l; omega)
      subst hj_eq
      refine ⟨j₀, le_rfl, hz₀, ?_⟩
      let v := signedHeight sign z
      have hv_mem : atHeight sign z.re v ∈ (T.geometry.room sign j₀).domain := by
        simpa only [v, Hilbert16.Separation.atHeight_signedHeight] using hz₀
      have he1 : T.geometry.error.value z.re < 1 := lt_of_le_of_lt he (by norm_num)
      have hφl_lt : Hilbert16.Separation.signedPhase T.geometry sign j₀ j₀ z.re v < Real.pi / 2 := by
        by_cases hgood : v ≤ (T.geometry.room sign j₀).good z.re
        · have hgoodmem := Hilbert16.Separation.good_height_mem_band (T.geometry.room sign j₀) hz₀.1
          have hmono := (Hilbert16.Separation.signedPhase_strictMonoOn T.geometry hz₀.1 le_rfl he1).monotoneOn
          have htop := hmono ((Hilbert16.Separation.atHeight_mem_band_iff _ _ _).mp hv_mem).2
            ((Hilbert16.Separation.atHeight_mem_band_iff _ _ _).mp hgoodmem).2 hgood
          exact lt_of_le_of_lt htop (T.geometry.good_phase sign j₀ z.re hz₀.1).2
        · push Not at hgood
          by_contra hge
          push Not at hge
          let g := (T.geometry.room sign j₀).good z.re
          have hgoodmem := Hilbert16.Separation.good_height_mem_band (T.geometry.room sign j₀) hz₀.1
          have hg_in := ((Hilbert16.Separation.atHeight_mem_band_iff _ _ _).mp hgoodmem).2
          have hv_in := ((Hilbert16.Separation.atHeight_mem_band_iff _ _ _).mp hv_mem).2
          have hsub_band : ∀ w ∈ Icc g v, atHeight sign z.re w ∈ (T.geometry.room sign j₀).domain := by
            intro w hw
            exact (Hilbert16.Separation.atHeight_mem_band_iff _ _ _).mpr
              ⟨hz₀.1, lt_of_lt_of_le hg_in.1 hw.1, lt_of_le_of_lt hw.2 hv_in.2⟩
          have hcont : ContinuousOn (Hilbert16.Separation.signedPhase T.geometry sign j₀ j₀ z.re)
              (Icc g v) := fun w hw =>
            (Hilbert16.Separation.hasDerivAt_signedPhase T.geometry (hsub_band w hw)).continuousAt.continuousWithinAt
          have hivt : Real.pi / 2 ∈ Hilbert16.Separation.signedPhase T.geometry sign j₀ j₀ z.re '' Icc g v :=
            intermediate_value_Icc hgood.le hcont
              ⟨(T.geometry.good_phase sign j₀ z.re hz₀.1).2.le, hge⟩
          obtain ⟨w, hw, hφw⟩ := hivt
          have hzw := hsub_band w hw
          have hbuf := T.geometry.retained_buffer sign j₀ j₀ (atHeight sign z.re w) le_rfl hzw
          have hLpos := T.geometry.reference_positive sign j₀ j₀ z.re hz₀.1
          have hre_pos : 0 < ((T.geometry.determination sign j₀).scale j₀ (atHeight sign z.re w)).re := by
            refine lt_of_lt_of_le ?_ hbuf
            rw [Hilbert16.Separation.atHeight_re]
            exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
          have hcos_w : Real.cos (((T.geometry.determination sign j₀).logarithm j₀
              (atHeight sign z.re w)).im) = 0 := by
            have heven : Real.cos (((T.geometry.determination sign j₀).logarithm j₀
                (atHeight sign z.re w)).im) =
                Real.cos (Hilbert16.Separation.signedPhase T.geometry sign j₀ j₀ z.re w) := by
              cases sign <;> simp [Hilbert16.Separation.signedPhase, lateralSign, Real.cos_neg]
            rw [heven, hφw, Real.cos_pi_div_two]
          have hre_zero : ((T.geometry.determination sign j₀).scale j₀ (atHeight sign z.re w)).re = 0 := by
            simp [BandDetermination.scale, Complex.exp_re, hcos_w]
          linarith
      intro u hlu
      have h0u := Hilbert16.Separation.signedPhase_nonnegative T.geometry hv_mem hlu h0 he1.le
      have hown := Hilbert16.Separation.signedPhase_le_owning T.geometry hv_mem hlu h0 he1.le
      have h0u' : 0 ≤ lateralSign sign * ((T.geometry.determination sign j₀).logarithm u z).im := by
        simpa only [Hilbert16.Separation.signedPhase, v,
          Hilbert16.Separation.atHeight_signedHeight] using h0u
      have hown' : lateralSign sign * ((T.geometry.determination sign j₀).logarithm u z).im ≤
          lateralSign sign * ((T.geometry.determination sign j₀).logarithm j₀ z).im := by
        simpa only [Hilbert16.Separation.signedPhase, v,
          Hilbert16.Separation.atHeight_signedHeight] using hown
      have hφl_lt' : lateralSign sign * ((T.geometry.determination sign j₀).logarithm j₀ z).im <
          Real.pi / 2 := by
        simpa only [Hilbert16.Separation.signedPhase, v,
          Hilbert16.Separation.atHeight_signedHeight] using hφl_lt
      exact ⟨h0u', hown', hφl_lt'⟩
    | succ d ih =>
      intro j₀ hd hj₀l hz₀
      have hj₀_lt : j₀ < l := Fin.lt_def.mpr (by have := Fin.le_def.mp hj₀l; omega)
      by_cases hgood : signedHeight sign z ≤ (T.geometry.room sign j₀).good z.re
      · refine ⟨j₀, hj₀l, hz₀, ?_⟩
        let v := signedHeight sign z
        have hv_mem : atHeight sign z.re v ∈ (T.geometry.room sign j₀).domain := by
          simpa only [v, Hilbert16.Separation.atHeight_signedHeight] using hz₀
        have he1 : T.geometry.error.value z.re < 1 := lt_of_le_of_lt he (by norm_num)
        have hgoodmem := Hilbert16.Separation.good_height_mem_band (T.geometry.room sign j₀) hz₀.1
        have hmono := (Hilbert16.Separation.signedPhase_strictMonoOn T.geometry hz₀.1 le_rfl he1).monotoneOn
        have htop := hmono ((Hilbert16.Separation.atHeight_mem_band_iff _ _ _).mp hv_mem).2
          ((Hilbert16.Separation.atHeight_mem_band_iff _ _ _).mp hgoodmem).2 hgood
        have hown_l := Hilbert16.Separation.signedPhase_le_owning T.geometry hv_mem hj₀l h0 he1.le
        have hφl_lt : lateralSign sign * ((T.geometry.determination sign j₀).logarithm l z).im <
            Real.pi / 2 := by
          have := lt_of_le_of_lt (hown_l.trans htop) (T.geometry.good_phase sign j₀ z.re hz₀.1).2
          simpa only [Hilbert16.Separation.signedPhase, v,
            Hilbert16.Separation.atHeight_signedHeight] using this
        intro u hlu
        have hj₀u : j₀ ≤ u := hj₀l.trans hlu
        have h0u := Hilbert16.Separation.signedPhase_nonnegative T.geometry hv_mem hj₀u h0 he1.le
        have h0u' : 0 ≤ lateralSign sign * ((T.geometry.determination sign j₀).logarithm u z).im := by
          simpa only [Hilbert16.Separation.signedPhase, v,
            Hilbert16.Separation.atHeight_signedHeight] using h0u
        have hul_le : lateralSign sign * ((T.geometry.determination sign j₀).logarithm u z).im ≤
            lateralSign sign * ((T.geometry.determination sign j₀).logarithm l z).im := by
          rcases lt_or_eq_of_le hlu with hlu_lt | rfl
          · have hgap := T.geometry.angular_gap sign j₀ l u z hj₀l hlu_lt hz₀
            have hrate := T.geometry.real_rate_order sign j₀ l u z.re hz₀.1 hlu_lt
            have habs_v : |z.im| = v := by
              have h1 : |z.im| = |v| := by cases sign <;> simp [v, signedHeight, lateralSign]
              rw [h1, abs_of_nonneg h0]
            have hpay : T.geometry.error.value z.re * |z.im| *
                (T.path.rate l z.re - T.path.rate u z.re) ≤
                v * (T.path.rate l z.re - T.path.rate u z.re) := by
              rw [habs_v]
              have hdiff_nn : 0 ≤ v * (T.path.rate l z.re - T.path.rate u z.re) :=
                mul_nonneg h0 (sub_nonneg.mpr hrate.le)
              nlinarith [he1.le]
            cases sign <;>
              simp only [v, signedHeight, lateralSign, Bool.false_eq_true, ↓reduceIte,
                Complex.sub_im, one_mul, neg_one_mul] at hgap hpay ⊢ <;>
              linarith [(abs_le.mp hgap).1, (abs_le.mp hgap).2]
          · exact le_rfl
        exact ⟨h0u', hul_le, hφl_lt⟩
      · push Not at hgood
        have hj1_lt : j₀.val + 1 < m := by
          have := l.isLt; have := Fin.lt_def.mp hj₀_lt; omega
        let j1 : Fin m := ⟨j₀.val + 1, hj1_lt⟩
        have hz1 : z ∈ (T.geometry.room sign j1).domain := by
          by_cases hside : signedHeight sign z ≤ (T.geometry.room sign j₀).side z.re
          · have hcol := (T.geometry.room sign j₀).collar_positive z.re hz₀.1
            have hfr : z ∈ (T.geometry.room sign j₀).fringe := ⟨hz₀, by linarith, hside⟩
            exact T.geometry.fringe_overlap sign j₀ hj1_lt hfr
          · push Not at hside
            obtain ⟨hup, hsw⟩ := hT.2.1 sign j₀ z.re hz₀.1
            exact mem_nextRoom_of_aboveSide T.geometry hj1_lt hz₀ hside hup hsw
              (hgap0 j₀ j1 (Fin.lt_def.mpr (by simp [j1])))
        exact ih j1 (by simp only [j1]; omega)
          (Fin.le_def.mpr (by have := Fin.lt_def.mp hj₀_lt; simp only [j1]; omega)) hz1
  exact main (l.val - j.val) j rfl hjl hz

theorem band_room_phases_neg_height {R : PacketRequest m n k b}
    {E : FlagChartExtension D} {T : PacketTest F n b R} (hT : ChartTestRooms E T)
    {sign : Bool} {j l : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hneg : signedHeight sign z < 0)
    (he : T.geometry.error.value z.re ≤ 1 / 10) :
    ∀ u : Fin m, l ≤ u →
      0 ≤ lateralSign (!sign) * ((T.geometry.determination sign j).logarithm u z).im ∧
      lateralSign (!sign) * ((T.geometry.determination sign j).logarithm u z).im ≤
        lateralSign (!sign) * ((T.geometry.determination sign j).logarithm l z).im ∧
      lateralSign (!sign) * ((T.geometry.determination sign j).logarithm l z).im <
        Real.pi / 2 := by
  have hj0 : j.val = 0 := by
    by_contra hne
    exact absurd (Hilbert16.Separation.signedHeight_positive_of_nonroot T.geometry
      (Nat.pos_of_ne_zero hne) hz) (not_lt.mpr hneg.le)
  have hj_le : ∀ w : Fin m, j ≤ w := fun w => Fin.le_def.mpr (by omega)
  have hlow := hT.2.2.2 sign j hj0 z.re hz.1
  have hrate_j := T.geometry.rates_positive sign j z.re hz.1
  let v' : ℝ := -signedHeight sign z
  have hv'_pos : 0 < v' := by dsimp [v']; linarith
  have hv'_le : v' * T.path.rate j z.re ≤ 1 := by
    have h1 : v' ≤ 1 / T.path.rate j z.re := by dsimp [v']; linarith [hz.2.1]
    calc v' * T.path.rate j z.re
      _ ≤ (1 / T.path.rate j z.re) * T.path.rate j z.re :=
          mul_le_mul_of_nonneg_right h1 hrate_j.le
      _ = 1 := by field_simp [hrate_j.ne']
  have habs_im : |z.im| = v' := by
    have h1 : |z.im| = |signedHeight sign z| := by
      cases sign <;> simp [signedHeight, lateralSign]
    rw [h1, abs_of_neg hneg]
  have hls_im : lateralSign (!sign) * z.im = v' := by
    cases sign <;> simp [v', signedHeight, lateralSign]
  have hbound_each : ∀ w : Fin m,
      0 ≤ lateralSign (!sign) * ((T.geometry.determination sign j).logarithm w z).im ∧
      lateralSign (!sign) * ((T.geometry.determination sign j).logarithm w z).im < Real.pi / 2 := by
    intro w
    have him := T.geometry.angular_imaginary sign j w z (hj_le w) hz
    have hstart_w : (T.geometry.room sign w).start < z.re := by
      have hu := hz.1; rwa [T.geometry.common_start] at hu ⊢
    have hrate_w := T.geometry.rates_positive sign w z.re hstart_w
    have hrate_le : T.path.rate w z.re ≤ T.path.rate j z.re := by
      rcases eq_or_lt_of_le (hj_le w) with hjeq | hjlt
      · subst hjeq; exact le_rfl
      · exact (T.geometry.real_rate_order sign j j w z.re hz.1 hjlt).le
    have hprod_le : v' * T.path.rate w z.re ≤ 1 := by
      calc v' * T.path.rate w z.re
        _ ≤ v' * T.path.rate j z.re := mul_le_mul_of_nonneg_left hrate_le hv'_pos.le
        _ ≤ 1 := hv'_le
    rw [habs_im] at him
    have h1 : |lateralSign (!sign) * ((T.geometry.determination sign j).logarithm w z).im -
        v' * T.path.rate w z.re| ≤
        T.geometry.error.value z.re * v' * T.path.rate w z.re := by
      have hl_abs : |lateralSign (!sign)| = 1 := by cases sign <;> simp [lateralSign]
      calc |lateralSign (!sign) * ((T.geometry.determination sign j).logarithm w z).im -
            v' * T.path.rate w z.re|
        _ = |lateralSign (!sign) * (((T.geometry.determination sign j).logarithm w z).im -
            z.im * T.path.rate w z.re)| := by rw [← hls_im]; ring_nf
        _ = |lateralSign (!sign)| * |((T.geometry.determination sign j).logarithm w z).im -
            z.im * T.path.rate w z.re| := abs_mul _ _
        _ = |((T.geometry.determination sign j).logarithm w z).im -
            z.im * T.path.rate w z.re| := by rw [hl_abs, one_mul]
        _ ≤ T.geometry.error.value z.re * v' * T.path.rate w z.re := him
    have hvw_pos : 0 < v' * T.path.rate w z.re := mul_pos hv'_pos hrate_w
    have herr_pay : T.geometry.error.value z.re * v' * T.path.rate w z.re ≤
        (1 / 10) * (v' * T.path.rate w z.re) := by
      nlinarith
    have hpi : (11 / 10 : ℝ) < Real.pi / 2 := by
      have hsin_le : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x := by
        intro x hx
        have hmono : MonotoneOn (fun t : ℝ => t - Real.sin t) (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
          · exact (continuous_id.sub Real.continuous_sin).continuousOn
          · exact (differentiable_id.sub Real.differentiable_sin).differentiableOn.mono
              interior_subset
          · intro t _
            have hd : HasDerivAt (fun u : ℝ => u - Real.sin u) (1 - Real.cos t) t :=
              (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
            rw [hd.deriv]
            linarith [Real.cos_le_one t]
        have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
        simp only [Real.sin_zero, sub_zero] at h0
        linarith
      have hcos_ge : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
        intro x hx
        have hmono : MonotoneOn (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
          · exact (Real.continuous_cos.sub
              (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
          · exact (Real.differentiable_cos.sub
              ((differentiable_const (1 : ℝ)).sub
                ((differentiable_pow 2).div_const 2))).differentiableOn.mono interior_subset
          · intro t ht
            have hd : HasDerivAt (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2))
                (-Real.sin t - (0 - (2 * t ^ (2 - 1) * 1) / 2)) t :=
              (Real.hasDerivAt_cos t).sub
                ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id t).pow 2).div_const 2))
            rw [hd.deriv]
            have hst := hsin_le t (Set.mem_Ici.mp (interior_subset ht))
            linarith
        have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
        simp only [Real.cos_zero] at h0
        norm_num at h0
        linarith
      have hpi2_nn : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      have hc := hcos_ge (Real.pi / 2) hpi2_nn
      rw [Real.cos_pi_div_two] at hc
      nlinarith [Real.pi_pos]
    exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  intro u hlu
  refine ⟨(hbound_each u).1, ?_, (hbound_each l).2⟩
  rcases lt_or_eq_of_le hlu with hlu_lt | rfl
  · have hgap := T.geometry.angular_gap sign j l u z (hj_le l) hlu_lt hz
    rw [habs_im] at hgap
    have hrate_ord := T.geometry.real_rate_order sign j l u z.re hz.1 hlu_lt
    have hl_abs : |lateralSign (!sign)| = 1 := by cases sign <;> simp [lateralSign]
    have h1 : |(lateralSign (!sign) * ((T.geometry.determination sign j).logarithm l z).im -
          lateralSign (!sign) * ((T.geometry.determination sign j).logarithm u z).im) -
          v' * (T.path.rate l z.re - T.path.rate u z.re)| ≤
        T.geometry.error.value z.re * v' * (T.path.rate l z.re - T.path.rate u z.re) := by
      calc |(lateralSign (!sign) * ((T.geometry.determination sign j).logarithm l z).im -
            lateralSign (!sign) * ((T.geometry.determination sign j).logarithm u z).im) -
            v' * (T.path.rate l z.re - T.path.rate u z.re)|
        _ = |lateralSign (!sign) *
            (((T.geometry.determination sign j).logarithm l z -
              (T.geometry.determination sign j).logarithm u z).im -
              z.im * (T.path.rate l z.re - T.path.rate u z.re))| := by
            rw [← hls_im, Complex.sub_im]; ring_nf
        _ = |lateralSign (!sign)| *
            |((T.geometry.determination sign j).logarithm l z -
              (T.geometry.determination sign j).logarithm u z).im -
              z.im * (T.path.rate l z.re - T.path.rate u z.re)| := abs_mul _ _
        _ = |((T.geometry.determination sign j).logarithm l z -
              (T.geometry.determination sign j).logarithm u z).im -
              z.im * (T.path.rate l z.re - T.path.rate u z.re)| := by rw [hl_abs, one_mul]
        _ ≤ T.geometry.error.value z.re * v' * (T.path.rate l z.re - T.path.rate u z.re) := hgap
    have hdiff_pos : 0 < v' * (T.path.rate l z.re - T.path.rate u z.re) :=
      mul_pos hv'_pos (sub_pos.mpr hrate_ord)
    have herr_pay : T.geometry.error.value z.re * v' * (T.path.rate l z.re - T.path.rate u z.re) ≤
        (1 / 10) * (v' * (T.path.rate l z.re - T.path.rate u z.re)) := by
      nlinarith
    linarith [(abs_le.mp h1).1]
  · exact le_rfl

theorem chart_primary_signed_im_nonneg_local (c : Space m) (l : Fin m)
    (hcl : 0 < c l) (hlow : ∀ u, u < l → c u = 0)
    (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {R : PacketRequest m n k b} (E : FlagChartExtension D) (T : PacketTest F n b R),
        ChartTestRooms E T → dominanceSideWeight c l ≤ T.geometry.sideWeight →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j ≤ l → z ∈ (T.geometry.room sign j).domain →
          H.Ready T.path z.re →
          0 ≤ lateralSign (effectiveLateralSign sign z) *
            (∑ u : Fin m, (c u : ℂ) * flagScales E (T.input z) u).im := by
  let K_rat : ℝ := ∑ v : Fin m, |if v = l then 0 else c v / c l|
  have hK_nn : 0 ≤ K_rat := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨Hr, hHr, hrat⟩ := chart_ratio_dominance (n := n) (b := b) (C := D) l K_rat hK_nn ε
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, ∀ u ≥ u₁, ε.value u ≤ 1 / 10 :=
    Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m :=
    ⟨Hr.comparisons ++ (.logarithm last, Real.exp u₁) :: allGapComparisons m 0⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp only [H, List.mem_append, List.mem_cons] at he
    rcases he with he1 | rfl | he_gap
    · exact hHr e he1
    · exact Or.inl ⟨last, rfl⟩
    · obtain ⟨a', b', hab, rfl⟩ := mem_allGapComparisons.mp he_gap
      exact Or.inr ⟨a', b', hab, rfl⟩
  intro R E T hT hw herr sign j z hjl hz hr
  have hr_Hr : Hr.Ready T.path z.re := fun e he => hr e (by simp [H, he])
  have hstart : T.path.start < z.re := by
    have h1 := hz.1; rw [T.geometry.common_start] at h1
    exact lt_of_le_of_lt T.geometry.path_start h1
  have hlast : T.path.smallestNode = last := by
    apply Fin.ext; have := T.path.smallest_last; simp only [last]; omega
  have hu₁_le : u₁ ≤ z.re := by
    have h2 := hr (.logarithm last, Real.exp u₁) (by simp [H])
    change Real.exp u₁ ≤ T.path.referenceLog last z.re at h2
    rwa [← hlast, T.path.smallest_log z.re hstart, Real.exp_le_exp] at h2
  have he10 : T.geometry.error.value z.re ≤ 1 / 10 := (herr z.re).trans (hu₁ z.re hu₁_le)
  have hgap0 : ∀ a' b' : Fin m, a' < b' →
      T.path.referenceLog b' z.re ≤ T.path.referenceLog a' z.re := by
    intro a' b' hab
    have hin : (gapExpression a' b', (0 : ℝ)) ∈ allGapComparisons m 0 :=
      mem_allGapComparisons.mpr ⟨a', b', hab, rfl⟩
    have h3 := hr (gapExpression a' b', 0) (by simp [H, hin])
    change 0 ≤ T.path.referenceLog a' z.re + -1 * T.path.referenceLog b' z.re at h3
    linarith
  have hw_K : K_rat ≤ T.geometry.sideWeight := by
    unfold dominanceSideWeight at hw
    linarith
  by_cases h0 : 0 ≤ signedHeight sign z
  · have heff : effectiveLateralSign sign z = sign := by
      unfold effectiveLateralSign; exact ite_eq_left h0
    rw [heff]
    obtain ⟨j', hj'l, hz', hph⟩ := band_room_phases_nonneg_height hT hjl hz h0 he10 hgap0
    have hbg' := hT.1 sign j' z hz'
    have hsum_eq : (∑ u : Fin m, (c u : ℂ) * flagScales E (T.input z) u) =
        ∑ u : Fin m, (c u : ℂ) *
          Complex.exp ((T.geometry.determination sign j').logarithm u z) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [flagScales_input_eq_scale E T hz' hbg' u, BandDetermination.scale]
    rw [hsum_eq]
    refine primary_signed_im_nonneg_of_phases c l hcl hlow sign
      (fun u => (T.geometry.determination sign j').logarithm u z) hph fun u hlu => ?_
    have h1 := hrat E T hT hw_K (fun u _ => herr u) sign j' z hj'l hz' hr_Hr u hlu
    rwa [flagScales_input_eq_scale E T hz' hbg' u, flagScales_input_eq_scale E T hz' hbg' l] at h1
  · push Not at h0
    have heff : effectiveLateralSign sign z = !sign := by
      unfold effectiveLateralSign; exact ite_eq_right (not_le.mpr h0)
    rw [heff]
    have hph := band_room_phases_neg_height (l := l) hT hz h0 he10
    have hbg := hT.1 sign j z hz
    have hsum_eq : (∑ u : Fin m, (c u : ℂ) * flagScales E (T.input z) u) =
        ∑ u : Fin m, (c u : ℂ) *
          Complex.exp ((T.geometry.determination sign j).logarithm u z) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [flagScales_input_eq_scale E T hz hbg u, BandDetermination.scale]
    rw [hsum_eq]
    refine primary_signed_im_nonneg_of_phases c l hcl hlow (!sign)
      (fun u => (T.geometry.determination sign j).logarithm u z) hph fun u hlu => ?_
    have h1 := hrat E T hT hw_K (fun u _ => herr u) sign j z hjl hz hr_Hr u hlu
    rwa [flagScales_input_eq_scale E T hz hbg u, flagScales_input_eq_scale E T hz hbg l] at h1

theorem chargeBaseShift_leading_local (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) :
    let i := additiveOuterLeadNode hmodel G
    0 < chargeBaseShift hmodel G i ∧
      chargeBaseShift hmodel G i = additiveOuterLeadCoeff hmodel G ∧
      ∀ u : Fin m, u < i → chargeBaseShift hmodel G u = 0 := by
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  have hA0 : 0 < P1.coefficient i := additiveOuterLeadCoeff_pos hmodel G
  have hP1_low : ∀ u, u < i → P1.coefficient u = 0 :=
    (Classical.choose_spec P1.positive_leading).2
  unfold chargeBaseShift
  dsimp only
  cases hc : G.clockExpression 0 with
  | ordinary _ =>
      exact ⟨hA0, rfl, hP1_low⟩
  | primary r0 =>
      let P0 := G.primary r0
      have hil : i < primaryLead P0 := (inner_retirement_order_local hmodel G hc).1
      have hP0_low : ∀ u, u < primaryLead P0 → P0.coefficient u = 0 :=
        (Classical.choose_spec P0.positive_leading).2
      have hP0_i : P0.coefficient i = 0 := hP0_low i hil
      refine ⟨?_, ?_, fun u hui => ?_⟩
      · change 0 < P1.coefficient i - P0.coefficient i
        rw [hP0_i, sub_zero]
        exact hA0
      · change P1.coefficient i - P0.coefficient i = P1.coefficient i
        rw [hP0_i, sub_zero]
      · change P1.coefficient u - P0.coefficient u = 0
        rw [hP1_low u hui, hP0_low u (lt_trans hui hil), sub_zero]

theorem clockDiff_eq_chargeBaseShift_sum_local (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    chartClock1Val G x - chartClock0Val G x =
      (∑ u : Fin m, (chargeBaseShift hmodel G u : ℂ) *
        flagScales (additiveChartExtension G) x u) +
      (chartClock1Ord G (complexOrdinaryPart x) - chartClock0Ord G (complexOrdinaryPart x)) := by
  rw [chartClock1Val_eq_sum, chartClock0Val_eq_sum]
  have h1 : G.clockExpression 1 = .primary (additiveOuterPrimaryIndex hmodel G) :=
    additiveMap_clockExpression_one hmodel G
  rw [h1]
  unfold chargeBaseShift
  cases hc : G.clockExpression 0 with
  | ordinary v =>
      simp only [clockCoefficients_local, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
        Finset.sum_const_zero, zero_add]
      ring
  | primary r0 =>
      simp only [clockCoefficients_local, Pi.sub_apply, Complex.ofReal_sub, sub_mul,
        Finset.sum_sub_distrib]
      ring

theorem additiveGeomPresentation_coverage (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (W_work : PacketRequest m n k b)
    (hord_ball : ∀ (T : PacketTest F n b W_work) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈ Metric.ball (complexify b) (additiveOrdRadius X G))
    (hW_pres : ∀ t : Fin (additiveGeomPresentation hmodel X G).count,
      dominanceSideWeight ((additiveGeomPresentation hmodel X G).exponent t)
        ⟨flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent t),
          flagFirstIndex_lt_of_pos_local
            ((additiveGeomPresentation hmodel X G).exponent_positive t)⟩ ≤
      W_work.minimumSideWeight)
    (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W_work, ChartTestRooms (additiveChartExtension G) T →
        T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          T.input z ∈ (additiveGeomPresentation hmodel X G).extractDomain j.val := by
  let P := additiveGeomPresentation hmodel X G
  let r_ord := additiveOrdRadius X G
  have hr_ord : 0 < r_ord := additiveOrdRadius_pos X G
  let K_ord : Set (ComplexSpace n) := Metric.closedBall (complexify b) r_ord
  have hK_compact : IsCompact K_ord := isCompact_closedBall (complexify b) r_ord
  have hK_sub_geom : K_ord ⊆ additiveGeomOrdDomain X G := by
    intro w hw
    rw [Metric.mem_closedBall] at hw
    unfold additiveGeomOrdDomain
    rw [Metric.mem_ball]
    linarith
  have hcont_sum : ContinuousOn (fun w : ComplexSpace n => ∑ t : Fin P.count, ‖P.factor t w‖) K_ord :=
    continuousOn_finsetSum Finset.univ fun t _ =>
      continuous_norm.comp_continuousOn ((P.factor_analytic t).continuousOn.mono hK_sub_geom)
  obtain ⟨K₁, hK₁_mem⟩ := hK_compact.exists_bound_of_continuousOn hcont_sum
  have hK₁ : ∀ (T : PacketTest F n b W_work) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain → ∀ t, ‖P.factor t (T.ordinary.value z)‖ ≤ K₁ := by
    intro T sign j z hz t
    have hw_in : T.ordinary.value z ∈ K_ord :=
      Metric.ball_subset_closedBall (hord_ball T sign j z hz)
    have hsum_le : ∑ s : Fin P.count, ‖P.factor s (T.ordinary.value z)‖ ≤ K₁ := by
      have h1 := hK₁_mem (T.ordinary.value z) hw_in
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h1
      exact h1
    exact (Finset.single_le_sum (f := fun s => ‖P.factor s (T.ordinary.value z)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ t)).trans hsum_le
  have hzero_in_room : ∀ w ∈ K_ord, ((0 : Fin P.count → ℂ), w) ∈ P.room := by
    intro w hw
    have hw_geom : w ∈ additiveGeomOrdDomain X G := hK_sub_geom hw
    have htarget := additiveGeomOrdDomain_subset_target X G hw_geom
    have hθQ : ‖additiveThetaQ hmodel G (0, w)‖ < 1 / 16 := by
      have hz0 : additiveThetaQ hmodel G (0, w) = 0 := by simp [additiveThetaQ]
      rw [hz0, norm_zero]; norm_num
    have hθq : ‖additiveThetaInner G (0, w)‖ < 1 / 16 := by
      have hz0 : additiveThetaInner G (0, w) = 0 := by
        unfold additiveThetaInner
        cases G.clockExpression 0 <;> simp
      rw [hz0, norm_zero]; norm_num
    refine ⟨hw_geom, hθQ, hθq, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (half_pos X.radius_positive)]
    intro idx
    unfold additiveSmallArgs
    cases hc : G.clockExpression 0 with
    | primary r0 =>
        fin_cases idx <;> simp [half_pos X.radius_positive]
    | ordinary v =>
        have hord_t := htarget.2.2.2.2
        rw [hc] at hord_t
        have hrb_lt : ‖chargePower X.denominator (-1) (v.value b : ℂ) *
            Complex.log (v.value b : ℂ)‖ < X.radius / 2 := by
          have hx0 : chartPointWithOrdinary D b ∈ D.domain :=
            chartPointWithOrdinary_mem_domain D.ordinary_contains
          have hclk := real_clocks_mem_clockRoom X G hx0 true
          have hev0 : (G.clockExpression 0).eval (chartPointWithOrdinary D b) = v.value b := by
            rw [hc]; simp [ClockExpression.eval, chartPointWithOrdinary_ordinary]
          rw [hev0] at hclk
          have harg := X.arguments_mem true _ _ hclk
          rw [Metric.mem_ball, dist_zero_right] at harg
          have h4 := norm_le_pi_norm
            (chargeArguments X.denominator (v.value b : ℂ)
              ((G.clockExpression 1).eval (chartPointWithOrdinary D b))) (4 : Fin 5)
          change ‖chargePower X.denominator (-1) (v.value b : ℂ) * Complex.log (v.value b : ℂ)‖ ≤ _ at h4
          exact lt_of_le_of_lt h4 harg
        fin_cases idx
        · simp [half_pos X.radius_positive]
        · simp [half_pos X.radius_positive]
        · simp [half_pos X.radius_positive]
        · simp [half_pos X.radius_positive]
        · change ‖chargePower X.denominator (-1) (chartClock0Ord G w) *
              Complex.log (chartClock0Ord G w)‖ < X.radius / 2
          linarith [hord_t.2.2]
  let r_fn : K_ord → ℝ := fun w =>
    (Metric.isOpen_iff.mp P.room_open (0, w.1) (hzero_in_room w.1 w.2)).choose
  have hr_pos : ∀ w : K_ord, 0 < r_fn w := fun w =>
    (Metric.isOpen_iff.mp P.room_open (0, w.1) (hzero_in_room w.1 w.2)).choose_spec.1
  have hr_ball : ∀ w : K_ord, Metric.ball ((0 : Fin P.count → ℂ), w.1) (r_fn w) ⊆ P.room :=
    fun w => (Metric.isOpen_iff.mp P.room_open (0, w.1) (hzero_in_room w.1 w.2)).choose_spec.2
  have hcov_all : K_ord ⊆ ⋃ w : K_ord, Metric.ball w.1 (r_fn w / 2) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩
  obtain ⟨F_cov, hF_sub⟩ := hK_compact.elim_finite_subcover
    (fun w : K_ord => Metric.ball w.1 (r_fn w / 2))
    (fun _ => Metric.isOpen_ball) hcov_all
  have hb_in_K : complexify b ∈ K_ord := Metric.mem_closedBall_self hr_ord.le
  obtain ⟨w_b, hw_bF, -⟩ := Set.mem_iUnion₂.mp (hF_sub hb_in_K)
  have hF_ne : F_cov.Nonempty := ⟨w_b, hw_bF⟩
  let δ : ℝ := (F_cov.inf' hF_ne fun w => r_fn w / 2) / 2
  have hδ_pos : 0 < δ := by
    apply half_pos
    rw [Finset.lt_inf'_iff]
    intro w _
    exact half_pos (hr_pos w)
  have hW_pres' : ∀ t (h : flagFirstIndex (P.exponent t) < m),
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), h⟩ then 0
        else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), h⟩| ≤
        W_work.minimumSideWeight := by
    intro t _
    exact hW_pres t
  obtain ⟨H, hH, hsmall⟩ := presentation_argument_small P W_work K₁ hK₁ hW_pres' M p ε hδ_pos
  refine ⟨H, hH, fun T hT hM hp_buf hp_poly herr sign j z hz hr => ?_⟩
  have hw_ball : T.ordinary.value z ∈ Metric.ball (complexify b) r_ord :=
    hord_ball T sign j z hz
  have hw_K : T.ordinary.value z ∈ K_ord := Metric.ball_subset_closedBall hw_ball
  have hord_eq := complexOrdinaryPart_test_input_local T z
  refine ⟨by rw [hord_eq]; exact hK_sub_geom hw_K, ?_⟩
  have hpt2 : (P.pointAt j.val (T.input z)).2 = T.ordinary.value z := hord_eq
  have hpt1_norm : ‖(P.pointAt j.val (T.input z)).1‖ ≤ δ := by
    rw [pi_norm_le_iff_of_nonneg hδ_pos.le]
    intro t
    classical
    change ‖if P.Early j.val t then (0 : ℂ) else P.argument t (T.input z)‖ ≤ δ
    split_ifs with hearly
    · rw [norm_zero]; exact hδ_pos.le
    · exact hsmall T hT hM hp_buf hp_poly herr sign j z hz hr t hearly
  obtain ⟨w₀, hw₀F, hw₀_dist⟩ := Set.mem_iUnion₂.mp (hF_sub hw_K)
  have hδ_le_r : δ < r_fn w₀ := by
    have hinf_le : F_cov.inf' hF_ne (fun w => r_fn w / 2) ≤ r_fn w₀ / 2 :=
      Finset.inf'_le (fun w => r_fn w / 2) hw₀F
    have hr0 := hr_pos w₀
    dsimp [δ]
    linarith
  apply hr_ball w₀
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨?_, ?_⟩
  · rw [dist_zero_right]
    exact lt_of_le_of_lt hpt1_norm hδ_le_r
  · rw [hpt2]
    exact lt_trans (Metric.mem_ball.mp hw₀_dist) (half_lt_self (hr_pos w₀))

theorem primary_clock_innerRoom_coverage {c : Space m} {l : Fin m}
    (hcl : 0 < c l) (hlow : ∀ u, u < l → c u = 0)
    {ordFn : ComplexSpace n → ℂ} {K_ord_bd : ℝ} (_hK_nn : 0 ≤ K_ord_bd)
    {threshold angle : ℝ} (hangle : 0 < angle)
    (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {R : PacketRequest m n k b} (E : FlagChartExtension D) (T : PacketTest F n b R),
        ChartTestRooms E T → dominanceSideWeight c l ≤ T.geometry.sideWeight →
        T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j ≤ l → z ∈ (T.geometry.room sign j).domain →
          ‖ordFn (T.ordinary.value z)‖ ≤ K_ord_bd →
          H.Ready T.path z.re →
          (∑ u : Fin m, (c u : ℂ) * flagScales E (T.input z) u +
              ordFn (T.ordinary.value z)).re >
            max threshold (K_ord_bd / angle) ∧
          (∑ u : Fin m, (c u : ℂ) * flagScales E (T.input z) u +
              ordFn (T.ordinary.value z)) ∈
            additiveInnerRoom threshold angle (effectiveLateralSign sign z) := by
  obtain ⟨H_dom, hH_dom, hdom⟩ := chart_primary_dominance (C := D) c l hcl hlow M p ε
  obtain ⟨H_im, hH_im, him_nn⟩ := chart_primary_signed_im_nonneg_local (D := D) c l hcl hlow ε
  let B_req : ℝ := max threshold (K_ord_bd / angle) + K_ord_bd + 1
  obtain ⟨T₀, _, hT₀⟩ := exp_div_pow_linear_bound_local (half_pos hcl) le_rfl B_req p
  let H : RateThreshold m := ⟨H_dom.comparisons ++ H_im.comparisons ++ [(.logarithm l, T₀)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp only [H, List.mem_append, List.mem_singleton] at he
    rcases he with (he1 | he2) | rfl
    · exact hH_dom e he1
    · exact hH_im e he2
    · exact Or.inl ⟨l, rfl⟩
  intro R E T hT hw hM hp_buf hp_poly herr sign j z hjl hz hord_bd hr
  have hr_dom : H_dom.Ready T.path z.re := fun e he => hr e (by simp [H, he])
  have hr_im : H_im.Ready T.path z.re := fun e he => hr e (by simp [H, he])
  have hLl_ge : T₀ ≤ T.path.referenceLog l z.re := hr (.logarithm l, T₀) (by simp [H])
  have hbg := hT.1 sign j z hz
  have hsum_eq : (∑ u : Fin m, (c u : ℂ) * flagScales E (T.input z) u) =
      ∑ u : Fin m, (c u : ℂ) * (T.geometry.determination sign j).scale u z := by
    apply Finset.sum_congr rfl; intro u _; rw [flagScales_input_eq_scale E T hz hbg u]
  have h_dom := hdom E T hT hw hM hp_buf hp_poly herr sign j z hjl hz hr_dom
  let Ll := T.path.referenceLog l z.re
  have hLl_pos := T.geometry.reference_positive sign j l z.re hz.1
  have hpow : (1 + Ll) ^ T.geometry.bufferPower ≤ (1 + Ll) ^ p :=
    pow_le_pow_right₀ (by linarith) hp_buf
  have hquot : Real.exp Ll / (1 + Ll) ^ p ≤ Real.exp Ll / (1 + Ll) ^ T.geometry.bufferPower :=
    div_le_div_of_nonneg_left (Real.exp_pos Ll).le (pow_pos (by linarith) _) hpow
  have hZl : Real.exp Ll / (1 + Ll) ^ p ≤ ((T.geometry.determination sign j).scale l z).re :=
    hquot.trans (T.geometry.retained_buffer sign j l z hjl hz)
  have hS_re : (c l / 2) * (Real.exp Ll / (1 + Ll) ^ p) ≤
      (∑ u : Fin m, (c u : ℂ) * flagScales E (T.input z) u).re := by
    rw [hsum_eq]
    exact (mul_le_mul_of_nonneg_left hZl (half_pos hcl).le).trans h_dom
  have hlin := hT₀ Ll hLl_ge
  rw [zero_mul, zero_add] at hlin
  have hord_re : -K_ord_bd ≤ (ordFn (T.ordinary.value z)).re := by
    have h1 := (Complex.abs_re_le_norm _).trans hord_bd
    exact (abs_le.mp h1).1
  set q_val := (∑ u : Fin m, (c u : ℂ) * flagScales E (T.input z) u) + ordFn (T.ordinary.value z)
  have hq_re_gt : max threshold (K_ord_bd / angle) < q_val.re := by
    have hre_add : q_val.re =
        (∑ u : Fin m, (c u : ℂ) * flagScales E (T.input z) u).re +
          (ordFn (T.ordinary.value z)).re := Complex.add_re _ _
    dsimp [B_req] at hlin
    linarith
  have him_sum := him_nn E T hT hw herr sign j z hjl hz hr_im
  let upper := effectiveLateralSign sign z
  have hord_im : -K_ord_bd ≤ lateralSign upper * (ordFn (T.ordinary.value z)).im := by
    have h1 : |lateralSign upper * (ordFn (T.ordinary.value z)).im| ≤ K_ord_bd := by
      have hl_abs : |lateralSign upper| = 1 := by cases upper <;> simp [lateralSign]
      rw [abs_mul, hl_abs, one_mul]
      exact (Complex.abs_im_le_norm _).trans hord_bd
    exact (abs_le.mp h1).1
  have h_ang : -(angle * q_val.re) < (if upper then q_val.im else -q_val.im) := by
    rw [if_im_eq_lateralSign_mul_im, Complex.add_im, mul_add]
    have hgt_div : K_ord_bd / angle < q_val.re := lt_of_le_of_lt (le_max_right _ _) hq_re_gt
    have hgt_mul : K_ord_bd < angle * q_val.re := by
      have h1 := (div_lt_iff₀ hangle).mp hgt_div
      linarith
    linarith [_hK_nn]
  exact ⟨hq_re_gt, lt_of_le_of_lt (le_max_left _ _) hq_re_gt, h_ang⟩

theorem centralClockRoom_coverage (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (W_work : PacketRequest m n k b)
    (hord_target : ∀ (T : PacketTest F n b W_work) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ additiveOrdTarget X G)
    (hw_outer : dominanceSideWeight (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient
      (additiveOuterLeadNode hmodel G) ≤ W_work.minimumSideWeight)
    (hw_charge : dominanceSideWeight (chargeBaseShift hmodel G)
      (additiveOuterLeadNode hmodel G) ≤ W_work.minimumSideWeight)
    (hw_inner : ∀ r0 : Fin G.primaryCount, G.clockExpression 0 = .primary r0 →
      dominanceSideWeight (G.primary r0).coefficient (primaryLead (G.primary r0)) ≤
        W_work.minimumSideWeight)
    (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W_work, ChartTestRooms (additiveChartExtension G) T →
        T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j ≤ additiveOuterLeadNode hmodel G →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          (chartClock0Val G (T.input z), chartClock1Val G (T.input z)) ∈
            additiveAClockRoom X.threshold X.slope X.angle (effectiveLateralSign sign z) := by
  let E := additiveChartExtension G
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  let A0 := additiveOuterLeadCoeff hmodel G
  have hA0 : 0 < A0 := additiveOuterLeadCoeff_pos hmodel G
  have hP1_low : ∀ u, u < i → P1.coefficient u = 0 :=
    (Classical.choose_spec P1.positive_leading).2
  let K_q_ord : ℝ := |(clockOrdinaryPart_local (G.clockExpression 0)) b| + 1
  let K_Q_ord : ℝ := |(clockOrdinaryPart_local (G.clockExpression 1)) b| + 1
  have hKq_nn : 0 ≤ K_q_ord := by dsimp [K_q_ord]; positivity
  have hKQ_nn : 0 ≤ K_Q_ord := by dsimp [K_Q_ord]; positivity
  obtain ⟨H_Q_in, hH_Q_in, hQ_in⟩ := primary_clock_innerRoom_coverage (D := D)
    (ordFn := chartClock1Ord G) hA0 hP1_low hKQ_nn X.angle_positive
    (threshold := max X.threshold 1) M p ε
  obtain ⟨hcb_pos, hcb_eq, hcb_low⟩ := chargeBaseShift_leading_local hmodel G
  obtain ⟨H_chg, hH_chg, hchg_dom⟩ := chart_primary_dominance (C := D)
    (chargeBaseShift hmodel G) i hcb_pos hcb_low M p ε
  let C_Q_norm : ℝ := (∑ u : Fin m, |P1.coefficient u|) * Real.exp 1
  have hCQ_nn : 0 ≤ C_Q_norm := by dsimp [C_Q_norm]; positivity
  let B_slope : ℝ := |X.slope| * Real.log (C_Q_norm + K_Q_ord + 1) + K_Q_ord + K_q_ord + 1
  obtain ⟨T_sl, _, hT_sl⟩ := exp_div_pow_linear_bound_local
    (half_pos hcb_pos) (abs_nonneg X.slope) B_slope p
  obtain ⟨hg₁_nn, hmod_low⟩ := chart_primary_modulus_lower_local (F := F) (n := n) (b := b)
    P1.coefficient i hA0 hP1_low
  let g₁ : ℝ := Real.log (1 + 2 * Real.exp 2 * (∑ u : Fin m, |P1.coefficient u|) / P1.coefficient i)
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, ∀ u ≥ u₁, ε.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds zero_lt_one))
  have hm : 0 < m := additiveMap_nodes_pos hmodel G
  let last : Fin m := ⟨m - 1, by omega⟩
  cases hc0 : G.clockExpression 0 with
  | ordinary v =>
      let T_mod : ℝ := Real.log (1 + (4 * K_q_ord + K_Q_ord + 1) / ((A0 / 2) * Real.exp (-1)))
      let H : RateThreshold m :=
        ⟨H_Q_in.comparisons ++ H_chg.comparisons ++
          (.logarithm i, max T_sl T_mod) :: (.logarithm last, Real.exp u₁) ::
          allGapComparisons m g₁⟩
      refine ⟨H, ?_, ?_⟩
      · intro e he
        simp only [H, List.mem_append, List.mem_cons] at he
        rcases he with (he1 | he2) | rfl | rfl | he_gap
        · exact hH_Q_in e he1
        · exact hH_chg e he2
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inl ⟨last, rfl⟩
        · obtain ⟨a', b', hab, rfl⟩ := mem_allGapComparisons.mp he_gap
          exact Or.inr ⟨a', b', hab, rfl⟩
      intro T hT hM hp_buf hp_poly herr sign j z hji hz hr
      have htarget := hord_target T sign j z hz
      have hord_eq := complexOrdinaryPart_test_input_local T z
      have hbg := hT.1 sign j z hz
      have hQ_ord_le : ‖chartClock1Ord G (T.ordinary.value z)‖ ≤ K_Q_ord := htarget.2.2.2.1.le
      have hq_ord_le : ‖chartClock0Ord G (T.ordinary.value z)‖ ≤ K_q_ord := htarget.2.2.1.le
      have hQ_val_eq : chartClock1Val G (T.input z) =
          (∑ u : Fin m, (P1.coefficient u : ℂ) * flagScales E (T.input z) u) +
            chartClock1Ord G (T.ordinary.value z) := by
        rw [chartClock1Val_eq_sum, additiveMap_clockExpression_one hmodel G, hord_eq]
        rfl
      have hq_val_eq : chartClock0Val G (T.input z) = chartClock0Ord G (T.ordinary.value z) := by
        rw [chartClock0Val_ordinary G hc0, hord_eq]
      obtain ⟨hQ_re_gt, _, hQ_ang⟩ := hQ_in E T hT (hw_outer.trans T.side_weight_guard)
        hM hp_buf hp_poly herr sign j z hji hz hQ_ord_le
        (fun e he => hr e (by simp [H, he]))
      rw [← hQ_val_eq] at hQ_re_gt hQ_ang
      -- Inner clock room from additiveOrdTarget:
      have hord_v := htarget.2.2.2.2
      rw [hc0] at hord_v
      obtain ⟨hth_b, hvpos, -⟩ := ordinary_innerClock_mem_innerRoom X G hc0 D.ordinary_contains
      have hq_re : X.threshold < (chartClock0Val G (T.input z)).re := by
        rw [hq_val_eq]; linarith [hord_v.1]
      have hq_ang : -(X.angle * (chartClock0Val G (T.input z)).re) <
          (if effectiveLateralSign sign z then (chartClock0Val G (T.input z)).im
            else -(chartClock0Val G (T.input z)).im) := by
        rw [hq_val_eq]
        have him_lt : |(chartClock0Ord G (T.ordinary.value z)).im| <
            X.angle * (chartClock0Ord G (T.ordinary.value z)).re := by
          have hre_pos : 0 < (chartClock0Ord G (T.ordinary.value z)).re := by
            have := X.threshold_large; linarith [hord_v.1]
          have hmin_lt : min (X.angle / 2) (1 / 8) < X.angle :=
            lt_of_le_of_lt (min_le_left _ _) (half_lt_self X.angle_positive)
          exact lt_trans hord_v.2.1 (mul_lt_mul_of_pos_right hmin_lt hre_pos)
        cases effectiveLateralSign sign z <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;>
          linarith [neg_abs_le (chartClock0Ord G (T.ordinary.value z)).im,
            le_abs_self (chartClock0Ord G (T.ordinary.value z)).im]
      -- Readiness for error, gaps, and logarithm i:
      have hLi_ge : max T_sl T_mod ≤ T.path.referenceLog i z.re :=
        hr (.logarithm i, max T_sl T_mod) (by simp [H])
      have hstart : T.path.start < z.re := by
        have h1 := hz.1; rw [T.geometry.common_start] at h1
        exact lt_of_le_of_lt T.geometry.path_start h1
      have hlast : T.path.smallestNode = last := by
        apply Fin.ext; have := T.path.smallest_last; simp only [last]; omega
      have hu₁_le : u₁ ≤ z.re := by
        have h2 := hr (.logarithm last, Real.exp u₁) (by simp [H])
        change Real.exp u₁ ≤ T.path.referenceLog last z.re at h2
        rwa [← hlast, T.path.smallest_log z.re hstart, Real.exp_le_exp] at h2
      have herr1 : T.geometry.error.value z.re ≤ 1 := (herr z.re).trans (hu₁ z.re hu₁_le)
      have hgap_g₁ : ∀ u, i < u → g₁ ≤ T.path.referenceLog i z.re - T.path.referenceLog u z.re := by
        intro u hiu
        have hin : (gapExpression i u, g₁) ∈ allGapComparisons m g₁ :=
          mem_allGapComparisons.mpr ⟨i, u, hiu, rfl⟩
        have h3 := hr (gapExpression i u, g₁) (by simp [H, hin])
        change g₁ ≤ T.path.referenceLog i z.re + -1 * T.path.referenceLog u z.re at h3
        linarith
      have hgap0 : ∀ u, i < u → T.path.referenceLog u z.re ≤ T.path.referenceLog i z.re :=
        fun u hiu => by linarith [hgap_g₁ u hiu]
      let Li := T.path.referenceLog i z.re
      have hLi_pos := T.geometry.reference_positive sign j i z.re hz.1
      -- 4 * ‖q‖ < ‖Q‖:
      have hS_Q_low := hmod_low T hji hz herr1 hgap_g₁
      change (A0 / 2) * Real.exp (-1) * Real.exp Li ≤
        ‖∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z‖ at hS_Q_low
      have hQ_norm_low : (A0 / 2) * Real.exp (-1) * Real.exp Li - K_Q_ord ≤
          ‖chartClock1Val G (T.input z)‖ := by
        rw [hQ_val_eq]
        have hsum_eq : (∑ u : Fin m, (P1.coefficient u : ℂ) * flagScales E (T.input z) u) =
            ∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z := by
          apply Finset.sum_congr rfl; intro u _; rw [flagScales_input_eq_scale E T hz hbg u]
        rw [hsum_eq]
        have htri : ‖∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z‖ ≤
            ‖(∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z) +
              chartClock1Ord G (T.ordinary.value z)‖ +
              ‖chartClock1Ord G (T.ordinary.value z)‖ := by
          calc ‖∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z‖
            _ = ‖((∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z) +
                  chartClock1Ord G (T.ordinary.value z)) -
                  chartClock1Ord G (T.ordinary.value z)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        linarith
      have h4q_lt : 4 * ‖chartClock0Val G (T.input z)‖ < ‖chartClock1Val G (T.input z)‖ := by
        have hTmod_le : T_mod ≤ Li := (le_max_right _ _).trans hLi_ge
        have hexp_ge : 1 + (4 * K_q_ord + K_Q_ord + 1) / ((A0 / 2) * Real.exp (-1)) ≤ Real.exp Li := by
          rw [← Real.exp_log (show 0 < 1 + (4 * K_q_ord + K_Q_ord + 1) / ((A0 / 2) * Real.exp (-1))
            by positivity)]
          exact Real.exp_le_exp.mpr hTmod_le
        have hmul_ge : 4 * K_q_ord + K_Q_ord + 1 ≤ (A0 / 2) * Real.exp (-1) * Real.exp Li := by
          have hc_pos : 0 < (A0 / 2) * Real.exp (-1) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hexp_ge hc_pos.le
          have h2 : (A0 / 2) * Real.exp (-1) *
              (1 + (4 * K_q_ord + K_Q_ord + 1) / ((A0 / 2) * Real.exp (-1))) =
              (A0 / 2) * Real.exp (-1) + (4 * K_q_ord + K_Q_ord + 1) := by
            field_simp [hc_pos.ne']
          linarith
        rw [hq_val_eq]
        linarith
      -- slope * log ‖Q‖ < (Q - q).re:
      have hQ_norm_up : ‖chartClock1Val G (T.input z)‖ ≤ (C_Q_norm + K_Q_ord + 1) * Real.exp Li := by
        rw [hQ_val_eq]
        have hsum_eq : (∑ u : Fin m, (P1.coefficient u : ℂ) * flagScales E (T.input z) u) =
            ∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z := by
          apply Finset.sum_congr rfl; intro u _; rw [flagScales_input_eq_scale E T hz hbg u]
        rw [hsum_eq]
        have h1 := chart_primary_norm_le P1.coefficient i hP1_low T hji hz herr1 hgap0
        have hsc : T.path.scale i z.re = Real.exp Li := rfl
        rw [hsc] at h1
        have htri := norm_add_le
          (∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z)
          (chartClock1Ord G (T.ordinary.value z))
        have hexp_ge1 : 1 ≤ Real.exp Li := Real.one_le_exp (by dsimp [Li]; linarith)
        nlinarith
      have hQ_ge1 : 1 ≤ ‖chartClock1Val G (T.input z)‖ := by
        have hre1 : 1 < (chartClock1Val G (T.input z)).re :=
          lt_of_le_of_lt ((le_max_right X.threshold 1).trans (le_max_left _ _)) hQ_re_gt
        exact hre1.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have hlogQ_le : Real.log ‖chartClock1Val G (T.input z)‖ ≤
          Real.log (C_Q_norm + K_Q_ord + 1) + Li := by
        calc Real.log ‖chartClock1Val G (T.input z)‖
          _ ≤ Real.log ((C_Q_norm + K_Q_ord + 1) * Real.exp Li) :=
              Real.log_le_log (by positivity) hQ_norm_up
          _ = Real.log (C_Q_norm + K_Q_ord + 1) + Real.log (Real.exp Li) :=
              Real.log_mul (by positivity) (Real.exp_pos Li).ne'
          _ = Real.log (C_Q_norm + K_Q_ord + 1) + Li := by rw [Real.log_exp]
      have hsl_lhs : X.slope * Real.log ‖chartClock1Val G (T.input z)‖ ≤
          |X.slope| * Li + |X.slope| * Real.log (C_Q_norm + K_Q_ord + 1) := by
        have hlog_nn : 0 ≤ Real.log ‖chartClock1Val G (T.input z)‖ := Real.log_nonneg hQ_ge1
        calc X.slope * Real.log ‖chartClock1Val G (T.input z)‖
          _ ≤ |X.slope| * Real.log ‖chartClock1Val G (T.input z)‖ :=
              mul_le_mul_of_nonneg_right (le_abs_self X.slope) hlog_nn
          _ ≤ |X.slope| * (Real.log (C_Q_norm + K_Q_ord + 1) + Li) :=
              mul_le_mul_of_nonneg_left hlogQ_le (abs_nonneg _)
          _ = |X.slope| * Li + |X.slope| * Real.log (C_Q_norm + K_Q_ord + 1) := by ring
      have hchg_re : (chargeBaseShift hmodel G i / 2) * (Real.exp Li / (1 + Li) ^ p) -
          (K_Q_ord + K_q_ord) ≤
          (chartClock1Val G (T.input z) - chartClock0Val G (T.input z)).re := by
        rw [clockDiff_eq_chargeBaseShift_sum_local hmodel G (T.input z), hord_eq, Complex.add_re]
        have hsum_eq : (∑ u : Fin m, (chargeBaseShift hmodel G u : ℂ) * flagScales E (T.input z) u) =
            ∑ u : Fin m, (chargeBaseShift hmodel G u : ℂ) *
              (T.geometry.determination sign j).scale u z := by
          apply Finset.sum_congr rfl; intro u _; rw [flagScales_input_eq_scale E T hz hbg u]
        rw [hsum_eq]
        have hd := hchg_dom E T hT (hw_charge.trans T.side_weight_guard) hM hp_buf hp_poly herr
          sign j z hji hz (fun e he => hr e (by simp [H, he]))
        have hpow : (1 + Li) ^ T.geometry.bufferPower ≤ (1 + Li) ^ p :=
          pow_le_pow_right₀ (by linarith) hp_buf
        have hquot : Real.exp Li / (1 + Li) ^ p ≤ Real.exp Li / (1 + Li) ^ T.geometry.bufferPower :=
          div_le_div_of_nonneg_left (Real.exp_pos Li).le (pow_pos (by linarith) _) hpow
        have hZi : Real.exp Li / (1 + Li) ^ p ≤ ((T.geometry.determination sign j).scale i z).re :=
          hquot.trans (T.geometry.retained_buffer sign j i z hji hz)
        have h1 : (chargeBaseShift hmodel G i / 2) * (Real.exp Li / (1 + Li) ^ p) ≤
            (∑ u : Fin m, (chargeBaseShift hmodel G u : ℂ) *
              (T.geometry.determination sign j).scale u z).re :=
          (mul_le_mul_of_nonneg_left hZi (half_pos hcb_pos).le).trans hd
        have hord_diff : -(K_Q_ord + K_q_ord) ≤
            (chartClock1Ord G (T.ordinary.value z) - chartClock0Ord G (T.ordinary.value z)).re := by
          have hn1 := (Complex.abs_re_le_norm _).trans
            ((norm_sub_le _ _).trans (add_le_add hQ_ord_le hq_ord_le))
          exact (abs_le.mp hn1).1
        linarith
      have hsl_lt : X.slope * Real.log ‖chartClock1Val G (T.input z)‖ <
          (chartClock1Val G (T.input z) - chartClock0Val G (T.input z)).re := by
        have hlin := hT_sl Li ((le_max_left _ _).trans hLi_ge)
        dsimp [B_slope] at hlin
        linarith
      exact ⟨hq_re, h4q_lt, hsl_lt, hq_ang, hQ_ang⟩
  | primary r0 =>
      let P0 := G.primary r0
      let l := primaryLead P0
      have hil : i < l := (inner_retirement_order_local hmodel G hc0).1
      have hA1 : 0 < P0.coefficient l := (Classical.choose_spec P0.positive_leading).1
      have hP0_low : ∀ u, u < l → P0.coefficient u = 0 :=
        (Classical.choose_spec P0.positive_leading).2
      obtain ⟨H_q_in, hH_q_in, hq_in⟩ := primary_clock_innerRoom_coverage (D := D)
        (ordFn := chartClock0Ord G) hA1 hP0_low hKq_nn X.angle_positive
        (threshold := X.threshold) M p ε
      let C_q_norm : ℝ := (∑ u : Fin m, |P0.coefficient u|) * Real.exp 1
      have hCq_nn : 0 ≤ C_q_norm := by dsimp [C_q_norm]; positivity
      let g_ratio : ℝ := Real.log (1 + 16 * (C_q_norm + 1) * Real.exp 1 / A0)
      have hgr_nn : 0 ≤ g_ratio :=
        Real.log_nonneg (by linarith [show 0 ≤ 16 * (C_q_norm + 1) * Real.exp 1 / A0 by positivity])
      let g_max : ℝ := max g₁ g_ratio
      let T_mod : ℝ := Real.log (1 + (4 * K_q_ord + K_Q_ord + 1) / ((A0 / 4) * Real.exp (-1)))
      let H : RateThreshold m :=
        ⟨H_Q_in.comparisons ++ H_q_in.comparisons ++ H_chg.comparisons ++
          (.logarithm i, max T_sl T_mod) :: (.logarithm last, Real.exp u₁) ::
          allGapComparisons m g_max⟩
      refine ⟨H, ?_, ?_⟩
      · intro e he
        simp only [H, List.mem_append, List.mem_cons] at he
        rcases he with ((he1 | he2) | he3) | rfl | rfl | he_gap
        · exact hH_Q_in e he1
        · exact hH_q_in e he2
        · exact hH_chg e he3
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inl ⟨last, rfl⟩
        · obtain ⟨a', b', hab, rfl⟩ := mem_allGapComparisons.mp he_gap
          exact Or.inr ⟨a', b', hab, rfl⟩
      intro T hT hM hp_buf hp_poly herr sign j z hji hz hr
      have hjl : j ≤ l := hji.trans hil.le
      have htarget := hord_target T sign j z hz
      have hord_eq := complexOrdinaryPart_test_input_local T z
      have hbg := hT.1 sign j z hz
      have hQ_ord_le : ‖chartClock1Ord G (T.ordinary.value z)‖ ≤ K_Q_ord := htarget.2.2.2.1.le
      have hq_ord_le : ‖chartClock0Ord G (T.ordinary.value z)‖ ≤ K_q_ord := htarget.2.2.1.le
      have hQ_val_eq : chartClock1Val G (T.input z) =
          (∑ u : Fin m, (P1.coefficient u : ℂ) * flagScales E (T.input z) u) +
            chartClock1Ord G (T.ordinary.value z) := by
        rw [chartClock1Val_eq_sum, additiveMap_clockExpression_one hmodel G, hord_eq]; rfl
      have hq_val_eq : chartClock0Val G (T.input z) =
          (∑ u : Fin m, (P0.coefficient u : ℂ) * flagScales E (T.input z) u) +
            chartClock0Ord G (T.ordinary.value z) := by
        rw [chartClock0Val_eq_sum, hc0, hord_eq]; rfl
      obtain ⟨hQ_re_gt, _, hQ_ang⟩ := hQ_in E T hT (hw_outer.trans T.side_weight_guard)
        hM hp_buf hp_poly herr sign j z hji hz hQ_ord_le
        (fun e he => hr e (by simp [H, he]))
      rw [← hQ_val_eq] at hQ_re_gt hQ_ang
      obtain ⟨_, hq_re, hq_ang⟩ := hq_in E T hT ((hw_inner r0 hc0).trans T.side_weight_guard)
        hM hp_buf hp_poly herr sign j z hjl hz hq_ord_le
        (fun e he => hr e (by simp [H, he]))
      rw [← hq_val_eq] at hq_re hq_ang
      -- Readiness for error, gaps, and logarithm i:
      have hLi_ge : max T_sl T_mod ≤ T.path.referenceLog i z.re :=
        hr (.logarithm i, max T_sl T_mod) (by simp [H])
      have hstart : T.path.start < z.re := by
        have h1 := hz.1; rw [T.geometry.common_start] at h1
        exact lt_of_le_of_lt T.geometry.path_start h1
      have hlast : T.path.smallestNode = last := by
        apply Fin.ext; have := T.path.smallest_last; simp only [last]; omega
      have hu₁_le : u₁ ≤ z.re := by
        have h2 := hr (.logarithm last, Real.exp u₁) (by simp [H])
        change Real.exp u₁ ≤ T.path.referenceLog last z.re at h2
        rwa [← hlast, T.path.smallest_log z.re hstart, Real.exp_le_exp] at h2
      have herr1 : T.geometry.error.value z.re ≤ 1 := (herr z.re).trans (hu₁ z.re hu₁_le)
      have hgap_all : ∀ a' b' : Fin m, a' < b' →
          g_max ≤ T.path.referenceLog a' z.re - T.path.referenceLog b' z.re := by
        intro a' b' hab
        have hin : (gapExpression a' b', g_max) ∈ allGapComparisons m g_max :=
          mem_allGapComparisons.mpr ⟨a', b', hab, rfl⟩
        have h3 := hr (gapExpression a' b', g_max) (by simp [H, hin])
        change g_max ≤ T.path.referenceLog a' z.re + -1 * T.path.referenceLog b' z.re at h3
        linarith
      have hgap_g₁ : ∀ u, i < u → g₁ ≤ T.path.referenceLog i z.re - T.path.referenceLog u z.re :=
        fun u hiu => (le_max_left g₁ g_ratio).trans (hgap_all i u hiu)
      have hgap0_i : ∀ u, i < u → T.path.referenceLog u z.re ≤ T.path.referenceLog i z.re :=
        fun u hiu => by linarith [hgap_g₁ u hiu]
      have hgap0_l : ∀ u, l < u → T.path.referenceLog u z.re ≤ T.path.referenceLog l z.re :=
        fun u hlu => by linarith [(le_max_left g₁ g_ratio).trans (hgap_all l u hlu)]
      let Li := T.path.referenceLog i z.re
      let Ll := T.path.referenceLog l z.re
      have hLi_pos := T.geometry.reference_positive sign j i z.re hz.1
      -- 4 * ‖q‖ < ‖Q‖:
      have hS_Q_low := hmod_low T hji hz herr1 hgap_g₁
      change (A0 / 2) * Real.exp (-1) * Real.exp Li ≤
        ‖∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z‖ at hS_Q_low
      have hQ_norm_low : (A0 / 2) * Real.exp (-1) * Real.exp Li - K_Q_ord ≤
          ‖chartClock1Val G (T.input z)‖ := by
        rw [hQ_val_eq]
        have hsum_eq : (∑ u : Fin m, (P1.coefficient u : ℂ) * flagScales E (T.input z) u) =
            ∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z := by
          apply Finset.sum_congr rfl; intro u _; rw [flagScales_input_eq_scale E T hz hbg u]
        rw [hsum_eq]
        have htri : ‖∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z‖ ≤
            ‖(∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z) +
              chartClock1Ord G (T.ordinary.value z)‖ +
              ‖chartClock1Ord G (T.ordinary.value z)‖ := by
          calc ‖∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z‖
            _ = ‖((∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z) +
                  chartClock1Ord G (T.ordinary.value z)) -
                  chartClock1Ord G (T.ordinary.value z)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        linarith
      have hq_norm_up : ‖chartClock0Val G (T.input z)‖ ≤ C_q_norm * Real.exp Ll + K_q_ord := by
        rw [hq_val_eq]
        have hsum_eq : (∑ u : Fin m, (P0.coefficient u : ℂ) * flagScales E (T.input z) u) =
            ∑ u : Fin m, (P0.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z := by
          apply Finset.sum_congr rfl; intro u _; rw [flagScales_input_eq_scale E T hz hbg u]
        rw [hsum_eq]
        have h1 := chart_primary_norm_le P0.coefficient l hP0_low T hjl hz herr1 hgap0_l
        have hsc : T.path.scale l z.re = Real.exp Ll := rfl
        rw [hsc] at h1
        exact (norm_add_le _ _).trans (add_le_add h1 hq_ord_le)
      have h4Cq_le : 4 * C_q_norm * Real.exp Ll ≤ (A0 / 4) * Real.exp (-1) * Real.exp Li := by
        have hgap_il : g_ratio ≤ Li - Ll := (le_max_right g₁ g_ratio).trans (hgap_all i l hil)
        have hexp_il : Real.exp Ll ≤ Real.exp (-g_ratio) * Real.exp Li := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have hden_pos : 0 < 1 + 16 * (C_q_norm + 1) * Real.exp 1 / A0 := by positivity
        have hexp_gr : Real.exp (-g_ratio) = (1 + 16 * (C_q_norm + 1) * Real.exp 1 / A0)⁻¹ := by
          dsimp [g_ratio]; rw [Real.exp_neg, Real.exp_log hden_pos]
        have hcoef : 4 * C_q_norm * Real.exp (-g_ratio) ≤ (A0 / 4) * Real.exp (-1) := by
          rw [hexp_gr, mul_inv_le_iff₀ hden_pos]
          have hexp1 : Real.exp (-1) * Real.exp 1 = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          have hcalc : (A0 / 4) * Real.exp (-1) * (1 + 16 * (C_q_norm + 1) * Real.exp 1 / A0) =
              (A0 / 4) * Real.exp (-1) + 4 * (C_q_norm + 1) := by
            calc (A0 / 4) * Real.exp (-1) * (1 + 16 * (C_q_norm + 1) * Real.exp 1 / A0)
              _ = (A0 / 4) * Real.exp (-1) +
                  ((A0 * (16 * (C_q_norm + 1))) / (4 * A0)) * (Real.exp (-1) * Real.exp 1) := by
                  ring
              _ = (A0 / 4) * Real.exp (-1) + 4 * (C_q_norm + 1) := by
                  rw [hexp1, mul_one]
                  field_simp [hA0.ne']
                  ring
          linarith [show 0 ≤ (A0 / 4) * Real.exp (-1) by positivity]
        calc 4 * C_q_norm * Real.exp Ll
          _ ≤ 4 * C_q_norm * (Real.exp (-g_ratio) * Real.exp Li) :=
              mul_le_mul_of_nonneg_left hexp_il (by positivity)
          _ = (4 * C_q_norm * Real.exp (-g_ratio)) * Real.exp Li := by ring
          _ ≤ ((A0 / 4) * Real.exp (-1)) * Real.exp Li :=
              mul_le_mul_of_nonneg_right hcoef (Real.exp_pos Li).le
      have h4q_lt : 4 * ‖chartClock0Val G (T.input z)‖ < ‖chartClock1Val G (T.input z)‖ := by
        have hTmod_le : T_mod ≤ Li := (le_max_right _ _).trans hLi_ge
        have hexp_ge : 1 + (4 * K_q_ord + K_Q_ord + 1) / ((A0 / 4) * Real.exp (-1)) ≤ Real.exp Li := by
          rw [← Real.exp_log (show 0 < 1 + (4 * K_q_ord + K_Q_ord + 1) / ((A0 / 4) * Real.exp (-1))
            by positivity)]
          exact Real.exp_le_exp.mpr hTmod_le
        have hmul_ge : 4 * K_q_ord + K_Q_ord + 1 ≤ (A0 / 4) * Real.exp (-1) * Real.exp Li := by
          have hc_pos : 0 < (A0 / 4) * Real.exp (-1) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hexp_ge hc_pos.le
          have h2 : (A0 / 4) * Real.exp (-1) *
              (1 + (4 * K_q_ord + K_Q_ord + 1) / ((A0 / 4) * Real.exp (-1))) =
              (A0 / 4) * Real.exp (-1) + (4 * K_q_ord + K_Q_ord + 1) := by
            field_simp [hc_pos.ne']
          linarith
        linarith
      -- slope * log ‖Q‖ < (Q - q).re:
      have hQ_norm_up : ‖chartClock1Val G (T.input z)‖ ≤ (C_Q_norm + K_Q_ord + 1) * Real.exp Li := by
        rw [hQ_val_eq]
        have hsum_eq : (∑ u : Fin m, (P1.coefficient u : ℂ) * flagScales E (T.input z) u) =
            ∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z := by
          apply Finset.sum_congr rfl; intro u _; rw [flagScales_input_eq_scale E T hz hbg u]
        rw [hsum_eq]
        have h1 := chart_primary_norm_le P1.coefficient i hP1_low T hji hz herr1 hgap0_i
        have hsc : T.path.scale i z.re = Real.exp Li := rfl
        rw [hsc] at h1
        have htri := norm_add_le
          (∑ u : Fin m, (P1.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z)
          (chartClock1Ord G (T.ordinary.value z))
        have hexp_ge1 : 1 ≤ Real.exp Li := Real.one_le_exp (by dsimp [Li]; linarith)
        nlinarith
      have hQ_ge1 : 1 ≤ ‖chartClock1Val G (T.input z)‖ := by
        have hre1 : 1 < (chartClock1Val G (T.input z)).re :=
          lt_of_le_of_lt ((le_max_right X.threshold 1).trans (le_max_left _ _)) hQ_re_gt
        exact hre1.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have hlogQ_le : Real.log ‖chartClock1Val G (T.input z)‖ ≤
          Real.log (C_Q_norm + K_Q_ord + 1) + Li := by
        calc Real.log ‖chartClock1Val G (T.input z)‖
          _ ≤ Real.log ((C_Q_norm + K_Q_ord + 1) * Real.exp Li) :=
              Real.log_le_log (by positivity) hQ_norm_up
          _ = Real.log (C_Q_norm + K_Q_ord + 1) + Real.log (Real.exp Li) :=
              Real.log_mul (by positivity) (Real.exp_pos Li).ne'
          _ = Real.log (C_Q_norm + K_Q_ord + 1) + Li := by rw [Real.log_exp]
      have hsl_lhs : X.slope * Real.log ‖chartClock1Val G (T.input z)‖ ≤
          |X.slope| * Li + |X.slope| * Real.log (C_Q_norm + K_Q_ord + 1) := by
        have hlog_nn : 0 ≤ Real.log ‖chartClock1Val G (T.input z)‖ := Real.log_nonneg hQ_ge1
        calc X.slope * Real.log ‖chartClock1Val G (T.input z)‖
          _ ≤ |X.slope| * Real.log ‖chartClock1Val G (T.input z)‖ :=
              mul_le_mul_of_nonneg_right (le_abs_self X.slope) hlog_nn
          _ ≤ |X.slope| * (Real.log (C_Q_norm + K_Q_ord + 1) + Li) :=
              mul_le_mul_of_nonneg_left hlogQ_le (abs_nonneg _)
          _ = |X.slope| * Li + |X.slope| * Real.log (C_Q_norm + K_Q_ord + 1) := by ring
      have hchg_re : (chargeBaseShift hmodel G i / 2) * (Real.exp Li / (1 + Li) ^ p) -
          (K_Q_ord + K_q_ord) ≤
          (chartClock1Val G (T.input z) - chartClock0Val G (T.input z)).re := by
        rw [clockDiff_eq_chargeBaseShift_sum_local hmodel G (T.input z), hord_eq, Complex.add_re]
        have hsum_eq : (∑ u : Fin m, (chargeBaseShift hmodel G u : ℂ) * flagScales E (T.input z) u) =
            ∑ u : Fin m, (chargeBaseShift hmodel G u : ℂ) *
              (T.geometry.determination sign j).scale u z := by
          apply Finset.sum_congr rfl; intro u _; rw [flagScales_input_eq_scale E T hz hbg u]
        rw [hsum_eq]
        have hd := hchg_dom E T hT (hw_charge.trans T.side_weight_guard) hM hp_buf hp_poly herr
          sign j z hji hz (fun e he => hr e (by simp [H, he]))
        have hpow : (1 + Li) ^ T.geometry.bufferPower ≤ (1 + Li) ^ p :=
          pow_le_pow_right₀ (by linarith) hp_buf
        have hquot : Real.exp Li / (1 + Li) ^ p ≤ Real.exp Li / (1 + Li) ^ T.geometry.bufferPower :=
          div_le_div_of_nonneg_left (Real.exp_pos Li).le (pow_pos (by linarith) _) hpow
        have hZi : Real.exp Li / (1 + Li) ^ p ≤ ((T.geometry.determination sign j).scale i z).re :=
          hquot.trans (T.geometry.retained_buffer sign j i z hji hz)
        have h1 : (chargeBaseShift hmodel G i / 2) * (Real.exp Li / (1 + Li) ^ p) ≤
            (∑ u : Fin m, (chargeBaseShift hmodel G u : ℂ) *
              (T.geometry.determination sign j).scale u z).re :=
          (mul_le_mul_of_nonneg_left hZi (half_pos hcb_pos).le).trans hd
        have hord_diff : -(K_Q_ord + K_q_ord) ≤
            (chartClock1Ord G (T.ordinary.value z) - chartClock0Ord G (T.ordinary.value z)).re := by
          have hn1 := (Complex.abs_re_le_norm _).trans
            ((norm_sub_le _ _).trans (add_le_add hQ_ord_le hq_ord_le))
          exact (abs_le.mp hn1).1
        linarith
      have hsl_lt : X.slope * Real.log ‖chartClock1Val G (T.input z)‖ <
          (chartClock1Val G (T.input z) - chartClock0Val G (T.input z)).re := by
        have hlin := hT_sl Li ((le_max_left _ _).trans hLi_ge)
        dsimp [B_slope] at hlin
        linarith
      exact ⟨hq_re, h4q_lt, hsl_lt, hq_ang, hQ_ang⟩

theorem prefixExtra_coverage (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (W_work : PacketRequest m n k b)
    (hord_target : ∀ (T : PacketTest F n b W_work) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ additiveOrdTarget X G)
    (hw_dep : ∀ u : Fin m, ∀ hu : u ∉ Set.range F.freeNode,
      dominanceSideWeight (F.coefficient u)
        ⟨flagFirstIndex (F.coefficient u),
          flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hu).1⟩ ≤
      W_work.minimumSideWeight)
    (hw_inner : ∀ r0 : Fin G.primaryCount, ∀ hc : G.clockExpression 0 = .primary r0,
      dominanceSideWeight (G.primary r0).coefficient (primaryLead (G.primary r0)) ≤
        W_work.minimumSideWeight ∧
      dominanceSideWeight
        (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0)))
        ⟨flagFirstIndex
          (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r0))),
          flagFirstIndex_lt_of_pos_local (inner_retirement_order_local hmodel G hc).2.1⟩ ≤
        W_work.minimumSideWeight)
    (M : ℝ) (p : ℕ) (ε : VanishingModulus) (Hr : RateThreshold m)
    (hratio : ∀ T : PacketTest F n b W_work, ChartTestRooms (additiveChartExtension G) T →
      T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
      (∀ u, T.geometry.error.value u ≤ ε.value u) →
      ∀ sign (j : Fin m) z, (additiveOuterLeadNode hmodel G).val < j.val →
        z ∈ (T.geometry.room sign j).domain →
        T.input z ∈ (additiveGeomPresentation hmodel X G).extractDomain j.val →
        additiveFringeBand hmodel G j.val → Hr.Ready T.path z.re →
        additiveRatioMargin hmodel X G j.val (T.input z)) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W_work, ChartTestRooms (additiveChartExtension G) T →
        T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, (additiveOuterLeadNode hmodel G).val < j.val →
          z ∈ (T.geometry.room sign j).domain →
          T.input z ∈ (additiveGeomPresentation hmodel X G).extractDomain j.val →
          H.Ready T.path z.re → Hr.Ready T.path z.re →
          T.input z ∈ additivePrefixDomain hmodel X G sign j.val := by
  let E := additiveChartExtension G
  let i := additiveOuterLeadNode hmodel G
  let A0 := additiveOuterLeadCoeff hmodel G
  have hA0 : 0 < A0 := additiveOuterLeadCoeff_pos hmodel G
  have hi_nf : i ∉ Set.range F.freeNode :=
    primaryLead_not_free_local (G.primary (additiveOuterPrimaryIndex hmodel G))
  let K_q_ord : ℝ := |(clockOrdinaryPart_local (G.clockExpression 0)) b| + 1
  have hKq_nn : 0 ≤ K_q_ord := by dsimp [K_q_ord]; positivity
  cases hc0 : G.clockExpression 0 with
  | ordinary v =>
      have hs_pos := (dependent_coeff_pos_local hi_nf).1
      let s_idx : Fin m := ⟨flagFirstIndex (F.coefficient i), flagFirstIndex_lt_of_pos_local hs_pos⟩
      have hFi_s : 0 < F.coefficient i s_idx := flagFirstIndex_pos_local hs_pos
      have hFi_low : ∀ u, u < s_idx → F.coefficient i u = 0 :=
        fun u hu => flagFirstIndex_zero_of_lt_local u.isLt hu
      obtain ⟨H_Fi, hH_Fi, hFi_dom⟩ := chart_primary_dominance (C := D)
        (F.coefficient i) s_idx hFi_s hFi_low M p ε
      let B_ord : ℝ := |Real.log A0| + (D.backgroundBound + 1) + Real.log (2 * K_q_ord + 1) + 1
      obtain ⟨T_s, _, hT_s⟩ := exp_div_pow_linear_bound_local (half_pos hFi_s) le_rfl B_ord p
      let H : RateThreshold m := ⟨H_Fi.comparisons ++ [(.logarithm s_idx, T_s)]⟩
      refine ⟨H, ?_, ?_⟩
      · intro e he
        simp only [H, List.mem_append, List.mem_singleton] at he
        rcases he with he1 | rfl
        · exact hH_Fi e he1
        · exact Or.inl ⟨s_idx, rfl⟩
      intro T hT hM hp_buf hp_poly herr sign j z _hij hz hextract hr hrr
      unfold additivePrefixDomain
      dsimp only
      rw [hc0]
      dsimp only
      split_ifs with hjs
      · refine ⟨hextract, ?_, hratio T hT hM hp_buf hp_poly herr sign j z _hij hz hextract
          (by unfold additiveFringeBand; rw [hc0]; exact hjs) hrr⟩
        have htarget := hord_target T sign j z hz
        have hord_eq := complexOrdinaryPart_test_input_local T z
        have hbg := hT.1 sign j z hz
        have hq_le : ‖chartClock0Val G (T.input z)‖ ≤ K_q_ord := by
          rw [chartClock0Val_ordinary G hc0, hord_eq]
          exact htarget.2.2.1.le
        have hjs_fin : j ≤ s_idx := Fin.le_def.mpr hjs
        have hd := hFi_dom E T hT ((hw_dep i hi_nf).trans T.side_weight_guard)
          hM hp_buf hp_poly herr sign j z hjs_fin hz (fun e he => hr e (by simp [H, he]))
        let Ls := T.path.referenceLog s_idx z.re
        have hLs_pos := T.geometry.reference_positive sign j s_idx z.re hz.1
        have hpow : (1 + Ls) ^ T.geometry.bufferPower ≤ (1 + Ls) ^ p :=
          pow_le_pow_right₀ (by linarith) hp_buf
        have hquot : Real.exp Ls / (1 + Ls) ^ p ≤ Real.exp Ls / (1 + Ls) ^ T.geometry.bufferPower :=
          div_le_div_of_nonneg_left (Real.exp_pos Ls).le (pow_pos (by linarith) _) hpow
        have hZs : Real.exp Ls / (1 + Ls) ^ p ≤ ((T.geometry.determination sign j).scale s_idx z).re :=
          hquot.trans (T.geometry.retained_buffer sign j s_idx z hjs_fin hz)
        have hsum_re : (F.coefficient i s_idx / 2) * (Real.exp Ls / (1 + Ls) ^ p) ≤
            (∑ u : Fin m, (F.coefficient i u : ℂ) * flagScales E (T.input z) u).re := by
          have hsum_eq : (∑ u : Fin m, (F.coefficient i u : ℂ) * flagScales E (T.input z) u) =
              ∑ u : Fin m, (F.coefficient i u : ℂ) *
                (T.geometry.determination sign j).scale u z := by
            apply Finset.sum_congr rfl; intro u _; rw [flagScales_input_eq_scale E T hz hbg u]
          rw [hsum_eq]
          exact (mul_le_mul_of_nonneg_left hZs (half_pos hFi_s).le).trans hd
        have hbg_i : -(D.backgroundBound + 1) ≤ (E.background (T.ordinary.value z) i).re := by
          have h1 := (Complex.abs_re_le_norm _).trans (htarget.2.1 i).le
          exact (abs_le.mp h1).1
        have hlogA0 : -|Real.log A0| ≤ Real.log A0 := neg_abs_le _
        have hLs_ge : T_s ≤ Ls := hr (.logarithm s_idx, T_s) (by simp [H])
        have hlin := hT_s Ls hLs_ge
        rw [zero_mul, zero_add] at hlin
        have hout_re : Real.log (2 * K_q_ord + 1) < (outerLeadLog hmodel G (T.input z)).re := by
          unfold outerLeadLog nodeScaleLog
          rw [hord_eq, Complex.add_re, Complex.add_re, Complex.ofReal_re]
          dsimp [B_ord] at hlin
          linarith
        have hexp_gt : 2 * K_q_ord + 1 < Real.exp (outerLeadLog hmodel G (T.input z)).re := by
          rw [← Real.exp_log (show 0 < 2 * K_q_ord + 1 by positivity)]
          exact Real.exp_lt_exp.mpr hout_re
        change ‖chartClock0Val G (T.input z)‖ <
          (1 / 2) * Real.exp (outerLeadLog hmodel G (T.input z)).re
        linarith
      · exact hextract
  | primary r0 =>
      let P0 := G.primary r0
      let l := primaryLead P0
      have hl_nf : l ∉ Set.range F.freeNode := primaryLead_not_free_local P0
      have hA1 : 0 < P0.coefficient l := (Classical.choose_spec P0.positive_leading).1
      have hP0_low : ∀ u, u < l → P0.coefficient u = 0 :=
        (Classical.choose_spec P0.positive_leading).2
      obtain ⟨H_q_in, hH_q_in, hq_in⟩ := primary_clock_innerRoom_coverage (D := D)
        (ordFn := chartClock0Ord G) hA1 hP0_low hKq_nn X.angle_positive
        (threshold := X.threshold) M p ε
      obtain ⟨H_q_mg, hH_q_mg, hq_mg⟩ := primary_clock_innerRoom_coverage (D := D)
        (ordFn := chartClock0Ord G) hA1 hP0_low hKq_nn (half_pos X.angle_positive)
        (threshold := additiveInnerMargin X) M p ε
      have hdiff_pos := (inner_retirement_order_local hmodel G hc0).2.1
      let d_coeff : Space m := F.coefficient i - F.coefficient l
      let r_idx : Fin m := ⟨flagFirstIndex d_coeff, flagFirstIndex_lt_of_pos_local hdiff_pos⟩
      have hd_r : 0 < d_coeff r_idx := flagFirstIndex_pos_local hdiff_pos
      have hd_low : ∀ u, u < r_idx → d_coeff u = 0 :=
        fun u hu => flagFirstIndex_zero_of_lt_local u.isLt hu
      obtain ⟨H_diff, hH_diff, hdiff_dom⟩ := chart_primary_dominance (C := D)
        d_coeff r_idx hd_r hd_low M p ε
      let C_q_norm : ℝ := (∑ u : Fin m, |P0.coefficient u|) * Real.exp 1
      have hCq_nn : 0 ≤ C_q_norm := by dsimp [C_q_norm]; positivity
      let B_diff : ℝ := |Real.log A0| + 2 * (D.backgroundBound + 1) +
        Real.log (4 * (C_q_norm + K_q_ord + 1) * Real.exp 1) + 1
      obtain ⟨T_r, _, hT_r⟩ := exp_div_pow_linear_bound_local (half_pos hd_r) le_rfl B_diff p
      obtain ⟨u₁, hu₁⟩ : ∃ u₁, ∀ u ≥ u₁, ε.value u ≤ 1 :=
        Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds zero_lt_one))
      have hm : 0 < m := additiveMap_nodes_pos hmodel G
      let last : Fin m := ⟨m - 1, by omega⟩
      let H : RateThreshold m :=
        ⟨H_q_mg.comparisons ++ H_q_in.comparisons ++ H_diff.comparisons ++
          (.logarithm r_idx, T_r) :: (.logarithm last, Real.exp u₁) :: allGapComparisons m 0⟩
      refine ⟨H, ?_, ?_⟩
      · intro e he
        simp only [H, List.mem_append, List.mem_cons] at he
        rcases he with ((he0 | he1) | he2) | rfl | rfl | he_gap
        · exact hH_q_mg e he0
        · exact hH_q_in e he1
        · exact hH_diff e he2
        · exact Or.inl ⟨r_idx, rfl⟩
        · exact Or.inl ⟨last, rfl⟩
        · obtain ⟨a', b', hab, rfl⟩ := mem_allGapComparisons.mp he_gap
          exact Or.inr ⟨a', b', hab, rfl⟩
      intro T hT hM hp_buf hp_poly herr sign j z hij hz hextract hr hrr
      have hj_pos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hij
      have heff : effectiveLateralSign sign z = sign :=
        effectiveLateralSign_of_pos_band T.geometry hj_pos hz
      have htarget := hord_target T sign j z hz
      have hord_eq := complexOrdinaryPart_test_input_local T z
      have hbg := hT.1 sign j z hz
      have hq_ord_le : ‖chartClock0Ord G (T.ordinary.value z)‖ ≤ K_q_ord := htarget.2.2.1.le
      have hq_val_eq : chartClock0Val G (T.input z) =
          (∑ u : Fin m, (P0.coefficient u : ℂ) * flagScales E (T.input z) u) +
            chartClock0Ord G (T.ordinary.value z) := by
        rw [chartClock0Val_eq_sum, hc0, hord_eq]; rfl
      have hq_in_of_le : j.val ≤ l.val →
          chartClock0Val G (T.input z) ∈ additiveInnerRoom X.threshold X.angle sign := by
        intro hjl_val
        obtain ⟨_, hmem⟩ := hq_in E T hT ((hw_inner r0 hc0).1.trans T.side_weight_guard)
          hM hp_buf hp_poly herr sign j z (Fin.le_def.mpr hjl_val) hz hq_ord_le
          (fun e he => hr e (by simp [H, he]))
        rwa [← hq_val_eq, heff] at hmem
      have hq_mg_of_le : j.val ≤ l.val →
          chartClock0Val G (T.input z) ∈
            additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) sign := by
        intro hjl_val
        obtain ⟨_, hmem⟩ := hq_mg E T hT ((hw_inner r0 hc0).1.trans T.side_weight_guard)
          hM hp_buf hp_poly herr sign j z (Fin.le_def.mpr hjl_val) hz hq_ord_le
          (fun e he => hr e (by simp [H, he]))
        rwa [← hq_val_eq, heff] at hmem
      unfold additivePrefixDomain
      dsimp only
      rw [hc0]
      dsimp only
      split_ifs with hjmin hjl_val
      · have hjl_v : j.val ≤ l.val := le_trans hjmin (Nat.min_le_left _ _)
        have hjr_v : j.val ≤ r_idx.val := le_trans hjmin (Nat.min_le_right _ _)
        have hjl : j ≤ l := Fin.le_def.mpr hjl_v
        have hjr : j ≤ r_idx := Fin.le_def.mpr hjr_v
        refine ⟨hextract, hq_in_of_le hjl_v, hq_mg_of_le hjl_v, ?_,
          hratio T hT hM hp_buf hp_poly herr sign j z hij hz hextract
            (by unfold additiveFringeBand; rw [hc0]; exact hjmin) hrr⟩
        -- Error and gaps:
        have hstart : T.path.start < z.re := by
          have h1 := hz.1; rw [T.geometry.common_start] at h1
          exact lt_of_le_of_lt T.geometry.path_start h1
        have hlast : T.path.smallestNode = last := by
          apply Fin.ext; have := T.path.smallest_last; simp only [last]; omega
        have hu₁_le : u₁ ≤ z.re := by
          have h2 := hr (.logarithm last, Real.exp u₁) (by simp [H])
          change Real.exp u₁ ≤ T.path.referenceLog last z.re at h2
          rwa [← hlast, T.path.smallest_log z.re hstart, Real.exp_le_exp] at h2
        have herr1 : T.geometry.error.value z.re ≤ 1 := (herr z.re).trans (hu₁ z.re hu₁_le)
        have hgap0_l : ∀ u, l < u → T.path.referenceLog u z.re ≤ T.path.referenceLog l z.re := by
          intro u hlu
          have hin : (gapExpression l u, (0 : ℝ)) ∈ allGapComparisons m 0 :=
            mem_allGapComparisons.mpr ⟨l, u, hlu, rfl⟩
          have h3 := hr (gapExpression l u, 0) (by simp [H, hin])
          change 0 ≤ T.path.referenceLog l z.re + -1 * T.path.referenceLog u z.re at h3
          linarith
        -- Bound ‖q‖ by nodeScaleLog E l:
        let Ll := T.path.referenceLog l z.re
        have hLl_pos := T.geometry.reference_positive sign j l z.re hz.1
        have hq_norm_Ll : ‖chartClock0Val G (T.input z)‖ ≤
            (C_q_norm + K_q_ord + 1) * Real.exp Ll := by
          rw [hq_val_eq]
          have hsum_eq : (∑ u : Fin m, (P0.coefficient u : ℂ) * flagScales E (T.input z) u) =
              ∑ u : Fin m, (P0.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z := by
            apply Finset.sum_congr rfl; intro u _; rw [flagScales_input_eq_scale E T hz hbg u]
          rw [hsum_eq]
          have h1 := chart_primary_norm_le P0.coefficient l hP0_low T hjl hz herr1 hgap0_l
          have hsc : T.path.scale l z.re = Real.exp Ll := rfl
          rw [hsc] at h1
          have htri := norm_add_le
            (∑ u : Fin m, (P0.coefficient u : ℂ) * (T.geometry.determination sign j).scale u z)
            (chartClock0Ord G (T.ordinary.value z))
          have hexp_ge1 : 1 ≤ Real.exp Ll := Real.one_le_exp (by dsimp [Ll]; linarith)
          nlinarith
        have hnode_l_eq : nodeScaleLog E l (T.input z) =
            (T.geometry.determination sign j).logarithm l z := by
          unfold nodeScaleLog
          rw [hord_eq, ← hbg l]
          have hsum_eq : (∑ v : Fin m, (F.coefficient l v : ℂ) * flagScales E (T.input z) v) =
              ∑ v : Fin m, (F.coefficient l v : ℂ) *
                Complex.exp ((T.geometry.determination sign j).logarithm v z) := by
            apply Finset.sum_congr rfl
            intro v _
            rw [flagScales_input_eq_scale E T hz hbg v, BandDetermination.scale]
          rw [hsum_eq]
          exact ((T.geometry.determination sign j).dependency_identity z
            (T.geometry.domain_inside sign j hz) l hl_nf).symm
        have hLl_le_node : Ll ≤ (nodeScaleLog E l (T.input z)).re + 1 := by
          have har := T.geometry.angular_real sign j l z hjl hz
          rw [← hnode_l_eq] at har
          linarith [(abs_le.mp har).1]
        have hq_norm_node : ‖chartClock0Val G (T.input z)‖ ≤
            ((C_q_norm + K_q_ord + 1) * Real.exp 1) *
              Real.exp (nodeScaleLog E l (T.input z)).re := by
          calc ‖chartClock0Val G (T.input z)‖
            _ ≤ (C_q_norm + K_q_ord + 1) * Real.exp Ll := hq_norm_Ll
            _ ≤ (C_q_norm + K_q_ord + 1) * Real.exp ((nodeScaleLog E l (T.input z)).re + 1) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hLl_le_node) (by positivity)
            _ = ((C_q_norm + K_q_ord + 1) * Real.exp 1) *
                Real.exp (nodeScaleLog E l (T.input z)).re := by
                rw [Real.exp_add]; ring
        -- Dominance of outerLeadLog - nodeScaleLog E l:
        have hd := hdiff_dom E T hT ((hw_inner r0 hc0).2.trans T.side_weight_guard)
          hM hp_buf hp_poly herr sign j z hjr hz (fun e he => hr e (by simp [H, he]))
        let Lr := T.path.referenceLog r_idx z.re
        have hLr_pos := T.geometry.reference_positive sign j r_idx z.re hz.1
        have hpow : (1 + Lr) ^ T.geometry.bufferPower ≤ (1 + Lr) ^ p :=
          pow_le_pow_right₀ (by linarith) hp_buf
        have hquot : Real.exp Lr / (1 + Lr) ^ p ≤ Real.exp Lr / (1 + Lr) ^ T.geometry.bufferPower :=
          div_le_div_of_nonneg_left (Real.exp_pos Lr).le (pow_pos (by linarith) _) hpow
        have hZr : Real.exp Lr / (1 + Lr) ^ p ≤ ((T.geometry.determination sign j).scale r_idx z).re :=
          hquot.trans (T.geometry.retained_buffer sign j r_idx z hjr hz)
        have hdiff_sum_re : (d_coeff r_idx / 2) * (Real.exp Lr / (1 + Lr) ^ p) ≤
            (∑ v : Fin m, (d_coeff v : ℂ) * flagScales E (T.input z) v).re := by
          have hsum_eq : (∑ v : Fin m, (d_coeff v : ℂ) * flagScales E (T.input z) v) =
              ∑ v : Fin m, (d_coeff v : ℂ) * (T.geometry.determination sign j).scale v z := by
            apply Finset.sum_congr rfl; intro v _; rw [flagScales_input_eq_scale E T hz hbg v]
          rw [hsum_eq]
          exact (mul_le_mul_of_nonneg_left hZr (half_pos hd_r).le).trans hd
        have hout_sub_eq : outerLeadLog hmodel G (T.input z) - nodeScaleLog E l (T.input z) =
            (Real.log A0 : ℂ) + (∑ v : Fin m, (d_coeff v : ℂ) * flagScales E (T.input z) v) +
              (E.background (T.ordinary.value z) i - E.background (T.ordinary.value z) l) := by
          unfold outerLeadLog nodeScaleLog
          rw [hord_eq]
          have hsum_sub : (∑ v : Fin m, (F.coefficient i v : ℂ) * flagScales E (T.input z) v) -
              (∑ v : Fin m, (F.coefficient l v : ℂ) * flagScales E (T.input z) v) =
              ∑ v : Fin m, (d_coeff v : ℂ) * flagScales E (T.input z) v := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro v _
            dsimp [d_coeff]
            push_cast
            ring
          linear_combination hsum_sub
        have hbg_diff : -2 * (D.backgroundBound + 1) ≤
            (E.background (T.ordinary.value z) i - E.background (T.ordinary.value z) l).re := by
          have hn := (Complex.abs_re_le_norm _).trans
            ((norm_sub_le _ _).trans (add_le_add (htarget.2.1 i).le (htarget.2.1 l).le))
          linarith [(abs_le.mp hn).1]
        have hLr_ge : T_r ≤ Lr := hr (.logarithm r_idx, T_r) (by simp [H])
        have hlin := hT_r Lr hLr_ge
        rw [zero_mul, zero_add] at hlin
        have hdiff_gt : Real.log (4 * (C_q_norm + K_q_ord + 1) * Real.exp 1) <
            (outerLeadLog hmodel G (T.input z)).re - (nodeScaleLog E l (T.input z)).re := by
          have hre := congrArg Complex.re hout_sub_eq
          rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.ofReal_re] at hre
          dsimp [B_diff] at hlin
          linarith [neg_abs_le (Real.log A0)]
        have hexp_ratio : 4 * (C_q_norm + K_q_ord + 1) * Real.exp 1 <
            Real.exp ((outerLeadLog hmodel G (T.input z)).re -
              (nodeScaleLog E l (T.input z)).re) := by
          rw [← Real.exp_log (show 0 < 4 * (C_q_norm + K_q_ord + 1) * Real.exp 1 by positivity)]
          exact Real.exp_lt_exp.mpr hdiff_gt
        have hmul_out : 4 * ((C_q_norm + K_q_ord + 1) * Real.exp 1) *
            Real.exp (nodeScaleLog E l (T.input z)).re <
            Real.exp (outerLeadLog hmodel G (T.input z)).re := by
          have h1 := mul_lt_mul_of_pos_right hexp_ratio
            (Real.exp_pos (nodeScaleLog E l (T.input z)).re)
          have h2 : Real.exp ((outerLeadLog hmodel G (T.input z)).re -
              (nodeScaleLog E l (T.input z)).re) *
              Real.exp (nodeScaleLog E l (T.input z)).re =
              Real.exp (outerLeadLog hmodel G (T.input z)).re := by
            rw [← Real.exp_add, sub_add_cancel]
          linarith
        change ‖chartClock0Val G (T.input z)‖ <
          (1 / 2) * Real.exp (outerLeadLog hmodel G (T.input z)).re
        have hexp_out_pos := Real.exp_pos (outerLeadLog hmodel G (T.input z)).re
        linarith
      · exact ⟨hextract, hq_in_of_le hjl_val, hq_mg_of_le hjl_val⟩
      · exact hextract

theorem additivePrefixRaw_eq_of_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (α : PacketLabel m)
    (hle : α.1.val ≤ (additiveOuterLeadNode hmodel G).val) :
    additivePrefixRaw hmodel X G word sign α = additiveCentral X (additiveChartData G) word :=
  dite_eq_left_iff.mpr fun h => absurd hle h

theorem additivePrefixRaw_eq_of_gt (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (α : PacketLabel m)
    (hgt : ¬ α.1.val ≤ (additiveOuterLeadNode hmodel G).val) :
    additivePrefixRaw hmodel X G word sign α =
      { Representative := FlagLift F
        tag := id
        domain := fun _ => additivePrefixRawDomain hmodel X G sign α.1.val
        domain_open := fun _ => isOpen_additivePrefixRawDomain hmodel X G sign α.1.val
        value := fun _ =>
          additivePrefixValue hmodel X G word sign α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2
        smooth := fun _ =>
          contDiffOn_additivePrefixValue_rawDomain hmodel X G word sign α.1.val
            (Nat.lt_succ_iff.mp α.1.isLt) α.2
        overlap := fun _ _ _ _ _ => rfl } :=
  dite_eq_right_iff.mpr fun h => absurd h hgt

theorem additivePrefixRaw_mem_of_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (α : PacketLabel m)
    (hle : α.1.val ≤ (additiveOuterLeadNode hmodel G).val)
    (r₀ : FlagLift F) {x : ComplexSpace (n + k)}
    (hx : x ∈ additiveCentralDomain X (additiveChartData G)) :
    ∃ r, (additivePrefixRaw hmodel X G word sign α).tag r = r₀ ∧
      x ∈ (additivePrefixRaw hmodel X G word sign α).domain r := by
  rw [additivePrefixRaw_eq_of_le hmodel X G word sign α hle]
  exact ⟨r₀, rfl, hx⟩

theorem additivePrefixRaw_mem_of_gt (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (α : PacketLabel m)
    (hgt : ¬ α.1.val ≤ (additiveOuterLeadNode hmodel G).val)
    (r₀ : FlagLift F) {x : ComplexSpace (n + k)}
    (hx : x ∈ additivePrefixRawDomain hmodel X G sign α.1.val) :
    ∃ r, (additivePrefixRaw hmodel X G word sign α).tag r = r₀ ∧
      x ∈ (additivePrefixRaw hmodel X G word sign α).domain r := by
  rw [additivePrefixRaw_eq_of_gt hmodel X G word sign α hgt]
  exact ⟨r₀, rfl, hx⟩

/-! ### Cauchy estimates, point motion, central room growth, and background packet growth -/

theorem exists_one_le_buffer_local (P : ℝ) (hP : 0 < P) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ L s : ℝ, T₀ ≤ L → 0 ≤ s → s ≤ 4 →
        L ≤ Real.exp L / (P * Real.rpow L (s + 1)) := by
  let F7 : ℝ := (Nat.factorial 7 : ℝ)
  have hF7_pos : 0 < F7 := Nat.cast_pos.mpr (Nat.factorial_pos 7)
  refine ⟨max 1 (P * F7), le_max_left _ _, ?_⟩
  intro L s hL hs0 hs4
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLP : P * F7 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 ≤ L := by linarith
  have hrpow_pos : 0 < Real.rpow L (s + 1) := Real.rpow_pos_of_pos (by linarith) _
  have hrpow_le : Real.rpow L (s + 1) ≤ L ^ (5 : ℕ) := by
    calc Real.rpow L (s + 1) ≤ Real.rpow L (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = L ^ (5 : ℕ) := Real.rpow_natCast L 5
  have hexp : L ^ (7 : ℕ) / F7 ≤ Real.exp L := Real.pow_div_factorial_le_exp L hL0 7
  have hL7 : L ^ (7 : ℕ) ≤ F7 * Real.exp L := by
    rwa [div_le_iff₀ hF7_pos, mul_comm] at hexp
  have hmul : L * (P * Real.rpow L (s + 1)) ≤ Real.exp L := by
    have h1 : P * Real.rpow L (s + 1) ≤ P * L ^ (5 : ℕ) :=
      mul_le_mul_of_nonneg_left hrpow_le hP.le
    have h2 : L * (P * Real.rpow L (s + 1)) ≤ L * (P * L ^ (5 : ℕ)) :=
      mul_le_mul_of_nonneg_left h1 hL0
    have h3 : (P * F7) * L ^ (6 : ℕ) ≤ L * L ^ (6 : ℕ) :=
      mul_le_mul_of_nonneg_right hLP (pow_nonneg hL0 6)
    have h5 : F7 * (L * (P * L ^ (5 : ℕ))) ≤ F7 * Real.exp L := by
      calc F7 * (L * (P * L ^ (5 : ℕ)))
        _ = (P * F7) * L ^ (6 : ℕ) := by ring
        _ ≤ L * L ^ (6 : ℕ) := h3
        _ = L ^ (7 : ℕ) := by ring
        _ ≤ F7 * Real.exp L := hL7
    exact h2.trans (le_of_mul_le_mul_left h5 hF7_pos)
  exact (le_div_iff₀ (mul_pos hP hrpow_pos)).mpr hmul

theorem exists_log_absorb_local (Aa cc P : ℝ) (hP : 0 < P) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ L s : ℝ, T₀ ≤ L → 0 ≤ s → s ≤ 4 →
        Aa + cc * L ≤ (|Aa| + |cc|) * (Real.exp L / (P * Real.rpow L (s + 1))) := by
  obtain ⟨T₀, hT₀, hbuf⟩ := exists_one_le_buffer_local P hP
  refine ⟨T₀, hT₀, fun L s hL hs0 hs4 => ?_⟩
  have hL1 : 1 ≤ L := hT₀.trans hL
  have hlin : Aa + cc * L ≤ (|Aa| + |cc|) * L := by
    have h1 : Aa ≤ |Aa| * L :=
      (le_abs_self Aa).trans (le_mul_of_one_le_right (abs_nonneg Aa) hL1)
    have h2 : cc * L ≤ |cc| * L :=
      mul_le_mul_of_nonneg_right (le_abs_self cc) (by linarith)
    linarith
  exact hlin.trans (mul_le_mul_of_nonneg_left (hbuf L s hL hs0 hs4) (by positivity))

theorem mem_allGapComparisons_local {m' : ℕ} {g : ℝ} {e : RateExpression m' × ℝ} :
    e ∈ allGapComparisons m' g ↔ ∃ a' b' : Fin m', a' < b' ∧ e = (gapExpression a' b', g) := by
  unfold allGapComparisons
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a', b', h⟩
    split_ifs at h with hab
    simp only [Option.some.injEq] at h
    exact ⟨a', b', hab, h.symm⟩
  · rintro ⟨a', b', hab, rfl⟩
    exact ⟨a', b', by simp [hab]⟩

theorem enteringExceptional_nonneg_local {P : FreePath F} (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with hj
  · unfold FreePath.exceptional
    cases h : P.uncappedAnchor ⟨j.val - 1, by omega⟩ with
    | none => norm_num
    | some x =>
        have hx : 0 < x := P.uncapped_positive _ x h
        exact Real.log_nonneg (by linarith)
  · exact le_rfl

theorem belowSide_scale_re_lower_local {R : PacketRequest m n k b}
    (T : PacketTest F n b R) {G_bd : ℝ} (hG : T.geometry.constant ≤ G_bd)
    {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).belowSide) :
    1 < T.path.referenceLog j z.re ∧
      Real.exp (T.path.referenceLog j z.re) /
          (G_bd * Real.rpow (T.path.referenceLog j z.re) (T.geometry.sidePower + 1)) ≤
        ((T.geometry.determination sign j).scale j z).re := by
  have hz_dom : z ∈ (T.geometry.room sign j).domain := hz.1
  have hz_side : signedHeight sign z ≤ (T.geometry.room sign j).side z.re := hz.2
  have hLj : 1 < T.path.referenceLog j z.re :=
    T.geometry.reference_positive sign j j z.re hz_dom.1
  have hsum_nn : 0 ≤ T.geometry.sideWeight *
      ∑ u ∈ Finset.univ.filter (j < ·), ((T.geometry.determination sign j).scale u z).re := by
    refine mul_nonneg T.geometry.sideWeight_positive.le (Finset.sum_nonneg fun u hu => ?_)
    have hju : j ≤ u := (Finset.mem_filter.mp hu).2.le
    have hLu : 1 < T.path.referenceLog u z.re :=
      T.geometry.reference_positive sign j u z.re hz_dom.1
    have hret := T.geometry.retained_buffer sign j u z hju hz_dom
    have hpos : 0 < T.path.scale u z.re / (1 + T.path.referenceLog u z.re) ^ T.geometry.bufferPower :=
      div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
    exact hpos.le.trans hret
  have hinw := T.geometry.inward_buffer sign j z hz_dom hz_side
  have h1 : Real.exp (T.path.referenceLog j z.re) /
      (T.geometry.constant * Real.rpow (T.path.referenceLog j z.re) (T.geometry.sidePower + 1)) ≤
      ((T.geometry.determination sign j).scale j z).re := by
    change T.path.scale j z.re / _ ≤ _
    linarith
  have hrpow_pos : 0 < Real.rpow (T.path.referenceLog j z.re) (T.geometry.sidePower + 1) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hden_pos : 0 < T.geometry.constant *
      Real.rpow (T.path.referenceLog j z.re) (T.geometry.sidePower + 1) :=
    mul_pos T.geometry.constant_positive hrpow_pos
  have hden_le : T.geometry.constant *
      Real.rpow (T.path.referenceLog j z.re) (T.geometry.sidePower + 1) ≤
      G_bd * Real.rpow (T.path.referenceLog j z.re) (T.geometry.sidePower + 1) :=
    mul_le_mul_of_nonneg_right hG hrpow_pos.le
  exact ⟨hLj, (div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_le).trans h1⟩

theorem chartBackground_of_evaluation_local {G : PrimitiveFlagMap model D}
    {word : List (Fin a)} {array : PairedArray m n b} {E : FlagChartExtension D}
    (J : FlagRawJet G word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation (J.toCore hm) T) :
    ∀ sign j z, z ∈ (T.geometry.room sign j).domain → ∀ l,
      (T.geometry.determination sign j).background z l = E.background (T.ordinary.value z) l := by
  intro sign j z hz l
  rw [← Ev.background_identity sign j l z hz]
  obtain ⟨W, r, _, hzW, _, hloc⟩ := (Ev.background sign j l).locally_represented z hz
  have hjet := (hloc z ⟨hzW, hz⟩).2 []
  have hB : ((J.toCore hm).background sign j l).value r (T.input z) =
      E.background (complexOrdinaryPart (T.input z)) l :=
    FlagRawJet.flagBackgroundRaw_zero (E := E) l j.castSucc r (T.input z)
  rw [hjet]
  exact hB.trans (congrArg (fun p => E.background p l) (complexOrdinaryPart_test_input_local T z))

theorem flagScales_input_eq_scale_local {R : PacketRequest m n k b}
    (E : FlagChartExtension D) (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hbg : ∀ l, (T.geometry.determination sign j).background z l =
      E.background (T.ordinary.value z) l)
    (l : Fin m) :
    flagScales E (T.input z) l = (T.geometry.determination sign j).scale l z := by
  let Z : Fin m → ℂ := fun u => (T.geometry.determination sign j).scale u z
  have hz_in := T.geometry.domain_inside sign j hz
  have hfixed : flagScaleStep F (E.background (complexOrdinaryPart (T.input z)))
      (complexFreePart (T.input z)) Z = Z := by
    funext u
    rw [complexOrdinaryPart_test_input_local T z]
    by_cases hu : u ∈ Set.range F.freeNode
    · rw [flagScaleStep_free_local _ _ _ hu]
      let l' := Classical.choose hu
      have hl' : F.freeNode l' = u := Classical.choose_spec hu
      have hfree : complexFreePart (T.input z) l' = Complex.exp (T.path.freeLog z l') := by
        simp [complexFreePart, PacketTest.input, Fin.append_right]
      rw [show Classical.choose hu = l' from rfl, hfree]
      dsimp [Z, BandDetermination.scale]
      rw [← hl', (T.geometry.determination sign j).free_identity z hz_in l']
    · rw [flagScaleStep_dependent_local _ _ _ hu, ← hbg u]
      dsimp [Z, BandDetermination.scale]
      rw [← (T.geometry.determination sign j).dependency_identity z hz_in u hu]
  exact congrFun (flagScaleVector_eq_fixed_local F _ _ Z hfixed) l

def slotDirection_local {d : ℕ} (slot : ComplexDerivativeSlot d) : ComplexSpace d :=
  Pi.single slot.1 (if slot.2 then Complex.I else 1)

theorem fderiv_real_eq_complex_apply_local {d : ℕ} {g : ComplexSpace d → ℂ}
    {y v : ComplexSpace d} (hg : DifferentiableAt ℂ g y) :
    (fderiv ℝ g y) v = (fderiv ℂ g y) v := by
  rw [hg.fderiv_restrictScalars ℝ]
  rfl

theorem fderiv_slice_deriv_local {d : ℕ} {g : ComplexSpace d → ℂ}
    {x v : ComplexSpace d} (hg : DifferentiableAt ℂ g x) :
    (fderiv ℝ g x) v = deriv (fun w : ℂ => g (x + w • v)) 0 := by
  have h1 : HasDerivAt (fun w : ℂ => w • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).smul_const v
    rw [one_smul] at h
    exact h
  have hline : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
    have h2 := (hasDerivAt_const (0 : ℂ) x).add h1
    rw [zero_add] at h2
    exact h2
  have e0 : (fun w : ℂ => x + w • v) (0 : ℂ) = x := by simp
  have hg0 : DifferentiableAt ℂ g ((fun w : ℂ => x + w • v) 0) := by
    rw [e0]; exact hg
  have hcomp := fderiv_comp_deriv (f := fun w : ℂ => x + w • v) (x := 0) hg0 hline.differentiableAt
  rw [hline.deriv] at hcomp
  simp only [zero_smul, add_zero] at hcomp
  rw [fderiv_real_eq_complex_apply_local hg]
  simpa only [Function.comp_def] using hcomp.symm

theorem complexIndependentJet_cons_slice_local {d : ℕ} {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {slot : ComplexDerivativeSlot d}
    {w : List (ComplexDerivativeSlot d)}
    (hf : DifferentiableAt ℂ (complexIndependentJet w f) x) :
    complexIndependentJet (slot :: w) f x =
      deriv (fun t : ℂ => complexIndependentJet w f (x + t • slotDirection_local slot)) 0 := by
  obtain ⟨j, im⟩ := slot
  simp only [complexIndependentJet, slotDirection_local]
  exact fderiv_slice_deriv_local hf

theorem analyticOnNhd_complexIndependentJet_local {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (w : List (ComplexDerivativeSlot d)) :
    AnalyticOnNhd ℂ (complexIndependentJet w f) U := by
  induction w with
  | nil => simpa only [complexIndependentJet] using hf
  | cons slot rest ih =>
      obtain ⟨j, im⟩ := slot
      have hdiff : ∀ y ∈ U, DifferentiableAt ℂ (complexIndependentJet rest f) y :=
        fun y hy => (ih y hy).differentiableAt
      have hCval : ∀ y ∈ U, (fderiv ℂ (complexIndependentJet rest f) y)
          (slotDirection_local (j, im)) =
          complexIndependentJet ((j, im) :: rest) f y := by
        intro y hy
        simp only [complexIndependentJet, slotDirection_local]
        exact (fderiv_real_eq_complex_apply_local (hdiff y hy)).symm
      have happ : AnalyticOnNhd ℂ
          (fun y => (fderiv ℂ (complexIndependentJet rest f) y)
            (slotDirection_local (j, im))) U :=
        (ContinuousLinearMap.apply ℂ ℂ (slotDirection_local (j, im))).comp_analyticOnNhd
          (AnalyticOnNhd.fderiv ih)
      exact AnalyticOnNhd.congr' happ
        (Filter.eventuallyEq_of_mem hU.mem_nhdsSet_self fun y hy => hCval y hy)

theorem norm_slot_direction_local {d : ℕ} (slot : ComplexDerivativeSlot d) :
    ‖slotDirection_local slot‖ = 1 := by
  obtain ⟨j, im⟩ := slot
  simp only [slotDirection_local, Pi.norm_single]
  by_cases h : im <;> simp [h, Complex.norm_I]

theorem complexIndependentJet_bound_of_ball_local {d : ℕ} {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {R M : ℝ}
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    (w : List (ComplexDerivativeSlot d)) {δ : ℝ} (hδ : 0 < δ)
    {y : ComplexSpace d} (hy : y ∈ Metric.ball x (R - w.length * δ)) :
    ‖complexIndependentJet w f y‖ ≤ M / δ ^ w.length := by
  induction w generalizing y with
  | nil =>
      simp only [complexIndependentJet, List.length_nil, Nat.cast_zero, zero_mul,
        sub_zero, pow_zero, div_one] at hy ⊢
      exact hbnd y hy
  | cons slot rest ih =>
      obtain ⟨j, im⟩ := slot
      have hlen : ((((j, im) :: rest).length : ℕ) : ℝ) = (rest.length : ℝ) + 1 := by
        rw [List.length_cons]; push_cast; ring
      rw [hlen] at hy
      have hvn : ‖slotDirection_local (j, im)‖ = 1 := norm_slot_direction_local (j, im)
      have hjetana : AnalyticOnNhd ℂ (complexIndependentJet rest f) (Metric.ball x R) :=
        analyticOnNhd_complexIndependentJet_local Metric.isOpen_ball hana rest
      have hmem0 : dist y x < R - ((rest.length : ℝ) + 1) * δ := Metric.mem_ball.mp hy
      have hnn : (0 : ℝ) ≤ ((rest.length : ℝ) + 1) * δ := mul_nonneg (by positivity) hδ.le
      have hUmem : y ∈ Metric.ball x R := Metric.mem_ball.mpr (by linarith)
      have hdiffAtC : DifferentiableAt ℂ (complexIndependentJet rest f) y :=
        (hjetana.differentiableOn).differentiableAt (Metric.isOpen_ball.mem_nhds hUmem)
      rw [complexIndependentJet_cons_slice_local hdiffAtC]
      have hSana : AnalyticOnNhd ℂ
          (fun t : ℂ => complexIndependentJet rest f (y + t • slotDirection_local (j, im)))
          ((fun t : ℂ => y + t • slotDirection_local (j, im)) ⁻¹' (Metric.ball x R)) := by
        intro t ht
        have hline : AnalyticAt ℂ (fun u : ℂ => y + u • slotDirection_local (j, im)) t :=
          analyticAt_const.add (analyticAt_id.smul analyticAt_const)
        have hpt' : y + t • slotDirection_local (j, im) ∈ Metric.ball x R := ht
        exact analyticAt_comp_local (hjetana _ hpt') hline
      have hsub : Metric.closedBall (0 : ℂ) δ ⊆
          (fun t : ℂ => y + t • slotDirection_local (j, im)) ⁻¹' (Metric.ball x R) := by
        intro t ht
        have htnorm : ‖t‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        show y + t • slotDirection_local (j, im) ∈ Metric.ball x R
        apply Metric.mem_ball.mpr
        have htri : dist (y + t • slotDirection_local (j, im)) x ≤ dist y x + ‖t‖ := by
          have e2 : (y + t • slotDirection_local (j, im)) - x =
              (y - x) + t • slotDirection_local (j, im) := by abel
          calc dist (y + t • slotDirection_local (j, im)) x
            _ = ‖(y - x) + t • slotDirection_local (j, im)‖ := by rw [dist_eq_norm, e2]
            _ ≤ ‖y - x‖ + ‖t • slotDirection_local (j, im)‖ := norm_add_le _ _
            _ = dist y x + ‖t‖ := by rw [dist_eq_norm, norm_smul, hvn, mul_one]
        have hlδ : (0 : ℝ) ≤ (rest.length : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
        linarith
      have hdiffCl : DiffContOnCl ℂ
          (fun t : ℂ => complexIndependentJet rest f (y + t • slotDirection_local (j, im)))
          (Metric.ball (0 : ℂ) δ) :=
        hSana.differentiableOn.diffContOnCl_ball hsub
      have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) δ,
          ‖complexIndependentJet rest f (y + z • slotDirection_local (j, im))‖ ≤
            M / δ ^ rest.length := by
        intro z hz
        have hznorm : ‖z‖ = δ := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
        refine ih (Metric.mem_ball.mpr ?_)
        have htri : dist (y + z • slotDirection_local (j, im)) x ≤ dist y x + δ := by
          have e2 : (y + z • slotDirection_local (j, im)) - x =
              (y - x) + z • slotDirection_local (j, im) := by abel
          calc dist (y + z • slotDirection_local (j, im)) x
            _ = ‖(y - x) + z • slotDirection_local (j, im)‖ := by rw [dist_eq_norm, e2]
            _ ≤ ‖y - x‖ + ‖z • slotDirection_local (j, im)‖ := norm_add_le _ _
            _ = dist y x + δ := by rw [dist_eq_norm, norm_smul, hvn, hznorm, mul_one]
        linarith
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdiffCl hsphere
      have hpow : (M / δ ^ rest.length) / δ = M / δ ^ (rest.length + 1) := by
        rw [pow_succ, div_div]
      rw [hpow] at hcauchy
      rw [List.length_cons]
      exact hcauchy

theorem exists_lipschitz_on_double_ball_local {g : ComplexSpace n → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : AnalyticOnNhd ℂ g (Metric.ball (complexify b) (4 * ρ))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w₀ w, w₀ ∈ Metric.ball (complexify b) (2 * ρ) →
      w ∈ Metric.ball (complexify b) (2 * ρ) → ‖g w - g w₀‖ ≤ L * ‖w - w₀‖ := by
  have hK_sub : Metric.closedBall (complexify b) (3 * ρ) ⊆
      Metric.ball (complexify b) (4 * ρ) := fun z hz =>
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith))
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (complexify b) (3 * ρ)).exists_bound_of_continuousOn
    (hg.continuousOn.mono hK_sub)
  let M₁ : ℝ := max 0 M₀
  have hM₁_nn : 0 ≤ M₁ := le_max_left _ _
  have hbnd_3ρ : ∀ z ∈ Metric.ball (complexify b) (3 * ρ), ‖g z‖ ≤ M₁ := fun z hz =>
    (hM₀ z (Metric.ball_subset_closedBall hz)).trans (le_max_right _ _)
  have hana_3ρ : AnalyticOnNhd ℂ g (Metric.ball (complexify b) (3 * ρ)) :=
    hg.mono fun z hz => Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hz) (by linarith))
  let L : ℝ := 2 * (n : ℝ) * (M₁ / ρ)
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  have hslot_bd : ∀ y ∈ Metric.ball (complexify b) (2 * ρ), ∀ slot : ComplexDerivativeSlot n,
      ‖complexIndependentJet [slot] g y‖ ≤ M₁ / ρ := by
    intro y hy slot
    have hy' : y ∈ Metric.ball (complexify b) (3 * ρ - ([slot].length : ℝ) * ρ) := by
      simp only [List.length_singleton, Nat.cast_one, one_mul]
      rwa [show 3 * ρ - ρ = 2 * ρ by ring]
    simpa only [List.length_singleton, pow_one] using
      complexIndependentJet_bound_of_ball_local hana_3ρ hbnd_3ρ [slot] hρ hy'
  have hop : ∀ y ∈ Metric.ball (complexify b) (2 * ρ), ‖fderiv ℝ g y‖ ≤ L := by
    intro y hy
    refine (fderiv ℝ g y).opNorm_le_bound hL_nn fun v => ?_
    have hv_eq : v = ∑ idx : Fin n,
        ((v idx).re • (Pi.single idx (1 : ℂ) : ComplexSpace n) +
          (v idx).im • (Pi.single idx Complex.I : ComplexSpace n)) := by
      funext q
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single q]
      · simp only [Pi.single_eq_same, Complex.real_smul, mul_one]
        exact (Complex.re_add_im (v q)).symm
      · intro idx _ hne
        simp [Pi.single_eq_of_ne hne.symm]
      · intro hq
        exact absurd (Finset.mem_univ q) hq
    have hDv : (fderiv ℝ g y) v = ∑ idx : Fin n,
        ((v idx).re • complexIndependentJet [(idx, false)] g y +
          (v idx).im • complexIndependentJet [(idx, true)] g y) := by
      conv_lhs => rw [hv_eq]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro idx _
      rw [map_add, map_smul, map_smul]
      rfl
    rw [hDv]
    have hterm : ∀ idx ∈ (Finset.univ : Finset (Fin n)),
        ‖(v idx).re • complexIndependentJet [(idx, false)] g y +
            (v idx).im • complexIndependentJet [(idx, true)] g y‖ ≤
          2 * (M₁ / ρ) * ‖v‖ := by
      intro idx _
      have hre : |(v idx).re| ≤ ‖v‖ :=
        (Complex.abs_re_le_norm (v idx)).trans (norm_le_pi_norm v idx)
      have him : |(v idx).im| ≤ ‖v‖ :=
        (Complex.abs_im_le_norm (v idx)).trans (norm_le_pi_norm v idx)
      have hb0 := hslot_bd y hy (idx, false)
      have hb1 := hslot_bd y hy (idx, true)
      calc ‖(v idx).re • complexIndependentJet [(idx, false)] g y +
            (v idx).im • complexIndependentJet [(idx, true)] g y‖
        _ ≤ ‖(v idx).re • complexIndependentJet [(idx, false)] g y‖ +
            ‖(v idx).im • complexIndependentJet [(idx, true)] g y‖ := norm_add_le _ _
        _ = |(v idx).re| * ‖complexIndependentJet [(idx, false)] g y‖ +
            |(v idx).im| * ‖complexIndependentJet [(idx, true)] g y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖v‖ * (M₁ / ρ) + ‖v‖ * (M₁ / ρ) :=
            add_le_add (mul_le_mul hre hb0 (norm_nonneg _) (norm_nonneg v))
              (mul_le_mul him hb1 (norm_nonneg _) (norm_nonneg v))
        _ = 2 * (M₁ / ρ) * ‖v‖ := by ring
    calc ‖∑ idx : Fin n, ((v idx).re • complexIndependentJet [(idx, false)] g y +
            (v idx).im • complexIndependentJet [(idx, true)] g y)‖
      _ ≤ ∑ idx : Fin n, 2 * (M₁ / ρ) * ‖v‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = L * ‖v‖ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, L]; ring
  have hdiffR : ∀ y ∈ Metric.ball (complexify b) (2 * ρ), DifferentiableAt ℝ g y := fun y hy =>
    (hg y (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hy) (by linarith)))).differentiableAt.restrictScalars ℝ
  exact ⟨L, hL_nn, fun w₀ w hw₀ hw =>
    (convex_ball (complexify b) (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le hdiffR hop hw₀ hw⟩

theorem flagScaleVector_fixed_local (B : ComplexSpace m) (X_free : ComplexSpace k) :
    flagScaleStep F B X_free (flagScaleVector F B X_free) = flagScaleVector F B X_free := by
  let S := flagScaleStep F B X_free
  have hstab : ∀ μ v, ∀ hv : v < m, m - v = μ → ∀ d, μ ≤ d →
      (S^[d + 1] 0) ⟨v, hv⟩ = (S^[d] 0) ⟨v, hv⟩ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro v hv hμ d hd
      cases d with
      | zero => omega
      | succ d' =>
          have hL : (S^[d' + 1 + 1] 0) ⟨v, hv⟩ = flagScaleStep F B X_free (S^[d' + 1] 0) ⟨v, hv⟩ := by
            rw [Function.iterate_succ_apply' S (d' + 1) 0]
          have hR : (S^[d' + 1] 0) ⟨v, hv⟩ = flagScaleStep F B X_free (S^[d'] 0) ⟨v, hv⟩ := by
            rw [Function.iterate_succ_apply' S d' 0]
          rw [hL, hR]
          by_cases hfree : (⟨v, hv⟩ : Fin m) ∈ Set.range F.freeNode
          · rw [flagScaleStep_free_local _ _ _ hfree, flagScaleStep_free_local _ _ _ hfree]
          · have hsum : (∑ u, (F.coefficient ⟨v, hv⟩ u : ℂ) * (S^[d' + 1] 0 u)) =
                ∑ u, (F.coefficient ⟨v, hv⟩ u : ℂ) * (S^[d'] 0 u) := by
              apply Finset.sum_congr rfl
              intro u _
              by_cases hz : F.coefficient ⟨v, hv⟩ u = 0
              · simp [hz]
              · have hlt : v < u.val := by
                  by_contra hn
                  exact hz (F.triangular ⟨v, hv⟩ u (Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hn)))
                rw [ih (m - u.val) (by omega) u.val u.isLt rfl d' (by omega)]
            rw [flagScaleStep_dependent_local _ _ _ hfree,
              flagScaleStep_dependent_local _ _ _ hfree, hsum]
  funext u
  have h := hstab (m - u.val) u.val u.isLt rfl m (by omega)
  rwa [Function.iterate_succ_apply' S m 0] at h

theorem flagScaleVector_perturb_local (j : Fin m) {B B' : ComplexSpace m}
    {X_free X_free' : ComplexSpace k} {W δ' : ℝ} (hW : 1 ≤ W) (hδ : 0 ≤ δ')
    (hZ : ∀ l, j ≤ l → ‖flagScaleVector F B X_free l‖ ≤ W)
    (hB : ∀ l, ‖B' l - B l‖ ≤ δ')
    (hX : ∀ l, j ≤ F.freeNode l → ‖X_free' l - X_free l‖ ≤ δ')
    (hsmall : δ' * (4 * (1 + ∑ u, ∑ l, |F.coefficient u l|) * W) ^ m ≤ 1) :
    ∀ l, j ≤ l → ‖flagScaleVector F B' X_free' l - flagScaleVector F B X_free l‖ ≤
      δ' * (4 * (1 + ∑ u, ∑ l, |F.coefficient u l|) * W) ^ m := by
  let Z := flagScaleVector F B X_free
  let Z' := flagScaleVector F B' X_free'
  let Sc : ℝ := ∑ u : Fin m, ∑ l : Fin m, |F.coefficient u l|
  have hSc_nn : 0 ≤ Sc := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let Q : ℝ := 4 * (1 + Sc) * W
  have hQ_ge4 : 4 ≤ Q := by dsimp [Q]; nlinarith
  have hQ1 : 1 ≤ Q := by linarith
  have hind : ∀ d : ℕ, ∀ l : Fin m, m - 1 - l.val = d → j ≤ l →
      ‖Z' l - Z l‖ ≤ δ' * Q ^ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro l hd hjl
      have hZ_eq : Z l = flagScaleStep F B X_free Z l :=
        (congrFun (flagScaleVector_fixed_local B X_free) l).symm
      have hZ'_eq : Z' l = flagScaleStep F B' X_free' Z' l :=
        (congrFun (flagScaleVector_fixed_local B' X_free') l).symm
      rw [hZ'_eq, hZ_eq]
      by_cases hfree : l ∈ Set.range F.freeNode
      · rw [flagScaleStep_free_local _ _ _ hfree, flagScaleStep_free_local _ _ _ hfree]
        have hl_eq : F.freeNode (Classical.choose hfree) = l := Classical.choose_spec hfree
        have h1 : ‖X_free' (Classical.choose hfree) - X_free (Classical.choose hfree)‖ ≤ δ' :=
          hX (Classical.choose hfree) (by rwa [hl_eq])
        exact h1.trans (le_mul_of_one_le_right hδ (one_le_pow₀ hQ1))
      · rw [flagScaleStep_dependent_local _ _ _ hfree, flagScaleStep_dependent_local _ _ _ hfree]
        obtain ⟨u₀, hlu₀, -, -⟩ := F.leading l hfree
        have hd_pos : 1 ≤ d := by have := u₀.isLt; have := Fin.lt_def.mp hlu₀; omega
        let d' : ℕ := d - 1
        have hd_succ : d = d' + 1 := by omega
        let z₁ : ℂ := (∑ u, (F.coefficient l u : ℂ) * Z u) + B l
        let z₂ : ℂ := (∑ u, (F.coefficient l u : ℂ) * Z' u) + B' l
        let Δ : ℂ := z₂ - z₁
        have hexp_diff : Complex.exp z₂ - Complex.exp z₁ = Z l * (Complex.exp Δ - 1) := by
          have hz1_eq : Complex.exp z₁ = Z l := by
            rw [hZ_eq, flagScaleStep_dependent_local _ _ _ hfree]
          rw [← hz1_eq]
          calc Complex.exp z₂ - Complex.exp z₁
            _ = Complex.exp (z₁ + Δ) - Complex.exp z₁ := by dsimp [Δ]; ring_nf
            _ = Complex.exp z₁ * (Complex.exp Δ - 1) := by rw [Complex.exp_add]; ring
        have hΔ_eq : Δ = (∑ u, (F.coefficient l u : ℂ) * (Z' u - Z u)) + (B' l - B l) := by
          dsimp [Δ, z₁, z₂]
          have h1 : (∑ u, (F.coefficient l u : ℂ) * Z' u) -
              (∑ u, (F.coefficient l u : ℂ) * Z u) =
              ∑ u, (F.coefficient l u : ℂ) * (Z' u - Z u) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun u _ => (mul_sub _ _ _).symm
          linear_combination h1
        have hterm : ∀ u ∈ (Finset.univ : Finset (Fin m)),
            ‖(F.coefficient l u : ℂ) * (Z' u - Z u)‖ ≤
              |F.coefficient l u| * (δ' * Q ^ d') := by
          intro u _
          by_cases hlu : l < u
          · have hu_d : m - 1 - u.val ≤ d' := by
              have := Fin.lt_def.mp hlu; omega
            have hu_ih := ih (m - 1 - u.val) (by omega) u rfl (hjl.trans hlu.le)
            have hu_bd : ‖Z' u - Z u‖ ≤ δ' * Q ^ d' :=
              hu_ih.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 hu_d) hδ)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hu_bd (abs_nonneg _)
          · have htri : F.coefficient l u = 0 := F.triangular l u (not_lt.mp hlu)
            simp [htri]
        have hrow_le : ∑ u : Fin m, |F.coefficient l u| ≤ Sc :=
          Finset.single_le_sum (f := fun v : Fin m => ∑ u : Fin m, |F.coefficient v u|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l)
        have hsum_bd : ‖∑ u, (F.coefficient l u : ℂ) * (Z' u - Z u)‖ ≤ Sc * (δ' * Q ^ d') := by
          calc ‖∑ u, (F.coefficient l u : ℂ) * (Z' u - Z u)‖
            _ ≤ ∑ u : Fin m, |F.coefficient l u| * (δ' * Q ^ d') :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
            _ = (∑ u : Fin m, |F.coefficient l u|) * (δ' * Q ^ d') := (Finset.sum_mul _ _ _).symm
            _ ≤ Sc * (δ' * Q ^ d') :=
                mul_le_mul_of_nonneg_right hrow_le (mul_nonneg hδ (pow_nonneg (by positivity) _))
        have hB_bd : ‖B' l - B l‖ ≤ δ' * Q ^ d' :=
          (hB l).trans (le_mul_of_one_le_right hδ (one_le_pow₀ hQ1))
        have hΔ_bd : ‖Δ‖ ≤ (1 + Sc) * (δ' * Q ^ d') := by
          rw [hΔ_eq]
          calc ‖(∑ u, (F.coefficient l u : ℂ) * (Z' u - Z u)) + (B' l - B l)‖
            _ ≤ ‖∑ u, (F.coefficient l u : ℂ) * (Z' u - Z u)‖ + ‖B' l - B l‖ := norm_add_le _ _
            _ ≤ Sc * (δ' * Q ^ d') + δ' * Q ^ d' := add_le_add hsum_bd hB_bd
            _ = (1 + Sc) * (δ' * Q ^ d') := by ring
        have hd_le_m : d ≤ m := by omega
        have hΔ_le_one : ‖Δ‖ ≤ 1 := by
          have h1 : 4 * ((1 + Sc) * (δ' * Q ^ d')) ≤ δ' * Q ^ d := by
            rw [hd_succ, pow_succ]
            have hnn : 0 ≤ 4 * (1 + Sc) * δ' * Q ^ d' :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hδ)
                (pow_nonneg (by linarith) _)
            have hm := mul_le_mul_of_nonneg_left hW hnn
            have hQ_def : δ' * (Q ^ d' * Q) = (4 * (1 + Sc) * δ' * Q ^ d') * W := by
              dsimp [Q]; ring
            linarith
          have h2 : δ' * Q ^ d ≤ δ' * Q ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 hd_le_m) hδ
          linarith
        have hexp_le : ‖Complex.exp Δ - 1‖ ≤ 2 * ‖Δ‖ := Complex.norm_exp_sub_one_le hΔ_le_one
        change ‖Complex.exp z₂ - Complex.exp z₁‖ ≤ δ' * Q ^ d
        rw [hexp_diff, norm_mul]
        calc ‖Z l‖ * ‖Complex.exp Δ - 1‖
          _ ≤ W * (2 * ((1 + Sc) * (δ' * Q ^ d'))) :=
              mul_le_mul (hZ l hjl) (hexp_le.trans (mul_le_mul_of_nonneg_left hΔ_bd zero_le_two))
                (norm_nonneg _) (by positivity)
          _ ≤ 2 * (W * ((1 + Sc) * (δ' * Q ^ d'))) := by ring_nf; exact le_rfl
          _ ≤ 4 * (W * ((1 + Sc) * (δ' * Q ^ d'))) := by
              have : 0 ≤ W * ((1 + Sc) * (δ' * Q ^ d')) := by positivity
              linarith
          _ = δ' * Q ^ d := by rw [hd_succ, pow_succ]; dsimp [Q]; ring
  intro l hjl
  have hd_le : m - 1 - l.val ≤ m := by omega
  exact (hind (m - 1 - l.val) l rfl hjl).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 hd_le) hδ)

theorem additivePoint_motion_from_band (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) {j : Fin m} (hji : j ≤ additiveOuterLeadNode hmodel G)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ W : ℝ, 1 ≤ W →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveChartRadius G) →
        (∀ l, j ≤ l → ‖flagScales (additiveBaseExtension D) x₀ l‖ ≤ W) →
        ‖x - x₀‖ < 1 / (C₀ * W) ^ (m + 1) →
        complexOrdinaryPart x ∈ (additiveBaseChartData G).ordinaryDomain ∧
        ‖((additiveBaseChartData G).point x).1 - ((additiveBaseChartData G).point x₀).1‖ < δ ∧
        ‖((additiveBaseChartData G).point x).2.1 - ((additiveBaseChartData G).point x₀).2.1‖ < δ ∧
        ‖((additiveBaseChartData G).point x).2.2 - ((additiveBaseChartData G).point x₀).2.2‖ < δ ∧
        ‖((additiveBaseChartData G).point x₀).2.1‖ ≤ C₀ * W := by
  have hm_pos : 0 < m := additiveMap_nodes_pos hmodel G
  let ρ := additiveChartRadius G
  have hρ : 0 < ρ := additiveChartRadius_pos G
  let E₀ := additiveBaseExtension D
  let Y₀ := additiveBaseChartData G
  have hball4 : Metric.ball (complexify b) (4 * ρ) ⊆ Y₀.ordinaryDomain :=
    ball_additiveChartRadius G
  have hbg_lip : ∀ l : Fin m, ∃ Lb_l : ℝ, 0 ≤ Lb_l ∧
      ∀ w₀ w, w₀ ∈ Metric.ball (complexify b) (2 * ρ) → w ∈ Metric.ball (complexify b) (2 * ρ) →
        ‖E₀.background w l - E₀.background w₀ l‖ ≤ Lb_l * ‖w - w₀‖ := fun l =>
    exists_lipschitz_on_double_ball_local hρ
      ((E₀.background_analytic l).mono fun _ hz => (hball4 hz).1.1.1)
  choose Lb_fn hLb_nn hLb_bd using hbg_lip
  let Lb : ℝ := ∑ l : Fin m, Lb_fn l
  have hLb_nonneg : 0 ≤ Lb := Finset.sum_nonneg fun l _ => hLb_nn l
  obtain ⟨Lc0, hLc0_nn, hLc0⟩ := exists_lipschitz_on_double_ball_local hρ
    (Y₀.clock0.analytic.mono fun _ hz => (hball4 hz).1.1.2)
  obtain ⟨Lc1, hLc1_nn, hLc1⟩ := exists_lipschitz_on_double_ball_local hρ
    (Y₀.clock1.analytic.mono fun _ hz => (hball4 hz).1.2)
  have hbnd_lip : ∀ idx : Fin a, ∃ Ld_i : ℝ, 0 ≤ Ld_i ∧
      ∀ w₀ w, w₀ ∈ Metric.ball (complexify b) (2 * ρ) → w ∈ Metric.ball (complexify b) (2 * ρ) →
        ‖(Y₀.bounded idx).value w - (Y₀.bounded idx).value w₀‖ ≤ Ld_i * ‖w - w₀‖ := fun idx =>
    exists_lipschitz_on_double_ball_local hρ
      ((Y₀.bounded idx).analytic.mono fun _ hz => Set.mem_iInter.mp (hball4 hz).2 idx)
  choose Ld_fn hLd_nn hLd_bd using hbnd_lip
  let Ld : ℝ := ∑ idx : Fin a, Ld_fn idx
  have hLd_nonneg : 0 ≤ Ld := Finset.sum_nonneg fun idx _ => hLd_nn idx
  let Lc : ℝ := Lc0 + Lc1
  have hLc_nonneg : 0 ≤ Lc := add_nonneg hLc0_nn hLc1_nn
  obtain ⟨Mc₀, hMc₀⟩ := (isCompact_closedBall (complexify b) ρ).exists_bound_of_continuousOn
    (Y₀.clock1.analytic.continuousOn.mono fun z hz =>
      (hball4 (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith)))).1.2)
  let Mc : ℝ := max 0 Mc₀
  have hMc_nn : 0 ≤ Mc := le_max_left _ _
  let Sc : ℝ := ∑ u : Fin m, ∑ l : Fin m, |F.coefficient u l|
  have hSc_nn : 0 ≤ Sc := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let c0 := clockCoefficients_local (G.clockExpression 0)
  let c1 := clockCoefficients_local (G.clockExpression 1)
  let Sk : ℝ := ∑ l : Fin m, (|c0 l| + |c1 l|)
  have hSk_nn : 0 ≤ Sk := Finset.sum_nonneg fun _ _ => by positivity
  let C₀ : ℝ := max 1 (max (1 / ρ)
    (max (4 * (1 + Sc) * (1 + Lb)) (max (4 * (Sk + Lc + Ld + 1) / δ) (Sk + Mc))))
  have hC₀1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₀_ρ : 1 / ρ ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₀_sc : 4 * (1 + Sc) * (1 + Lb) ≤ C₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC₀_δ : 4 * (Sk + Lc + Ld + 1) / δ ≤ C₀ :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hC₀_mc : Sk + Mc ≤ C₀ :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hc1_before : ∀ l : Fin m, l < j → c1 l = 0 := by
    intro l hlj
    have h1 := additiveMap_clockExpression_one hmodel G
    dsimp [c1]
    rw [h1]
    exact (Classical.choose_spec
      (G.primary (additiveOuterPrimaryIndex hmodel G)).positive_leading).2 l
      (lt_of_lt_of_le hlj hji)
  have hc0_before : ∀ l : Fin m, l < j → c0 l = 0 := by
    intro l hlj
    dsimp [c0]
    cases hc : G.clockExpression 0 with
    | ordinary _ => rfl
    | primary r0 =>
        have hil := (inner_retirement_order_local hmodel G hc).1
        exact (Classical.choose_spec (G.primary r0).positive_leading).2 l
          (lt_trans (lt_of_lt_of_le hlj hji) hil)
  refine ⟨C₀, hC₀1, fun W hW x₀ x hx₀_ball hZ hx_dist => ?_⟩
  let r : ℝ := 1 / (C₀ * W) ^ (m + 1)
  have hCW1 : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀1 hW
  have hCW_ge : C₀ ≤ C₀ * W := le_mul_of_one_le_right hC₀_pos.le hW
  have hpow_ge : C₀ ≤ (C₀ * W) ^ (m + 1) :=
    hCW_ge.trans (le_self_pow₀ hCW1 (Nat.succ_ne_zero m))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le_invC₀ : r ≤ 1 / C₀ :=
    one_div_le_one_div_of_le hC₀_pos hpow_ge
  have hr_le_ρ : r ≤ ρ := by
    have h1 : 1 / C₀ ≤ ρ := by
      rw [div_le_iff₀ hC₀_pos]
      have := (div_le_iff₀ hρ).mp hC₀_ρ
      linarith
    exact hr_le_invC₀.trans h1
  have hord_diff : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg (x - x₀))]
    intro idx
    exact norm_le_pi_norm (x - x₀) (Fin.castAdd k idx)
  have hord_x_2ρ : complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * ρ) := by
    rw [Metric.mem_ball]
    have hd0 : dist (complexOrdinaryPart x₀) (complexify b) < ρ := Metric.mem_ball.mp hx₀_ball
    have hd1 : dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) < r := by
      rw [dist_eq_norm]; exact lt_of_le_of_lt hord_diff hx_dist
    linarith [dist_triangle (complexOrdinaryPart x) (complexOrdinaryPart x₀) (complexify b)]
  have hord_x₀_2ρ : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (2 * ρ) :=
    Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hx₀_ball) (by linarith))
  have hord_dom : complexOrdinaryPart x ∈ Y₀.ordinaryDomain :=
    hball4 (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hord_x_2ρ) (by linarith)))
  -- Perturbation of scales >= j:
  let δ' : ℝ := (1 + Lb) * r
  have hδ'_nn : 0 ≤ δ' := by dsimp [δ']; positivity
  have hbg_move : ∀ l : Fin m,
      ‖E₀.background (complexOrdinaryPart x) l - E₀.background (complexOrdinaryPart x₀) l‖ ≤ δ' := by
    intro l
    have h1 := hLb_bd l _ _ hord_x₀_2ρ hord_x_2ρ
    have h2 : Lb_fn l ≤ Lb := Finset.single_le_sum (fun u _ => hLb_nn u) (Finset.mem_univ l)
    calc ‖E₀.background (complexOrdinaryPart x) l - E₀.background (complexOrdinaryPart x₀) l‖
      _ ≤ Lb_fn l * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := h1
      _ ≤ Lb * r := mul_le_mul h2 (hord_diff.trans hx_dist.le) (norm_nonneg _) hLb_nonneg
      _ ≤ (1 + Lb) * r := mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
  have hfree_move : ∀ l' : Fin k, j ≤ F.freeNode l' →
      ‖complexFreePart x l' - complexFreePart x₀ l'‖ ≤ δ' := by
    intro l' _
    have h1 : ‖complexFreePart x l' - complexFreePart x₀ l'‖ ≤ ‖x - x₀‖ :=
      norm_le_pi_norm (x - x₀) (Fin.natAdd n l')
    calc ‖complexFreePart x l' - complexFreePart x₀ l'‖
      _ ≤ r := h1.trans hx_dist.le
      _ = 1 * r := (one_mul r).symm
      _ ≤ (1 + Lb) * r := mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
  have hscale_prod_le_invC₀ : δ' * (4 * (1 + Sc) * W) ^ m ≤ 1 / C₀ := by
    let m' : ℕ := m - 1
    have hm_eq : m = m' + 1 := (Nat.sub_add_cancel hm_pos).symm
    have h4Sc_le : 4 * (1 + Sc) ≤ C₀ := by
      have : 4 * (1 + Sc) * 1 ≤ 4 * (1 + Sc) * (1 + Lb) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h4ScW_le : 4 * (1 + Sc) * W ≤ C₀ * W :=
      mul_le_mul_of_nonneg_right h4Sc_le (by positivity)
    have hpow_m' : (4 * (1 + Sc) * W) ^ m' ≤ (C₀ * W) ^ m' :=
      pow_le_pow_left₀ (by positivity) h4ScW_le m'
    have hnum_le : C₀ * ((1 + Lb) * (4 * (1 + Sc) * W) ^ m) ≤ (C₀ * W) ^ (m + 1) := by
      rw [hm_eq, pow_succ (4 * (1 + Sc) * W) m']
      calc C₀ * ((1 + Lb) * ((4 * (1 + Sc) * W) ^ m' * (4 * (1 + Sc) * W)))
        _ = C₀ * ((4 * (1 + Sc) * (1 + Lb)) * W) * (4 * (1 + Sc) * W) ^ m' := by ring
        _ ≤ (C₀ * W) * (C₀ * W) * (C₀ * W) ^ m' := by
            refine mul_le_mul ?_ hpow_m' (by positivity) (by positivity)
            exact mul_le_mul hCW_ge (mul_le_mul_of_nonneg_right hC₀_sc (by positivity))
              (by positivity) (by positivity)
        _ = (C₀ * W) ^ (m' + 1 + 1) := by rw [pow_succ, pow_succ]; ring
    have hrew : δ' * (4 * (1 + Sc) * W) ^ m =
        ((1 + Lb) * (4 * (1 + Sc) * W) ^ m) / (C₀ * W) ^ (m + 1) := by
      dsimp [δ', r]; ring
    rw [hrew, div_le_div_iff₀ (show 0 < (C₀ * W) ^ (m + 1) by positivity) hC₀_pos]
    linarith
  have hinvC₀_le_one : 1 / C₀ ≤ 1 := by
    rw [div_le_iff₀ hC₀_pos]
    linarith
  have hscale_diff : ∀ l : Fin m, j ≤ l →
      ‖flagScales E₀ x l - flagScales E₀ x₀ l‖ ≤ 1 / C₀ := fun l hjl =>
    (flagScaleVector_perturb_local j hW hδ'_nn hZ hbg_move hfree_move
      (hscale_prod_le_invC₀.trans hinvC₀_le_one) l hjl).trans hscale_prod_le_invC₀
  have hord_le_invC₀ : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ 1 / C₀ :=
    (hord_diff.trans hx_dist.le).trans hr_le_invC₀
  have hsum_lt_δ : (Sk + Lc + Ld) * (1 / C₀) < δ := by
    have h1 : 4 * (Sk + Lc + Ld + 1) ≤ C₀ * δ := (div_le_iff₀ hδ).mp hC₀_δ
    have h2 : Sk + Lc + Ld < C₀ * δ := by linarith
    have h3 : (Sk + Lc + Ld) * (1 / C₀) = (Sk + Lc + Ld) / C₀ := by ring
    rw [h3, div_lt_iff₀ hC₀_pos]
    linarith
  refine ⟨hord_dom, ?_, ?_, ?_, ?_⟩
  · -- clock0Val perturbation
    have hsub : (Y₀.point x).1 - (Y₀.point x₀).1 =
        (∑ l : Fin m, (c0 l : ℂ) * (flagScales E₀ x l - flagScales E₀ x₀ l)) +
          (Y₀.clock0.value (complexOrdinaryPart x) -
            Y₀.clock0.value (complexOrdinaryPart x₀)) := by
      change (∑ l, (c0 l : ℂ) * flagScales E₀ x l + Y₀.clock0.value (complexOrdinaryPart x)) -
          (∑ l, (c0 l : ℂ) * flagScales E₀ x₀ l + Y₀.clock0.value (complexOrdinaryPart x₀)) = _
      have hs : (∑ l, (c0 l : ℂ) * flagScales E₀ x l) -
          (∑ l, (c0 l : ℂ) * flagScales E₀ x₀ l) =
          ∑ l, (c0 l : ℂ) * (flagScales E₀ x l - flagScales E₀ x₀ l) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => (mul_sub _ _ _).symm
      linear_combination hs
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin m)),
        ‖(c0 l : ℂ) * (flagScales E₀ x l - flagScales E₀ x₀ l)‖ ≤
          (|c0 l| + |c1 l|) * (1 / C₀) := by
      intro l _
      by_cases hjl : j ≤ l
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg (c1 l))) (hscale_diff l hjl)
          (norm_nonneg _) (by positivity)
      · rw [hc0_before l (not_le.mp hjl), Complex.ofReal_zero, zero_mul, norm_zero]
        positivity
    have ho : ‖Y₀.clock0.value (complexOrdinaryPart x) -
        Y₀.clock0.value (complexOrdinaryPart x₀)‖ ≤ Lc * (1 / C₀) := by
      calc ‖Y₀.clock0.value (complexOrdinaryPart x) - Y₀.clock0.value (complexOrdinaryPart x₀)‖
        _ ≤ Lc0 * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := hLc0 _ _ hord_x₀_2ρ hord_x_2ρ
        _ ≤ Lc * (1 / C₀) := mul_le_mul (le_add_of_nonneg_right hLc1_nn) hord_le_invC₀
            (norm_nonneg _) hLc_nonneg
    rw [hsub]
    calc ‖(∑ l, (c0 l : ℂ) * (flagScales E₀ x l - flagScales E₀ x₀ l)) +
          (Y₀.clock0.value (complexOrdinaryPart x) - Y₀.clock0.value (complexOrdinaryPart x₀))‖
      _ ≤ (∑ l, (|c0 l| + |c1 l|) * (1 / C₀)) + Lc * (1 / C₀) :=
          (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) ho)
      _ = (Sk + Lc) * (1 / C₀) := by rw [← Finset.sum_mul]; ring
      _ ≤ (Sk + Lc + Ld) * (1 / C₀) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < δ := hsum_lt_δ
  · -- clock1Val perturbation
    have hsub : (Y₀.point x).2.1 - (Y₀.point x₀).2.1 =
        (∑ l : Fin m, (c1 l : ℂ) * (flagScales E₀ x l - flagScales E₀ x₀ l)) +
          (Y₀.clock1.value (complexOrdinaryPart x) -
            Y₀.clock1.value (complexOrdinaryPart x₀)) := by
      change (∑ l, (c1 l : ℂ) * flagScales E₀ x l + Y₀.clock1.value (complexOrdinaryPart x)) -
          (∑ l, (c1 l : ℂ) * flagScales E₀ x₀ l + Y₀.clock1.value (complexOrdinaryPart x₀)) = _
      have hs : (∑ l, (c1 l : ℂ) * flagScales E₀ x l) -
          (∑ l, (c1 l : ℂ) * flagScales E₀ x₀ l) =
          ∑ l, (c1 l : ℂ) * (flagScales E₀ x l - flagScales E₀ x₀ l) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => (mul_sub _ _ _).symm
      linear_combination hs
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin m)),
        ‖(c1 l : ℂ) * (flagScales E₀ x l - flagScales E₀ x₀ l)‖ ≤
          (|c0 l| + |c1 l|) * (1 / C₀) := by
      intro l _
      by_cases hjl : j ≤ l
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg (c0 l))) (hscale_diff l hjl)
          (norm_nonneg _) (by positivity)
      · rw [hc1_before l (not_le.mp hjl), Complex.ofReal_zero, zero_mul, norm_zero]
        positivity
    have ho : ‖Y₀.clock1.value (complexOrdinaryPart x) -
        Y₀.clock1.value (complexOrdinaryPart x₀)‖ ≤ Lc * (1 / C₀) := by
      calc ‖Y₀.clock1.value (complexOrdinaryPart x) - Y₀.clock1.value (complexOrdinaryPart x₀)‖
        _ ≤ Lc1 * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := hLc1 _ _ hord_x₀_2ρ hord_x_2ρ
        _ ≤ Lc * (1 / C₀) := mul_le_mul (le_add_of_nonneg_left hLc0_nn) hord_le_invC₀
            (norm_nonneg _) hLc_nonneg
    rw [hsub]
    calc ‖(∑ l, (c1 l : ℂ) * (flagScales E₀ x l - flagScales E₀ x₀ l)) +
          (Y₀.clock1.value (complexOrdinaryPart x) - Y₀.clock1.value (complexOrdinaryPart x₀))‖
      _ ≤ (∑ l, (|c0 l| + |c1 l|) * (1 / C₀)) + Lc * (1 / C₀) :=
          (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) ho)
      _ = (Sk + Lc) * (1 / C₀) := by rw [← Finset.sum_mul]; ring
      _ ≤ (Sk + Lc + Ld) * (1 / C₀) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < δ := hsum_lt_δ
  · -- boundedOrd perturbation
    have hbd : ‖(Y₀.point x).2.2 - (Y₀.point x₀).2.2‖ ≤ Ld * (1 / C₀) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro idx
      have h1 := hLd_bd idx _ _ hord_x₀_2ρ hord_x_2ρ
      have h2 : Ld_fn idx ≤ Ld := Finset.single_le_sum (fun u _ => hLd_nn u) (Finset.mem_univ idx)
      exact h1.trans (mul_le_mul h2 hord_le_invC₀ (norm_nonneg _) hLd_nonneg)
    exact lt_of_le_of_lt
      (hbd.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hsum_lt_δ
  · -- outer clock modulus at x₀
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin m)),
        ‖(c1 l : ℂ) * flagScales E₀ x₀ l‖ ≤ (|c0 l| + |c1 l|) * W := by
      intro l _
      by_cases hjl : j ≤ l
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg (c0 l))) (hZ l hjl)
          (norm_nonneg _) (by positivity)
      · rw [hc1_before l (not_le.mp hjl), Complex.ofReal_zero, zero_mul, norm_zero]
        positivity
    have ho : ‖Y₀.clock1.value (complexOrdinaryPart x₀)‖ ≤ Mc * W := by
      have h1 : ‖Y₀.clock1.value (complexOrdinaryPart x₀)‖ ≤ Mc :=
        (hMc₀ _ (Metric.ball_subset_closedBall hx₀_ball)).trans (le_max_right _ _)
      exact h1.trans (le_mul_of_one_le_right hMc_nn hW)
    change ‖∑ l, (c1 l : ℂ) * flagScales E₀ x₀ l + Y₀.clock1.value (complexOrdinaryPart x₀)‖ ≤ _
    calc ‖∑ l, (c1 l : ℂ) * flagScales E₀ x₀ l + Y₀.clock1.value (complexOrdinaryPart x₀)‖
      _ ≤ (∑ l, (|c0 l| + |c1 l|) * W) + Mc * W :=
          (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) ho)
      _ = (Sk + Mc) * W := by rw [← Finset.sum_mul]; ring
      _ ≤ C₀ * W := mul_le_mul_of_nonneg_right hC₀_mc (by positivity)

theorem complexIndependentJet_const_zero_local {d : ℕ} :
    ∀ w : List (ComplexDerivativeSlot d),
      complexIndependentJet w (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0
  | [] => rfl
  | _ :: rest => by
      funext x
      simp only [complexIndependentJet, complexIndependentJet_const_zero_local rest]
      have hf0 : fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x = 0 :=
        (hasFDerivAt_const (0 : ℂ) x).fderiv
      rw [hf0]
      rfl

theorem additiveCentral_raw_eq_local (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) {sign : Bool} {j : Fin m} {α : Space j.val}
    (hc : additiveLabelCentral hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α) :
    (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).raw
        sign ⟨j.castSucc, α⟩ =
      additiveCentral X (additiveChartData G) word := by
  change additiveRaw X (additiveChartData G) word (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      (additivePrefixRaw hmodel X G word) sign ⟨j.castSucc, α⟩ = _
  rcases hc with h0 | ⟨ha, hle⟩
  · have hroot : (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0 := Fin.ext h0
    unfold additiveRaw
    exact ite_eq_left hroot
  · by_cases h0 : (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0
    · unfold additiveRaw
      exact ite_eq_left h0
    · have hnotlast : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by
        intro hlast
        have hv := congrArg Fin.val hlast
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        exact Nat.ne_of_lt j.isLt hv
      unfold additiveRaw
      rw [ite_eq_right h0, ite_eq_right ha, dite_eq_right hnotlast]
      unfold additivePrefixRaw
      exact dite_eq_left hle

theorem additiveAbsent_raw_eq_local (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) {sign : Bool} {j : Fin m} {α : Space j.val}
    (ha : additiveLabelAbsent X G word (additivePrefixData_mk hmodel X G word) sign j α) :
    (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).raw
        sign ⟨j.castSucc, α⟩ =
      zeroLifted_local (FlagLift F) (n + k) := by
  change additiveRaw X (additiveChartData G) word (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      (additivePrefixRaw hmodel X G word) sign ⟨j.castSucc, α⟩ = _
  have h0 : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    exact ha.1 (congrArg Fin.val h)
  unfold additiveRaw
  rw [ite_eq_right h0, ite_eq_left ha.2]

theorem liftedEvaluation_jet_of_eq_local {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (heq : g = h) {D_ev : Set ℂ} {inp : ℂ → ComplexSpace d}
    (V : LiftedEvaluation g D_ev inp) {z : ℂ} (hz : z ∈ D_ev) :
    ∃ r' : h.Representative, inp z ∈ h.domain r' ∧
      ∀ w, V.jet w z = complexIndependentJet w (h.value r') (inp z) := by
  subst heq
  obtain ⟨W, r, _, hzW, _, hloc⟩ := V.locally_represented z hz
  exact ⟨r, (hloc z ⟨hzW, hz⟩).1, (hloc z ⟨hzW, hz⟩).2⟩

theorem liftedEvaluation_eventuallyEq_of_eq_local {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (heq : g = h) {D_ev : Set ℂ} (hopen : IsOpen D_ev)
    {inp : ℂ → ComplexSpace d} (V : LiftedEvaluation g D_ev inp) {z : ℂ} (hz : z ∈ D_ev) :
    ∃ r' : h.Representative, inp z ∈ h.domain r' ∧
      ∀ w, Filter.EventuallyEq (nhds z) (V.jet w)
        (fun z' => complexIndependentJet w (h.value r') (inp z')) := by
  subst heq
  obtain ⟨W, r, hW, hzW, _, hloc⟩ := V.locally_represented z hz
  refine ⟨r, (hloc z ⟨hzW, hz⟩).1, fun w => ?_⟩
  exact Filter.eventually_of_mem ((hW.inter hopen).mem_nhds ⟨hzW, hz⟩) fun z' hz' =>
    (hloc z' hz').2 w

theorem chartBackgroundEvaluation_of_reevaluation_local (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b)
    {T : PacketTest F n b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working}
    {seed E' : PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) T}
    (hE : ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) T seed E') :
    ChartBackgroundEvaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) E' := by
  refine ⟨fun sign j z hz => ?_, fun l sign α w z hz => hE.backgroundRaw_jet l sign α w z hz⟩
  have hfull := T.room_ordinary_range hz
  exact ⟨hfull.1, additiveRequestPlan_chart hmodel X G word (additiveChartData G)
    (additivePrefixData_mk hmodel X G word) R' hfull.2⟩

theorem additiveCentral_and_absent_packetGrowth (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) :
    ∃ K_ca : PacketRequest m n k b → ℝ,
      (∀ L, 1 ≤ K_ca L) ∧
      ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation
          ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
            (additiveMap_nodes_pos hmodel G))
          (Tf.test i))
        (L : PacketRequest m n k b),
        L.GrowthDemandRefines R →
        ∃ H : RateThreshold m,
          (∀ e ∈ H.comparisons, ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1) ∧
          ∀ idx sign (j : Fin m) (α : Space j.val),
            L.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
            (additiveLabelCentral hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α ∨
              additiveLabelAbsent X G word (additivePrefixData_mk hmodel X G word) sign j α) →
            ∀ w ∈ L.derivatives, ∀ z,
              z ∈ ((Tf.test idx).geometry.room sign j).belowSide →
              z ∈ (Ev idx).domain sign ⟨j.castSucc, α⟩ →
              H.Ready (Tf.test idx).path z.re →
              logPlusNorm (((Ev idx).raw sign ⟨j.castSucc, α⟩).jet w z) ≤
                K_ca L * (((Tf.test idx).geometry.determination sign j).scale j z).re := by
  have hm_pos : 0 < m := additiveMap_nodes_pos hmodel G
  let pd := additivePrefixData_mk hmodel X G word
  let J := additivePrefixJet hmodel X G word pd
  obtain ⟨C_jet, hC_jet_pos, hC_jet_bd⟩ := X.jet_growth word
  let δb : ℝ := X.jetMargin / 2
  have hδb : 0 < δb := half_pos X.jetMargin_positive
  let motionC (j : Fin m) : ℝ :=
    if hj : j ≤ additiveOuterLeadNode hmodel G then
      Classical.choose (additivePoint_motion_from_band hmodel G hj hδb)
    else 1
  let zeroFin : Fin m := ⟨0, hm_pos⟩
  let C₀ : ℝ := Finset.univ.sup' ⟨zeroFin, Finset.mem_univ zeroFin⟩ motionC
  have hC₀_ge : ∀ j : Fin m, motionC j ≤ C₀ := fun j =>
    Finset.le_sup' motionC (Finset.mem_univ j)
  have hC₀1 : 1 ≤ C₀ := by
    have h0 : 1 ≤ motionC zeroFin := by
      dsimp [motionC]
      split_ifs with hj
      · exact (Classical.choose_spec (additivePoint_motion_from_band hmodel G hj hδb)).1
      · exact le_rfl
    exact h0.trans (hC₀_ge zeroFin)
  have hC₀_pos : 0 < C₀ := by linarith
  let M_jet : ℝ := max 1 C_jet
  have hM_jet1 : 1 ≤ M_jet := le_max_left _ _
  let B_jet : ℝ := 1 + X.jetMargin + C₀
  have hB_jet1 : 1 ≤ B_jet := by
    have := X.jetMargin_positive
    dsimp [B_jet]; linarith
  let Aa_fn (L : PacketRequest m n k b) : ℝ :=
    let nmax : ℕ := maxDerivativeLength_local L
    Real.log M_jet + C_jet * (Real.log B_jet + 1) +
      (nmax : ℝ) * (Real.log ((nmax : ℝ) + 1) + ((m : ℝ) + 1) * (Real.log C₀ + 1))
  let cc_fn (L : PacketRequest m n k b) : ℝ :=
    let nmax : ℕ := maxDerivativeLength_local L
    C_jet + (nmax : ℝ) * ((m : ℝ) + 1)
  let K_ca (L : PacketRequest m n k b) : ℝ := max 1 (|Aa_fn L| + |cc_fn L|)
  refine ⟨K_ca, fun L => le_max_left _ _, fun R ι Tf Ev L hLR => ?_⟩
  obtain ⟨T₀, hT₀1, hT₀_abs⟩ :=
    exists_log_absorb_local (Aa_fn L) (cc_fn L) Tf.commonBound Tf.commonBound_positive
  obtain ⟨U_err, hU_err⟩ : ∃ U_err : ℝ, ∀ u ≥ U_err, Tf.geometry_error.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (Tf.geometry_error.tends_zero (Iic_mem_nhds zero_lt_one))
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m :=
    ⟨(List.ofFn fun u : Fin m => (RateExpression.logarithm u, T₀)) ++
      (RateExpression.logarithm last, Real.exp U_err) :: allGapComparisons m 0⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with heL | heR
    · obtain ⟨u, rfl⟩ := List.mem_ofFn.mp heL
      obtain ⟨t, ht, hteq⟩ := Tf.logarithm_comparisons u
      exact ⟨t, ht, hteq.symm⟩
    · rcases List.mem_cons.mp heR with rfl | heGap
      · obtain ⟨t, ht, hteq⟩ := Tf.logarithm_comparisons last
        exact ⟨t, ht, hteq.symm⟩
      · obtain ⟨a', b', hab, rfl⟩ := mem_allGapComparisons_local.mp heGap
        obtain ⟨t, ht, hteq⟩ := Tf.gap_comparisons a' b' hab
        exact ⟨t, ht, hteq.symm⟩
  · intro idx sign j α hαL hcase w hwL z hz hz_ev hr
    let T' := Tf.test idx
    have hz_dom : z ∈ (T'.geometry.room sign j).domain := hz.1
    obtain ⟨hLj1, hbuf_re⟩ :=
      belowSide_scale_re_lower_local T' (Tf.geometry_bound idx) hz
    have hre_pos : 0 < ((T'.geometry.determination sign j).scale j z).re := by
      have hrp : 0 < Real.rpow (T'.path.referenceLog j z.re) (T'.geometry.sidePower + 1) :=
        Real.rpow_pos_of_pos (by linarith) _
      exact lt_of_lt_of_le
        (div_pos (Real.exp_pos _) (mul_pos Tf.commonBound_positive hrp)) hbuf_re
    have hK_nn : 0 ≤ K_ca L := by
      have : 1 ≤ K_ca L := le_max_left _ _
      linarith
    rcases hcase with hcent | habs
    · -- Central label: j ≤ additiveOuterLeadNode
      have hji : j ≤ additiveOuterLeadNode hmodel G := by
        rcases hcent with h0 | ⟨_, hle⟩
        · exact Fin.le_iff_val_le_val.mpr (by rw [h0]; exact Nat.zero_le _)
        · exact Fin.le_iff_val_le_val.mpr hle
      have hraw_eq := additiveCentral_raw_eq_local hmodel X G word hcent
      obtain ⟨r', hx₀_dom, hjet_eq⟩ :=
        liftedEvaluation_jet_of_eq_local hraw_eq ((Ev idx).raw sign ⟨j.castSucc, α⟩) hz_ev
      rw [hjet_eq w]
      let x₀ := T'.input z
      have hx₀_cent : x₀ ∈ additiveCentralDomain X (additiveChartData G) := hx₀_dom
      have hord_ball : complexOrdinaryPart x₀ ∈
          Metric.ball (complexify b) (additiveChartRadius G) :=
        (restrictAdditiveChartData_ordinaryDomain (additiveBaseChartData G)
          (additiveChartRadius G) (additiveChartRadius_pos G) hx₀_cent.1).2
      have hpass : (additiveBaseChartData G).point x₀ ∈ additivePassageDomain X := hx₀_cent.2
      -- Readiness consequences at u := z.re
      have hstart : T'.path.start < z.re := by
        have h1 := hz_dom.1
        rw [T'.geometry.common_start] at h1
        exact lt_of_le_of_lt T'.geometry.path_start h1
      have hLj_T₀ : T₀ ≤ T'.path.referenceLog j z.re := by
        have hmem : (RateExpression.logarithm j, T₀) ∈ H.comparisons :=
          List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
        exact hr _ hmem
      have herr_le : T'.geometry.error.value z.re ≤ 1 := by
        have hlast : T'.path.smallestNode = last := by
          apply Fin.ext
          have := T'.path.smallest_last
          simp only [last]; omega
        have hmem : (RateExpression.logarithm last, Real.exp U_err) ∈ H.comparisons :=
          List.mem_append_right _ List.mem_cons_self
        have h2 := hr _ hmem
        change Real.exp U_err ≤ T'.path.referenceLog last z.re at h2
        rw [← hlast, T'.path.smallest_log z.re hstart, Real.exp_le_exp] at h2
        exact (Tf.geometry_error_le_of_mem_room hz_dom).trans (hU_err z.re h2)
      let Lj := T'.path.referenceLog j z.re
      let W : ℝ := Real.exp (Lj + 1)
      have hW1 : 1 ≤ W := Real.one_le_exp (by linarith)
      have hbg_eq := chartBackground_of_evaluation_local J hm_pos (Ev idx) sign j z hz_dom
      have hscales_W : ∀ l : Fin m, j ≤ l →
          ‖flagScales (additiveBaseExtension D) x₀ l‖ ≤ W := by
        intro l hjl
        have hsc : flagScales (additiveBaseExtension D) x₀ l =
            (T'.geometry.determination sign j).scale l z :=
          flagScales_input_eq_scale_local (additiveChartExtension G) T' hz_dom hbg_eq l
        rw [hsc]
        dsimp [BandDetermination.scale]
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hang := abs_le.mp (T'.geometry.angular_real sign j l z hjl hz_dom)
        have hLl_le : T'.path.referenceLog l z.re ≤ Lj := by
          rcases eq_or_lt_of_le hjl with rfl | hjlt
          · exact le_rfl
          · have hgap_mem : (gapExpression j l, 0) ∈ H.comparisons :=
              List.mem_append_right _ (List.mem_cons_of_mem _
                (mem_allGapComparisons_local.mpr ⟨j, l, hjlt, rfl⟩))
            have hg := hr _ hgap_mem
            change 0 ≤ Lj + (-1) * T'.path.referenceLog l z.re at hg
            linarith
        linarith
      -- Motion on ball x₀ R_ball with C_j ≤ C₀
      let C_j := Classical.choose (additivePoint_motion_from_band hmodel G hji hδb)
      have hC_j_spec := Classical.choose_spec (additivePoint_motion_from_band hmodel G hji hδb)
      have hC_j_le_C₀ : C_j ≤ C₀ := by
        have heq : motionC j = C_j := dite_eq_left hji
        rw [← heq]
        exact hC₀_ge j
      let R_ball : ℝ := 1 / (C₀ * W) ^ (m + 1)
      have hR_pos : 0 < R_ball := by dsimp [R_ball]; positivity
      have hR_le_Cj : R_ball ≤ 1 / (C_j * W) ^ (m + 1) := by
        apply one_div_le_one_div_of_le
        · have := hC_j_spec.1; positivity
        · exact pow_le_pow_left₀ (by have := hC_j_spec.1; positivity)
            (mul_le_mul_of_nonneg_right hC_j_le_C₀ (by positivity)) (m + 1)
      let Y₀ := additiveBaseChartData G
      let f_cent : ComplexSpace (n + k) → ℂ := fun x =>
        X.jet word (Y₀.clock0Val x) (Y₀.clock1Val x) (Y₀.boundedOrd (complexOrdinaryPart x))
      -- Choose upper : Bool from hpass
      obtain ⟨upper, hclock_x₀⟩ : ∃ upper : Bool,
          ((Y₀.point x₀).1, (Y₀.point x₀).2.1) ∈
            additiveAClockRoom X.threshold X.slope X.angle upper := by
        rcases hpass.1 with ht | hf
        · exact ⟨true, ht⟩
        · exact ⟨false, hf⟩
      have hroom_x₀ : (Y₀.point x₀).2.2 ∈ X.room := hpass.2
      have hball_in_jet : ∀ x ∈ Metric.ball x₀ R_ball,
          complexOrdinaryPart x ∈ Y₀.ordinaryDomain ∧
          Y₀.point x ∈ additiveJetRoom X.jetMargin X.threshold X.slope X.angle X.room upper ∧
          ‖(Y₀.point x).2.1‖ ≤ X.jetMargin + C₀ * W := by
        intro x hx
        have hx_norm : ‖x - x₀‖ < 1 / (C_j * W) ^ (m + 1) := by
          rw [← dist_eq_norm]
          exact lt_of_lt_of_le (Metric.mem_ball.mp hx) hR_le_Cj
        obtain ⟨hord_x, hd0, hd1, hd2, hQ₀_bd⟩ :=
          hC_j_spec.2 W hW1 x₀ x hord_ball hscales_W hx_norm
        change ‖(Y₀.point x).1 - (Y₀.point x₀).1‖ < X.jetMargin / 2 at hd0
        change ‖(Y₀.point x).2.1 - (Y₀.point x₀).2.1‖ < X.jetMargin / 2 at hd1
        change ‖(Y₀.point x).2.2 - (Y₀.point x₀).2.2‖ < X.jetMargin / 2 at hd2
        change ‖(Y₀.point x₀).2.1‖ ≤ C_j * W at hQ₀_bd
        refine ⟨hord_x, ⟨?_, ?_⟩, ?_⟩
        · rw [Metric.mem_thickening_iff]
          refine ⟨((Y₀.point x₀).1, (Y₀.point x₀).2.1), hclock_x₀, ?_⟩
          rw [Prod.dist_eq]
          have h0 : dist (Y₀.point x).1 (Y₀.point x₀).1 < X.jetMargin := by
            rw [dist_eq_norm]; linarith [X.jetMargin_positive]
          have h1 : dist (Y₀.point x).2.1 (Y₀.point x₀).2.1 < X.jetMargin := by
            rw [dist_eq_norm]; linarith [X.jetMargin_positive]
          exact max_lt h0 h1
        · rw [Metric.mem_thickening_iff]
          refine ⟨(Y₀.point x₀).2.2, hroom_x₀, ?_⟩
          rw [dist_eq_norm]; linarith [X.jetMargin_positive]
        · have htri : ‖(Y₀.point x).2.1‖ ≤
              ‖(Y₀.point x).2.1 - (Y₀.point x₀).2.1‖ + ‖(Y₀.point x₀).2.1‖ := by
            simpa only [sub_add_cancel] using
              norm_add_le ((Y₀.point x).2.1 - (Y₀.point x₀).2.1) (Y₀.point x₀).2.1
          have hCjW : C_j * W ≤ C₀ * W := mul_le_mul_of_nonneg_right hC_j_le_C₀ (by positivity)
          linarith [X.jetMargin_positive]
      have hana_ball : AnalyticOnNhd ℂ f_cent (Metric.ball x₀ R_ball) := by
        intro x hx
        obtain ⟨hord_x, hjet_x, -⟩ := hball_in_jet x hx
        exact (X.jet_analytic word upper (Y₀.point x) hjet_x).comp
          (analyticAt_additiveChartPoint Y₀ x hord_x)
      let M_ball : ℝ := M_jet * (B_jet * W) ^ C_jet
      have hBW1 : 1 ≤ B_jet * W := one_le_mul_of_one_le_of_one_le hB_jet1 hW1
      have hM_ball1 : 1 ≤ M_ball :=
        one_le_mul_of_one_le_of_one_le hM_jet1 (Real.one_le_rpow hBW1 hC_jet_pos.le)
      have hbnd_ball : ∀ x ∈ Metric.ball x₀ R_ball, ‖f_cent x‖ ≤ M_ball := by
        intro x hx
        obtain ⟨-, hjet_x, hQx_bd⟩ := hball_in_jet x hx
        have hjb := hC_jet_bd upper (Y₀.point x).1 (Y₀.point x).2.1 (Y₀.point x).2.2 hjet_x
        have h1Q : 1 + ‖(Y₀.point x).2.1‖ ≤ B_jet * W := by
          have : 1 + X.jetMargin ≤ (1 + X.jetMargin) * W :=
            le_mul_of_one_le_right (by have := X.jetMargin_positive; positivity) hW1
          dsimp [B_jet]; linarith
        exact hjb.trans (mul_le_mul (le_max_right 1 C_jet)
          (Real.rpow_le_rpow (by positivity) h1Q hC_jet_pos.le)
          (Real.rpow_nonneg (by positivity) _) (by positivity))
      -- Cauchy jet bound at x₀
      let nmax : ℕ := maxDerivativeLength_local L
      have hw_len : w.length ≤ nmax := Finset.le_sup (f := List.length) hwL
      let δ_c : ℝ := R_ball / ((nmax : ℝ) + 1)
      have hδ_c_pos : 0 < δ_c := div_pos hR_pos (by positivity)
      have hx₀_cball : x₀ ∈ Metric.ball x₀ (R_ball - (w.length : ℝ) * δ_c) := by
        rw [Metric.mem_ball, dist_self]
        have hlt : (w.length : ℝ) < (nmax : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hw_len
        have hmul : (w.length : ℝ) * δ_c < R_ball := by
          dsimp [δ_c]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          linarith [mul_lt_mul_of_pos_right hlt hR_pos]
        linarith
      have hcauchy :=
        complexIndependentJet_bound_of_ball_local hana_ball hbnd_ball w hδ_c_pos hx₀_cball
      have hinvδ_eq : 1 / δ_c = ((nmax : ℝ) + 1) * (C₀ * W) ^ (m + 1) := by
        dsimp [δ_c, R_ball]; field_simp
      have hinvδ1 : 1 ≤ 1 / δ_c := by
        rw [hinvδ_eq]
        exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) nmax])
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC₀1 hW1))
      have hjet_norm : ‖complexIndependentJet w f_cent x₀‖ ≤
          M_ball * (((nmax : ℝ) + 1) * (C₀ * W) ^ (m + 1)) ^ nmax := by
        have h1 : M_ball / δ_c ^ w.length = M_ball * (1 / δ_c) ^ w.length := by
          rw [one_div_pow]; ring
        rw [h1] at hcauchy
        exact hcauchy.trans (mul_le_mul_of_nonneg_left
          (by rw [← hinvδ_eq]; exact pow_le_pow_right₀ hinvδ1 hw_len) (by positivity))
      -- Bound logPlusNorm by Aa_fn L + cc_fn L * Lj, then absorb into scale j z
      change logPlusNorm (complexIndependentJet w f_cent x₀) ≤ _
      unfold logPlusNorm
      by_cases hnorm1 : ‖complexIndependentJet w f_cent x₀‖ ≤ 1
      · rw [max_eq_left hnorm1, Real.log_one]
        exact mul_nonneg hK_nn hre_pos.le
      · rw [max_eq_right (le_of_not_ge hnorm1)]
        have hlog_le : Real.log ‖complexIndependentJet w f_cent x₀‖ ≤
            Aa_fn L + cc_fn L * Lj := by
          have hpos_j : 0 < ‖complexIndependentJet w f_cent x₀‖ := by linarith
          have hlog_b := Real.log_le_log hpos_j hjet_norm
          have hlog_rhs :
              Real.log (M_ball * (((nmax : ℝ) + 1) * (C₀ * W) ^ (m + 1)) ^ nmax) =
                Aa_fn L + cc_fn L * Lj := by
            dsimp [M_ball, W, Aa_fn, cc_fn, nmax]
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_rpow (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_exp,
              Real.log_pow,
              Real.log_mul (by positivity) (by positivity),
              Real.log_pow,
              Real.log_mul (by positivity) (by positivity),
              Real.log_exp]
            push_cast
            ring
          linarith
        have habs_le := hT₀_abs Lj T'.geometry.sidePower hLj_T₀
          (by linarith [T'.geometry.sidePower_lower]) T'.geometry.sidePower_upper
        calc Real.log ‖complexIndependentJet w f_cent x₀‖
          _ ≤ Aa_fn L + cc_fn L * Lj := hlog_le
          _ ≤ (|Aa_fn L| + |cc_fn L|) *
              (Real.exp Lj / (Tf.commonBound * Real.rpow Lj (T'.geometry.sidePower + 1))) := habs_le
          _ ≤ K_ca L *
              (Real.exp Lj / (Tf.commonBound * Real.rpow Lj (T'.geometry.sidePower + 1))) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _)
                (div_nonneg (Real.exp_pos _).le
                  (mul_nonneg Tf.commonBound_positive.le
                    (Real.rpow_nonneg (by linarith) _)))
          _ ≤ K_ca L * ((T'.geometry.determination sign j).scale j z).re :=
              mul_le_mul_of_nonneg_left hbuf_re hK_nn
    · -- Absent label: raw is identically zero
      have hraw_eq := additiveAbsent_raw_eq_local hmodel X G word habs
      obtain ⟨r', -, hjet_eq⟩ :=
        liftedEvaluation_jet_of_eq_local hraw_eq ((Ev idx).raw sign ⟨j.castSucc, α⟩) hz_ev
      rw [hjet_eq w]
      change logPlusNorm (complexIndependentJet w (fun _ => (0 : ℂ)) (T'.input z)) ≤ _
      rw [complexIndependentJet_const_zero_local w]
      simp only [logPlusNorm, norm_zero, zero_le_one, max_eq_left, Real.log_one]
      exact mul_nonneg hK_nn hre_pos.le

theorem additiveCentral_roomGrowth (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i)) :
    RawRoomGrowthOn T E' (additiveLabelCentral hmodel X G word (additivePrefixData_mk hmodel X G word)) := by
  let R_work :=
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working
  have hRef : R_work.Refines R_work :=
    ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
      fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩
  obtain ⟨K_ca, hK_ca1, hmain⟩ := additiveCentral_and_absent_packetGrowth hmodel X G word
  obtain ⟨H, hH_expr, hH_bd⟩ := hmain R_work ι T E' R_work hRef.growthDemand
  refine ⟨K_ca R_work, H, by linarith [hK_ca1 R_work], hH_expr, ?_⟩
  intro idx sign j α hα hcent w hw z hz mem hr
  exact hH_bd idx sign j α hα (Or.inl hcent) w hw z hz mem hr

theorem additiveBackground_packetGrowth (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a))
    (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
    (Ev : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (Tf.test i))
    (L : PacketRequest m n k b)
    (hEv : ∀ i, ChartBackgroundEvaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (Ev i)) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1) ∧
      ∀ idx sign (j : Fin m) (α : Space j.val) l,
        RequestedBackgroundLabel L sign j α l →
        ∀ w ∈ L.derivatives, ∀ z,
          z ∈ ((Tf.test idx).geometry.room sign j).belowSide →
          H.Ready (Tf.test idx).path z.re →
          logPlusNorm (((Ev idx).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤
            1 * (((Tf.test idx).geometry.determination sign j).scale j z).re := by
  have hball2 : Metric.ball (complexify b) (2 * additiveChartRadius G) ⊆
      (additiveBaseExtension D).domain := fun z hz =>
    (ball_additiveChartRadius G (Metric.ball_subset_ball
      (by linarith [additiveChartRadius_pos G]) hz)).1.1.1
  obtain ⟨M_bg, hM_bg⟩ := exists_background_jets_bound (additiveBaseExtension D)
    (additiveChartRadius_pos G) hball2 L.derivatives
  obtain ⟨T_buf, hT_buf1, hbuf⟩ :=
    exists_one_le_buffer_local Tf.commonBound Tf.commonBound_positive
  let T₀ : ℝ := max T_buf (Real.log (max 1 M_bg))
  let H : RateThreshold m :=
    ⟨List.ofFn fun u : Fin m => (RateExpression.logarithm u, T₀)⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨t, ht, hteq⟩ := Tf.logarithm_comparisons u
    exact ⟨t, ht, hteq.symm⟩
  · intro idx sign j α l _ w hwL z hz hr
    let T' := Tf.test idx
    have hz_pre : z ∈ chartPreimage T' (additiveChartExtension G).domain :=
      (hEv idx).1 sign j hz.1
    rw [(hEv idx).2 l sign ⟨j.castSucc, α⟩ w z hz_pre]
    obtain ⟨hLj1, hbuf_re⟩ := belowSide_scale_re_lower_local T' (Tf.geometry_bound idx) hz
    have hre_pos : 0 < ((T'.geometry.determination sign j).scale j z).re := by
      have hrp : 0 < Real.rpow (T'.path.referenceLog j z.re) (T'.geometry.sidePower + 1) :=
        Real.rpow_pos_of_pos (by linarith) _
      exact lt_of_lt_of_le
        (div_pos (Real.exp_pos _) (mul_pos Tf.commonBound_positive hrp)) hbuf_re
    have hLj_T₀ : T₀ ≤ T'.path.referenceLog j z.re :=
      hr (RateExpression.logarithm j, T₀) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    by_cases hα0 : α = 0
    · have hval_eq : (flagBackgroundRaw (additiveChartExtension G) l ⟨j.castSucc, α⟩).value none =
          fun y => (additiveBaseExtension D).background (complexOrdinaryPart y) l := by
        funext y
        change (if α = 0 then (additiveChartExtension G).background (complexOrdinaryPart y) l
          else 0) = _
        rw [ite_eq_left hα0]
        rfl
      rw [hval_eq]
      have hx_ball : complexOrdinaryPart (T'.input z) ∈
          Metric.ball (complexify b) (additiveChartRadius G) := by
        rw [complexOrdinaryPart_test_input_local T' z]
        exact hz_pre.2.2
      have hjb := hM_bg l w hwL (T'.input z) hx_ball
      have hmax_le : max 1 ‖complexIndependentJet w
          (fun y => (additiveBaseExtension D).background (complexOrdinaryPart y) l)
          (T'.input z)‖ ≤ max 1 M_bg := max_le_max_left 1 hjb
      calc logPlusNorm (complexIndependentJet w
            (fun y => (additiveBaseExtension D).background (complexOrdinaryPart y) l)
            (T'.input z))
        _ ≤ Real.log (max 1 M_bg) := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
        _ ≤ T₀ := le_max_right _ _
        _ ≤ T'.path.referenceLog j z.re := hLj_T₀
        _ ≤ Real.exp (T'.path.referenceLog j z.re) /
            (Tf.commonBound * Real.rpow (T'.path.referenceLog j z.re)
              (T'.geometry.sidePower + 1)) :=
            hbuf _ _ ((le_max_left _ _).trans hLj_T₀)
              (by linarith [T'.geometry.sidePower_lower]) T'.geometry.sidePower_upper
        _ ≤ 1 * ((T'.geometry.determination sign j).scale j z).re := by linarith
    · have hval_eq : (flagBackgroundRaw (additiveChartExtension G) l ⟨j.castSucc, α⟩).value none =
          fun _ => 0 := by
        funext y
        change (if α = 0 then (additiveChartExtension G).background (complexOrdinaryPart y) l
          else 0) = 0
        exact ite_eq_right hα0
      rw [hval_eq, complexIndependentJet_const_zero_local w]
      simp only [logPlusNorm, norm_zero, zero_le_one, max_eq_left, Real.log_one]
      linarith

theorem rawRoomGrowthOn_of_cover_local {Tag : Type} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (T.test i))
    {P P₁ P₂ : Bool → (j : Fin m) → Space j.val → Prop}
    (hcov : ∀ sign j α, P sign j α → P₁ sign j α ∨ P₂ sign j α)
    (h₁ : RawRoomGrowthOn T E P₁) (h₂ : RawRoomGrowthOn T E P₂) :
    RawRoomGrowthOn T E P := by
  obtain ⟨K₁, H₁, hK₁, hH₁_expr, h₁_bd⟩ := h₁
  obtain ⟨K₂, H₂, hK₂, hH₂_expr, h₂_bd⟩ := h₂
  let H₀ : RateThreshold m := ⟨H₁.comparisons ++ H₂.comparisons⟩
  refine ⟨max K₁ K₂, H₀, le_max_of_le_left hK₁, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he1 | he2
    · exact hH₁_expr e he1
    · exact hH₂_expr e he2
  · intro idx sign j α hα hP w hw z hz mem hr
    have hr1 : H₁.Ready (T.test idx).path z.re :=
      fun e he => hr e (List.mem_append_left _ he)
    have hr2 : H₂.Ready (T.test idx).path z.re :=
      fun e he => hr e (List.mem_append_right _ he)
    obtain ⟨hLj1, hbuf_re⟩ := belowSide_scale_re_lower_local (T.test idx) (T.geometry_bound idx) hz
    have hre_nn : 0 ≤ (((T.test idx).geometry.determination sign j).scale j z).re := by
      have hrp : 0 < Real.rpow ((T.test idx).path.referenceLog j z.re)
          ((T.test idx).geometry.sidePower + 1) := Real.rpow_pos_of_pos (by linarith) _
      exact (div_pos (Real.exp_pos _) (mul_pos T.commonBound_positive hrp)).le.trans hbuf_re
    rcases hcov sign j α hP with hp1 | hp2
    · exact (h₁_bd idx sign j α hα hp1 w hw z hz mem hr1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hre_nn)
    · exact (h₂_bd idx sign j α hα hp2 w hw z hz mem hr2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hre_nn)

/-! ### Late support of the canonical terminal array before the outer leading node -/

def ArrayLateStrict (i : Fin m) (x : FlagArray m n b) : Prop :=
  ∀ ν ∈ Function.support x.coeff, ∀ j : Fin m, j < i → exponentCoordinates m ν j = 0

theorem exponentCoordinates_zero_local :
    ∀ (m' : ℕ) (j : Fin m'), exponentCoordinates m' 0 j = 0 := by
  intro m' j
  rw [← exponentOfCoordinates_zero m', exponentCoordinates_ofCoordinates]
  rfl

theorem exponentCoordinates_add_local :
    ∀ (m' : ℕ) (g h : Retest.FlagExponent m') (j : Fin m'),
      exponentCoordinates m' (g + h) j = exponentCoordinates m' g j + exponentCoordinates m' h j
  | 0, _, _, j => Fin.elim0 j
  | m' + 1, g, h, j => by
      refine Fin.cases ?_ ?_ j
      · simp only [exponentCoordinates, Fin.cons_zero]
        rfl
      · intro u
        simp only [exponentCoordinates, Fin.cons_succ]
        exact exponentCoordinates_add_local m' (ofLex g).2 (ofLex h).2 u

theorem flagConstant_zero_local :
    flagConstant m (b := b) (fun _ => (0 : ℂ)) = 0 := by
  rw [flagConstant, ordinaryGermAt, dite_eq_left analyticAt_const]
  have hz : (ComplexOrdinaryGerm.ofFun (fun _ : Space n => (0 : ℂ))
      (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => (0 : ℂ)) b) :
      ComplexOrdinaryGerm b) = (0 : ComplexOrdinaryGerm b) := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl)
  rw [hz, map_zero]

theorem arrayLateStrict_zero (i : Fin m) :
    ArrayLateStrict (n := n) (b := b) i 0 := by
  intro ν hν
  exact False.elim (hν rfl)

theorem arrayLateStrict_constantHom (i : Fin m) (c : ComplexOrdinaryGerm b) :
    ArrayLateStrict i (Retest.CoefficientArray.constantHom m _ c) := by
  intro ν hν j _
  have h0 : ν = 0 :=
    Set.mem_singleton_iff.mp (Retest.CoefficientArray.support_single_subset 0 c hν)
  subst h0
  exact exponentCoordinates_zero_local m j

theorem arrayLateStrict_flagConstant (i : Fin m) (g : Space n → ℂ) :
    ArrayLateStrict (b := b) i (flagConstant m g) :=
  arrayLateStrict_constantHom i _

theorem arrayLateStrict_one (i : Fin m) :
    ArrayLateStrict (n := n) (b := b) i 1 := by
  rw [← Retest.CoefficientArray.monomial_zero]
  exact arrayLateStrict_constantHom i 1

theorem arrayLateStrict_flagMonomial (i : Fin m) {μ : Space m}
    (hμ : ∀ j : Fin m, j < i → μ j = 0) :
    ArrayLateStrict (n := n) (b := b) i (flagMonomial m μ) := by
  intro ν hν j hji
  have hsingle : ν = exponentOfCoordinates m μ :=
    Set.mem_singleton_iff.mp (Retest.CoefficientArray.support_single_subset _ _ hν)
  subst hsingle
  rw [exponentCoordinates_ofCoordinates]
  exact hμ j hji

theorem arrayLateStrict_add {i : Fin m} {x y : FlagArray m n b}
    (hx : ArrayLateStrict i x) (hy : ArrayLateStrict i y) :
    ArrayLateStrict i (x + y) := by
  intro ν hν j hji
  by_cases hxc : x.coeff ν = 0
  · refine hy ν (fun hyc => hν ?_) j hji
    change x.coeff ν + y.coeff ν = 0
    rw [hxc, hyc, add_zero]
  · exact hx ν hxc j hji

theorem arrayLateStrict_neg {i : Fin m} {x : FlagArray m n b}
    (hx : ArrayLateStrict i x) :
    ArrayLateStrict i (-x) := by
  intro ν hν j hji
  refine hx ν (fun hxc => hν ?_) j hji
  change -x.coeff ν = 0
  rw [hxc, neg_zero]

theorem arrayLateStrict_sub {i : Fin m} {x y : FlagArray m n b}
    (hx : ArrayLateStrict i x) (hy : ArrayLateStrict i y) :
    ArrayLateStrict i (x - y) := by
  rw [sub_eq_add_neg]
  exact arrayLateStrict_add hx (arrayLateStrict_neg hy)

theorem arrayLateStrict_mul {i : Fin m} {x y : FlagArray m n b}
    (hx : ArrayLateStrict i x) (hy : ArrayLateStrict i y) :
    ArrayLateStrict i (x * y) := by
  intro ν hν j hji
  obtain ⟨g, hg, h, hh, rfl⟩ := Set.mem_add.mp (Retest.CoefficientArray.support_mul_subset x y hν)
  rw [exponentCoordinates_add_local, hx g hg j hji, hy h hh j hji, add_zero]

theorem arrayLateStrict_pow {i : Fin m} {x : FlagArray m n b}
    (hx : ArrayLateStrict i x) : ∀ d : ℕ, ArrayLateStrict i (x ^ d)
  | 0 => by rw [pow_zero]; exact arrayLateStrict_one i
  | d + 1 => by rw [pow_succ]; exact arrayLateStrict_mul (arrayLateStrict_pow hx d) hx

theorem arrayLateStrict_sum {α_idx : Type*} (s : Finset α_idx) {i : Fin m}
    (f : α_idx → FlagArray m n b) (hf : ∀ u ∈ s, ArrayLateStrict i (f u)) :
    ArrayLateStrict i (∑ u ∈ s, f u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact arrayLateStrict_zero i
  | @insert a' s' ha' ih =>
      rw [Finset.sum_insert ha']
      exact arrayLateStrict_add (hf a' (Finset.mem_insert_self _ _))
        (ih fun u hu => hf u (Finset.mem_insert_of_mem hu))

theorem arrayLateStrict_prod {α_idx : Type*} (s : Finset α_idx) {i : Fin m}
    (f : α_idx → FlagArray m n b) (hf : ∀ u ∈ s, ArrayLateStrict i (f u)) :
    ArrayLateStrict i (∏ u ∈ s, f u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty]
      exact arrayLateStrict_one i
  | @insert a' s' ha' ih =>
      rw [Finset.prod_insert ha']
      exact arrayLateStrict_mul (hf a' (Finset.mem_insert_self _ _))
        (ih fun u hu => hf u (Finset.mem_insert_of_mem hu))

theorem arrayLateStrict_germSum {ι : Type*} (i : Fin m)
    (c : ι → ComplexOrdinaryGerm b) (M : ι → FlagArray m n b)
    (hM : ∀ p, ArrayLateStrict i (M p)) :
    ArrayLateStrict i (germSum c M) := by
  unfold germSum arrayOfCoeff
  split_ifs with hplf
  · intro ν hν j hji
    change (∑ᶠ p, c p * (M p).coeff ν) ≠ 0 at hν
    have hex : ∃ p, (M p).coeff ν ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      apply hν
      have h0 : (fun p => c p * (M p).coeff ν) = fun _ => 0 := by
        funext p; rw [hall p, mul_zero]
      rw [h0, finsum_zero]
    obtain ⟨p, hp⟩ := hex
    exact hM p ν hp j hji
  · exact arrayLateStrict_zero i

theorem arrayLateStrict_constantSeries (i : Fin m) (c : ℕ → ℂ)
    {x : FlagArray m n b} (hx : ArrayLateStrict i x) :
    ArrayLateStrict i (constantSeries c x) :=
  arrayLateStrict_germSum i _ _ (arrayLateStrict_pow hx)

theorem arrayLateStrict_formalScale_of_le (i : Fin m) {u : Fin m} (hiu : i ≤ u) :
    ArrayLateStrict i (formalScale D u) := by
  unfold formalScale
  refine arrayLateStrict_mul (arrayLateStrict_flagMonomial i fun j hji => ?_)
    (arrayLateStrict_flagConstant i _)
  simp only [Pi.neg_apply, neg_eq_zero]
  exact F.triangular u j (lt_of_lt_of_le hji hiu).le

theorem arrayLateStrict_primaryUnitPart {i : Fin m} {P : PrimaryCombination D}
    (hi : i ≤ primaryLead P) :
    ArrayLateStrict i (primaryUnitPart D P) := by
  have hlead := Classical.choose_spec P.positive_leading
  have hformal : ArrayLateStrict i (primaryFormal D P) := by
    unfold primaryFormal
    refine arrayLateStrict_add (arrayLateStrict_sum Finset.univ _ fun u _ => ?_)
      (arrayLateStrict_flagConstant i _)
    by_cases hpu : primaryLead P ≤ u
    · exact arrayLateStrict_mul (arrayLateStrict_flagConstant i _)
        (arrayLateStrict_formalScale_of_le i (hi.trans hpu))
    · have hcz : P.coefficient u = 0 := hlead.2 u (not_le.mp hpu)
      rw [show (fun _ : Space n => (P.coefficient u : ℂ)) = fun _ => 0 by simp [hcz],
        flagConstant_zero_local, zero_mul]
      exact arrayLateStrict_zero i
  have hinv : ArrayLateStrict i (primaryLeadInverse D P) := by
    unfold primaryLeadInverse
    refine arrayLateStrict_mul
      (arrayLateStrict_mul (arrayLateStrict_flagConstant i _)
        (arrayLateStrict_flagMonomial i fun j hji =>
          F.triangular (primaryLead P) j (lt_of_lt_of_le hji hi).le))
      (arrayLateStrict_flagConstant i _)
  unfold primaryUnitPart
  exact arrayLateStrict_sub (arrayLateStrict_mul hformal hinv) (arrayLateStrict_one i)

theorem arrayLateStrict_formalClockPower {i : Fin m} {r_cnt : ℕ}
    {primary : Fin r_cnt → PrimaryCombination D} (α : ℝ)
    (c : ClockExpression D r_cnt primary)
    (hc : ∀ idx, c = .primary idx → i ≤ primaryLead (primary idx)) :
    ArrayLateStrict i (formalClockPower D α c) := by
  cases heq : c with
  | ordinary _ => exact arrayLateStrict_flagConstant i _
  | primary idx =>
      have hi := hc idx heq
      unfold formalClockPower
      refine arrayLateStrict_mul
        (arrayLateStrict_mul
          (arrayLateStrict_flagMonomial i fun j hji => by
            simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
              F.triangular (primaryLead (primary idx)) j (lt_of_lt_of_le hji hi).le,
              mul_zero, neg_zero])
          (arrayLateStrict_flagConstant i _))
        (arrayLateStrict_constantSeries i _ (arrayLateStrict_primaryUnitPart hi))

theorem arrayLateStrict_formalClockLog {i : Fin m} {r_cnt : ℕ}
    {primary : Fin r_cnt → PrimaryCombination D}
    (c : ClockExpression D r_cnt primary)
    (hc : ∀ idx, c = .primary idx → i ≤ primaryLead (primary idx)) :
    ArrayLateStrict i (formalClockLog D c) := by
  cases heq : c with
  | ordinary _ => exact arrayLateStrict_flagConstant i _
  | primary idx =>
      have hi := hc idx heq
      unfold formalClockLog
      refine arrayLateStrict_add
        (arrayLateStrict_add (arrayLateStrict_flagConstant i _)
          (arrayLateStrict_sum Finset.univ _ fun u _ => ?_))
        (arrayLateStrict_constantSeries i _ (arrayLateStrict_primaryUnitPart hi))
      by_cases hpu : primaryLead (primary idx) < u
      · exact arrayLateStrict_mul (arrayLateStrict_flagConstant i _)
          (arrayLateStrict_formalScale_of_le i (hi.trans hpu.le))
      · have hcz : F.coefficient (primaryLead (primary idx)) u = 0 :=
          F.triangular _ u (not_lt.mp hpu)
        rw [show (fun _ : Space n => (F.coefficient (primaryLead (primary idx)) u : ℂ)) =
            fun _ => 0 by simp [hcz], flagConstant_zero_local, zero_mul]
        exact arrayLateStrict_zero i

theorem additiveTerminalArray_late_before_lead (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) :
    ArrayLateStrict (additiveOuterLeadNode hmodel G)
      (additiveATerminalArray X.terminal G word sign) := by
  let i := additiveOuterLeadNode hmodel G
  have hc1_lead : ∀ idx, G.clockExpression 1 = .primary idx → i ≤ primaryLead (G.primary idx) := by
    intro idx h1
    have h1' := additiveMap_clockExpression_one hmodel G
    rw [h1'] at h1
    cases h1
    exact le_rfl
  have hc0_lead : ∀ idx, G.clockExpression 0 = .primary idx → i ≤ primaryLead (G.primary idx) := by
    intro idx h0
    exact (inner_retirement_order_local hmodel G h0).1.le
  have hcharge : ArrayLateStrict i (formalCharge G) := by
    unfold formalCharge
    refine arrayLateStrict_mul ?_ ?_
    · rw [additiveMap_clockExpression_one hmodel G]
      unfold formalDecay
      exact arrayLateStrict_mul
        (arrayLateStrict_flagMonomial i fun j hji =>
          (Classical.choose_spec
            (G.primary (additiveOuterPrimaryIndex hmodel G)).positive_leading).2 j hji)
        (arrayLateStrict_flagConstant i _)
    · cases h0 : G.clockExpression 0 with
      | ordinary _ => exact arrayLateStrict_flagConstant i _
      | primary idx =>
          have hil := (inner_retirement_order_local hmodel G h0).1
          unfold formalGrowth
          exact arrayLateStrict_mul
            (arrayLateStrict_flagMonomial i fun j hji => by
              simp only [Pi.neg_apply, neg_eq_zero]
              exact (Classical.choose_spec (G.primary idx).positive_leading).2 j (lt_trans hji hil))
            (arrayLateStrict_flagConstant i _)
  have houterPow (q : ℤ) : ArrayLateStrict i (X.terminal.outerPower G q) :=
    arrayLateStrict_formalClockPower _ _ hc1_lead
  have hinnerPow (q : ℤ) : ArrayLateStrict i (X.terminal.innerPower G q) :=
    arrayLateStrict_formalClockPower _ _ hc0_lead
  have hlog1 : ArrayLateStrict i (formalClockLog D (G.clockExpression 1)) :=
    arrayLateStrict_formalClockLog _ hc1_lead
  have hlog0 : ArrayLateStrict i (formalClockLog D (G.clockExpression 0)) :=
    arrayLateStrict_formalClockLog _ hc0_lead
  unfold additiveATerminalArray
  cases h0 : G.clockExpression 0 with
  | primary _ =>
      refine arrayLateStrict_germSum i _ _ fun p => ?_
      unfold AdditiveATerminalData.largeMonomial
      refine arrayLateStrict_mul
        (arrayLateStrict_mul
          (arrayLateStrict_mul
            (arrayLateStrict_mul
              (arrayLateStrict_mul (arrayLateStrict_pow hcharge p.1) (hinnerPow _))
              (houterPow _))
            (arrayLateStrict_pow hlog0 _))
          (arrayLateStrict_pow hlog1 _))
        (arrayLateStrict_prod Finset.univ _ fun g _ => arrayLateStrict_pow ?_ _)
      fin_cases g <;> simp only [AdditiveATerminalData.largeGenerator,
        Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons]
      · exact arrayLateStrict_mul (hinnerPow 1) (houterPow (-1))
      · exact houterPow (-1)
      · exact hinnerPow (-1)
      · exact arrayLateStrict_mul (arrayLateStrict_mul (hinnerPow 1) (houterPow (-1)))
          (arrayLateStrict_sub hlog1 hlog0)
      · exact arrayLateStrict_mul (houterPow (-1)) hlog1
      · exact arrayLateStrict_mul (houterPow (-1)) hlog0
      · exact arrayLateStrict_mul (hinnerPow (-1)) hlog0
  | ordinary _ =>
      refine arrayLateStrict_germSum i _ _ fun p => ?_
      unfold AdditiveATerminalData.boundedMonomial
      refine arrayLateStrict_mul
        (arrayLateStrict_mul
          (arrayLateStrict_mul (arrayLateStrict_pow hcharge p.1) (houterPow _))
          (arrayLateStrict_pow hlog1 _))
        (arrayLateStrict_prod Finset.univ _ fun g _ => arrayLateStrict_pow ?_ _)
      fin_cases g
      · dsimp [AdditiveATerminalData.boundedGenerator]; exact houterPow (-1)
      · dsimp [AdditiveATerminalData.boundedGenerator]; exact arrayLateStrict_mul (houterPow (-1)) hlog1

theorem children_subset_zero_before_lead_local (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) {sign : Bool} {j : Fin m}
    (hj : j < additiveOuterLeadNode hmodel G) (α : Space j.val)
    {a' : ℝ} (ha' : a' ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children sign j α) :
    a' = 0 ∧ α = 0 := by
  obtain ⟨ν, hν, rfl, rfl⟩ := ha'
  have hlate : ∀ j' : Fin m, j' < additiveOuterLeadNode hmodel G →
      exponentCoordinates m (exponentOfCoordinates m ν) j' = 0 := by
    rcases hν with hν | hν
    · exact additiveTerminalArray_late_before_lead hmodel X G word sign _ hν
    · exact additivePrefixShifts_vanish_before_lead hmodel X G word _ hν
  refine ⟨?_, ?_⟩
  · have := hlate j hj
    rwa [exponentCoordinates_ofCoordinates] at this
  · funext u
    have hu : (⟨u.val, lt_trans u.isLt j.isLt⟩ : Fin m) < additiveOuterLeadNode hmodel G :=
      Fin.lt_def.mpr (lt_trans u.isLt hj)
    have := hlate ⟨u.val, lt_trans u.isLt j.isLt⟩ hu
    rwa [exponentCoordinates_ofCoordinates] at this

theorem absent_children_empty_local {A : PairedArray m n b}
    {S : Set (Retest.FlagExponent m)} {hS : Retest.PrefixLeftFinite S} {sign : Bool}
    {j : Fin m} {α : Space j.val}
    (ha : labelAbsent_local (supportPacketTree A S hS) sign ⟨j.castSucc, α⟩) :
    (supportPacketTree A S hS).children sign j α = ∅ := by
  ext a'
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  obtain ⟨ν, hν, hpref, _⟩ := hmem
  obtain ⟨u, hu, hnot⟩ := ha
  simp only [Fin.val_castSucc] at hu
  refine hnot ⟨ν, hν, ?_, ?_⟩
  · funext v
    have hv := congrFun hpref ⟨v.val, by omega⟩
    simpa [PacketLabel.takePrefix] using hv
  · have hv := congrFun hpref ⟨u.val, by omega⟩
    simpa [PacketLabel.takePrefix] using hv

/-! ### Threshold combinators, absent and before-lead transitions, cutoff jets, and holomorphic defects -/

theorem eventuallyInThreshold_true_local {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) :
    EventuallyInThreshold T fun _ _ => True :=
  ⟨0, ⟨[]⟩, (fun _ h => by cases h), fun _ _ _ _ => trivial⟩

theorem eventuallyInThreshold_and_local {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι}
    {P₁ P₂ : ℝ → RateThreshold m → Prop}
    (h₁ : EventuallyInThreshold T P₁) (h₂ : EventuallyInThreshold T P₂) :
    EventuallyInThreshold T fun K H => P₁ K H ∧ P₂ K H := by
  obtain ⟨K₁, H₁, hH₁_expr, h₁_ev⟩ := h₁
  obtain ⟨K₂, H₂, hH₂_expr, h₂_ev⟩ := h₂
  refine ⟨max K₁ K₂, ⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he1 | he2
    · exact hH₁_expr e he1
    · exact hH₂_expr e he2
  · intro K H hK hH
    exact ⟨h₁_ev K H ((le_max_left _ _).trans hK) (fun e he => hH e (List.mem_append_left _ he)),
      h₂_ev K H ((le_max_right _ _).trans hK) (fun e he => hH e (List.mem_append_right _ he))⟩

theorem eventuallyInThreshold_forall_mem_local {α_elem : Type}
    {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    (ts : List α_elem) (P : α_elem → ℝ → RateThreshold m → Prop)
    (h : ∀ x, x ∈ ts → EventuallyInThreshold T (P x)) :
    EventuallyInThreshold T fun K H => ∀ x, x ∈ ts → P x K H := by
  induction ts with
  | nil =>
      obtain ⟨K₀, H₀, hexpr, _⟩ := eventuallyInThreshold_true_local T
      exact ⟨K₀, H₀, hexpr, fun _ _ _ _ _ hx => by cases hx⟩
  | cons a' rest ih =>
      obtain ⟨K₀, H₀, hexpr, hev⟩ := eventuallyInThreshold_and_local
        (h a' List.mem_cons_self)
        (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
      refine ⟨K₀, H₀, hexpr, fun K H hK hH x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact (hev K H hK hH).1
      · exact (hev K H hK hH).2 x hrest

theorem transition_parent_mem_labels_local (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (pd : AdditivePrefixData F n b)
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word pd R').working.transitions) :
    (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈
      (additivePrefixPlan hmodel X G word pd R').working.labels := by
  let core := (additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G)
  have htR' : t ∈ R'.transitions := ht
  exact (buildInitialSourcePlan core R').parent_requested t htR'

theorem liftedFunction_eq_domain_value_local {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (heq : g = h) (r : g.Representative) :
    ∃ r' : h.Representative, g.domain r = h.domain r' ∧ g.value r = h.value r' := by
  subst heq
  exact ⟨r, rfl, rfl⟩

/-- The selected transition vanishes on the covered fringe.
Source: 03-separation.tex:91–147, 04-calculus.tex:95–109 and 06-additive.tex:1300–1365. -/
theorem additive_transition_absent (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (same : ∀ i, (E' i).domain = (seed i).domain)
    (window : PacketFamilyCoverage T seed)
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (habs : labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) t.sign ⟨t.band.castSucc, t.prefixValues⟩) :
    EventuallyInThreshold T fun K H =>
      ∃ U : UniformTransition T E' t H K,
        U.truncation =
          (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht := by
  let pd := additivePrefixData_mk hmodel X G word
  let J := additivePrefixJet hmodel X G word pd
  let core := J.toCore (additiveMap_nodes_pos hmodel G)
  let trunc := (additivePrefixPlan hmodel X G word pd R').truncation t ht
  have hj_ne0 : t.band.val ≠ 0 := by
    obtain ⟨u, hu, _⟩ := habs
    simp only [Fin.val_castSucc] at hu
    omega
  have hempty_ch : (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children t.sign t.band t.prefixValues = ∅ :=
    absent_children_empty_local habs
  have hterms_empty : trunc.terms = ∅ := by
    ext a'
    simp only [Finset.notMem_empty, iff_false]
    intro ha'
    have hmem : a' ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children t.sign t.band t.prefixValues ∧
        a' < trunc.cutoff := (trunc.exact_terms a').mp ha'
    rw [hempty_ch] at hmem
    exact hmem.1
  have hlist_nil : trunc.terms.toList = [] := by
    rw [hterms_empty, Finset.toList_empty]
  have hparent_lbl : (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈
      (additivePrefixPlan hmodel X G word pd R').working.labels :=
    transition_parent_mem_labels_local hmodel X G word pd R' t ht
  have hraw_zero : core.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ =
      zeroLifted_local (FlagLift F) (n + k) :=
    additiveAbsent_raw_eq_local hmodel X G word ⟨hj_ne0, habs⟩
  apply eventuallyInThreshold_of_coverage window
  intro K H hK cover
  let form : PacketFormula core :=
    PacketFormula.transition t.sign t.band t.prefixValues trunc.terms.toList
  have hform_eq : form = PacketFormula.transition t.sign t.band t.prefixValues [] := by
    dsimp [form]; rw [hlist_nil]
  let eval_fn (idx : ι) :
      FormulaEvaluation (E' idx) form
        ((T.test idx).admittedRegion H t.sign t.band .fringe) :=
    { atom_domains := by
        intro a' ha'
        rw [hform_eq] at ha'
        simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
          PacketFormula.sum, List.map_nil, List.foldr_nil, PacketFormula.atoms,
          List.append_nil, List.mem_singleton] at ha'
        subst ha'
        exact transition_parent_domain (seed idx) (E' idx) (same idx) t hparent_lbl H (cover idx)
      jet := fun _ _ => 0
      local_formula := by
        intro z hz
        have hz_dom : z ∈ ((T.test idx).geometry.room t.sign t.band).domain := hz.1.1
        have hz_ev : z ∈ (E' idx).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ :=
          transition_parent_domain (seed idx) (E' idx) (same idx) t hparent_lbl H (cover idx) hz
        obtain ⟨_, r, _, hzW, htag, hloc⟩ :=
          ((E' idx).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).locally_represented z hz_ev
        refine ⟨Set.univ, fun _ _ => 0, isOpen_univ, Set.mem_univ _, ?_, ?_, ?_⟩
        · intro a' ha'
          rw [hform_eq] at ha'
          simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
            PacketFormula.sum, List.map_nil, List.foldr_nil, PacketFormula.atoms,
            List.append_nil, List.mem_singleton] at ha'
          subst ha'
          obtain ⟨r', hdom_eq, hval_eq⟩ := liftedFunction_eq_domain_value_local hraw_zero r
          refine ⟨r, htag, ?_, ?_⟩
          · intro y _
            change y ∈ (core.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).domain r
            rw [hdom_eq]
            exact Set.mem_univ _
          · intro y _
            change (0 : ℂ) = (core.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value r y
            rw [hval_eq]
            rfl
        · intro x _
          rw [hform_eq]
          simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
            PacketFormula.sum, PacketFormula.RegularAt]
        · intro w
          have heval0 : form.eval (fun _ _ => 0) = fun _ => 0 := by
            rw [hform_eq]
            funext x
            simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
              PacketFormula.sum, PacketFormula.eval]
          rw [heval0, complexIndependentJet_const_zero_local w] }
  refine ⟨{
    truncation := trunc
    truncation_terms := (additivePrefixPlan hmodel X G word pd R').truncation_terms t ht
    evaluation := eval_fn
    estimate := fun idx w _ z _ => by
      change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg hK (Real.exp_pos _).le
  }, rfl⟩

/-- The selected transition vanishes on the covered fringe.
Source: 03-separation.tex:91–147, 04-calculus.tex:95–109 and 06-additive.tex:1300–1365. -/
theorem additive_transition_beforeLead_of_zero_mem (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (same : ∀ i, (E' i).domain = (seed i).domain)
    (window : PacketFamilyCoverage T seed)
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hband : t.band < additiveOuterLeadNode hmodel G)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (h0mem : (0 : ℝ) ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children t.sign t.band t.prefixValues) :
    EventuallyInThreshold T fun K H =>
      ∃ U : UniformTransition T E' t H K,
        U.truncation =
          (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht := by
  classical
  let pd := additivePrefixData_mk hmodel X G word
  let J := additivePrefixJet hmodel X G word pd
  let core := J.toCore (additiveMap_nodes_pos hmodel G)
  let trunc := (additivePrefixPlan hmodel X G word pd R').truncation t ht
  have hterms_eq : trunc.terms = ({0} : Finset ℝ) := by
    ext a'
    rw [trunc.exact_terms, Finset.mem_singleton]
    constructor
    · intro h
      exact (children_subset_zero_before_lead_local hmodel X G word hband t.prefixValues h.1).1
    · rintro rfl
      refine ⟨h0mem, ?_⟩
      have hcut : t.budget < trunc.cutoff := trunc.deeper
      have h0_cut : 0 < max 0 t.budget + 1 := by
        have := le_max_left 0 t.budget; linarith
      exact h0_cut
  have hlist_zero : trunc.terms.toList = [0] := by
    rw [hterms_eq, Finset.toList_singleton]
  have h0_in_terms : (0 : ℝ) ∈ trunc.terms := by
    rw [hterms_eq]; exact Finset.mem_singleton_self 0
  have hparent_lbl : (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈
      (additivePrefixPlan hmodel X G word pd R').working.labels :=
    transition_parent_mem_labels_local hmodel X G word pd R' t ht
  let u_child : PacketDomainUse m :=
    PacketDomainUse.mk t.sign (PacketLabel.child t.band t.prefixValues 0) none t.band .fringe
  have hchild_use : u_child ∈ (additivePrefixPlan hmodel X G word pd R').working.domainUses :=
    (additivePrefixPlan hmodel X G word pd R').child_use t ht 0 h0_in_terms
  -- Parent and child raw functions both equal additiveCentral
  have hparent_cent : additiveLabelCentral hmodel X G word (additivePrefixData_mk hmodel X G word) t.sign t.band t.prefixValues := by
    by_cases h0 : t.band.val = 0
    · exact Or.inl h0
    · exact Or.inr ⟨hpres, hband.le⟩
  have hparent_raw : core.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ =
      additiveCentral X (additiveChartData G) word :=
    additiveCentral_raw_eq_local hmodel X G word hparent_cent
  let j_next : Fin m := ⟨t.band.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hband)
    (additiveOuterLeadNode hmodel G).isLt⟩
  have hchild_eq_jnext : PacketLabel.child t.band t.prefixValues 0 =
      ⟨j_next.castSucc, Fin.snoc t.prefixValues 0⟩ := rfl
  have hchild_pres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) t.sign
      ⟨j_next.castSucc, Fin.snoc t.prefixValues 0⟩ := by
    rintro ⟨u, hu, hnot⟩
    simp only [Fin.val_castSucc, j_next] at hu
    have hu_eq : u = t.band := Fin.ext (by omega)
    subst hu_eq
    have hval_last : (Fin.snoc (α := fun _ => ℝ) t.prefixValues 0)
        ⟨t.band.val, Nat.lt_succ_self _⟩ = 0 := by
      have hidx : (⟨t.band.val, Nat.lt_succ_self _⟩ : Fin (t.band.val + 1)) =
          Fin.last t.band.val := Fin.ext rfl
      rw [hidx, Fin.snoc_last]
    have hpref_eq : (fun q : Fin t.band.val =>
        (Fin.snoc (α := fun _ => ℝ) t.prefixValues 0) ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) =
          t.prefixValues := by
      funext q
      have hq : (⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ : Fin (t.band.val + 1)) = q.castSucc :=
        Fin.ext rfl
      rw [hq, Fin.snoc_castSucc]
    change (Fin.snoc (α := fun _ => ℝ) t.prefixValues 0) ⟨t.band.val, Nat.lt_succ_self _⟩ ∉
      (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children t.sign t.band
        (fun q : Fin t.band.val =>
          (Fin.snoc (α := fun _ => ℝ) t.prefixValues 0) ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) at hnot
    rw [hval_last, hpref_eq] at hnot
    exact hnot h0mem
  have hchild_cent : additiveLabelCentral hmodel X G word (additivePrefixData_mk hmodel X G word) t.sign j_next
      (Fin.snoc t.prefixValues 0) :=
    Or.inr ⟨hchild_pres, Nat.succ_le_of_lt hband⟩
  have hchild_raw : core.raw t.sign (PacketLabel.child t.band t.prefixValues 0) =
      additiveCentral X (additiveChartData G) word := by
    rw [hchild_eq_jnext]
    exact additiveCentral_raw_eq_local hmodel X G word hchild_cent
  let a₁ : PacketAtom core := .raw t.sign ⟨t.band.castSucc, t.prefixValues⟩
  let a₂ : PacketAtom core := .logarithm t.sign t.band t.band
  let a₃ : PacketAtom core := .raw t.sign (PacketLabel.child t.band t.prefixValues 0)
  have ha₁_ne_a₂ : a₁ ≠ a₂ := by dsimp [a₁, a₂]; intro h; cases h
  have ha₁_ne_a₃ : a₁ ≠ a₃ := by
    intro h
    injection h with _ hlbl
    have hv := congrArg (fun p : PacketLabel m => p.1.val) hlbl
    simp only [PacketLabel.child, Fin.val_castSucc] at hv
    omega
  have ha₂_ne_a₃ : a₂ ≠ a₃ := by dsimp [a₂, a₃]; intro h; cases h
  apply eventuallyInThreshold_of_coverage window
  intro K H hK cover
  let form : PacketFormula core :=
    PacketFormula.transition t.sign t.band t.prefixValues trunc.terms.toList
  have hform_eq : form = PacketFormula.transition t.sign t.band t.prefixValues [0] := by
    dsimp [form]; rw [hlist_zero]
  let eval_fn (idx : ι) :
      FormulaEvaluation (E' idx) form
        ((T.test idx).admittedRegion H t.sign t.band .fringe) :=
    { atom_domains := by
        intro a' ha'
        rw [hform_eq] at ha'
        simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
          PacketFormula.sum, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          PacketFormula.atoms, List.nil_append, List.append_nil, List.cons_append,
          List.mem_cons, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | (rfl | rfl)
        · exact transition_parent_domain (seed idx) (E' idx) (same idx) t hparent_lbl H (cover idx)
        · exact fun _ hz => hz.1.1
        · exact transition_child_domain (seed idx) (E' idx) (same idx) t 0 hchild_use H (cover idx)
      jet := fun _ _ => 0
      local_formula := by
        intro z hz
        have hz_dom : z ∈ ((T.test idx).geometry.room t.sign t.band).domain := hz.1.1
        have hz_a₁ : z ∈ a₁.domain (E' idx) :=
          transition_parent_domain (seed idx) (E' idx) (same idx) t hparent_lbl H (cover idx) hz
        have hz_a₂ : z ∈ a₂.domain (E' idx) := hz_dom
        have hz_a₃ : z ∈ a₃.domain (E' idx) :=
          transition_child_domain (seed idx) (E' idx) (same idx) t 0 hchild_use H (cover idx) hz
        obtain ⟨_, r₁, _, hzW₁, htag₁, hloc₁⟩ :=
          (a₁.evaluation (E' idx)).locally_represented z hz_a₁
        obtain ⟨_, r₂, _, hzW₂, htag₂, hloc₂⟩ :=
          (a₂.evaluation (E' idx)).locally_represented z hz_a₂
        obtain ⟨_, r₃, _, hzW₃, htag₃, hloc₃⟩ :=
          (a₃.evaluation (E' idx)).locally_represented z hz_a₃
        let W : Set (ComplexSpace (n + k)) :=
          a₁.function.domain r₁ ∩ a₂.function.domain r₂ ∩ a₃.function.domain r₃
        have hW_open : IsOpen W :=
          ((a₁.function.domain_open r₁).inter (a₂.function.domain_open r₂)).inter
            (a₃.function.domain_open r₃)
        have hxz_W : (T.test idx).input z ∈ W :=
          ⟨⟨(hloc₁ z ⟨hzW₁, hz_a₁⟩).1, (hloc₂ z ⟨hzW₂, hz_a₂⟩).1⟩,
            (hloc₃ z ⟨hzW₃, hz_a₃⟩).1⟩
        let v_z : PacketAtom core → ComplexSpace (n + k) → ℂ := fun a' =>
          if a' = a₁ then a₁.function.value r₁
          else if a' = a₂ then a₂.function.value r₂
          else if a' = a₃ then a₃.function.value r₃
          else fun _ => 0
        have hv₁ : v_z a₁ = a₁.function.value r₁ := ite_eq_left rfl
        have hv₂ : v_z a₂ = a₁.function.value r₁ ∨ True → v_z a₂ = a₂.function.value r₂ :=
          fun _ => by dsimp [v_z]; rw [ite_eq_right ha₁_ne_a₂.symm, ite_eq_left rfl]
        have hv₂' : v_z a₂ = a₂.function.value r₂ := hv₂ (Or.inr trivial)
        have hv₃ : v_z a₃ = a₃.function.value r₃ := by
          dsimp [v_z]; rw [ite_eq_right ha₁_ne_a₃.symm, ite_eq_right ha₂_ne_a₃.symm, ite_eq_left rfl]
        have hr₁_eq_r₃ : a₁.function.value r₁ = a₃.function.value r₃ := by
          obtain ⟨r₁', -, hval₁⟩ := liftedFunction_eq_domain_value_local hparent_raw r₁
          obtain ⟨r₃', -, hval₃⟩ := liftedFunction_eq_domain_value_local hchild_raw r₃
          exact hval₁.trans (rfl.trans hval₃.symm)
        refine ⟨W, v_z, hW_open, hxz_W, ?_, ?_, ?_⟩
        · intro a' ha'
          rw [hform_eq] at ha'
          simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
            PacketFormula.sum, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
            PacketFormula.atoms, List.nil_append, List.append_nil, List.cons_append,
            List.mem_cons, List.not_mem_nil, or_false] at ha'
          rcases ha' with h_eq1 | (h_eq2 | h_eq3)
          · subst h_eq1
            exact ⟨r₁, htag₁, fun _ hy => hy.1.1, fun _ _ => congrFun hv₁ _⟩
          · subst h_eq2
            exact ⟨r₂, htag₂, fun _ hy => hy.1.2, fun _ _ => congrFun hv₂' _⟩
          · subst h_eq3
            exact ⟨r₃, htag₃, fun _ hy => hy.2, fun _ _ => congrFun hv₃ _⟩
        · intro x _
          rw [hform_eq]
          simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
            PacketFormula.sum, PacketFormula.RegularAt]
        · intro w
          have heval0 : form.eval v_z = fun _ => 0 := by
            rw [hform_eq]
            funext x
            simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
              PacketFormula.sum, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
              PacketFormula.eval, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
              one_mul, add_zero]
            change v_z a₁ x + (-1 : ℂ) * v_z a₃ x = 0
            rw [hv₁, hv₃, ← hr₁_eq_r₃]
            ring
          rw [heval0, complexIndependentJet_const_zero_local w] }
  refine ⟨{
    truncation := trunc
    truncation_terms := (additivePrefixPlan hmodel X G word pd R').truncation_terms t ht
    evaluation := eval_fn
    estimate := fun idx w _ z _ => by
      change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg hK (Real.exp_pos _).le
  }, rfl⟩

/-! ### Cutoff derivative bounds and holomorphic zero-source decompositions -/

def CutoffTrigForm {d : ℕ} (idx : Fin d) (g : ComplexSpace d → ℂ) : Prop :=
  ∃ a₀ b₁ b₂ : ℝ, |a₀| + |b₁| + |b₂| ≤ 1 ∧
    ∀ x : ComplexSpace d,
      g x = ((a₀ + b₁ * Real.sin (x idx).re + b₂ * Real.cos (x idx).re : ℝ) : ℂ)

theorem cutoffTrigForm_step_local {d : ℕ} {idx : Fin d} {g : ComplexSpace d → ℂ}
    (hg : CutoffTrigForm idx g) (slot : ComplexDerivativeSlot d) :
    CutoffTrigForm idx
      (fun x => fderiv ℝ g x (Pi.single slot.1 (if slot.2 then Complex.I else 1))) := by
  obtain ⟨a₀, b₁, b₂, hab, hge⟩ := hg
  let L_re : ComplexSpace d →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) idx)
  let v := slotDirection_local slot
  let lam : ℝ := L_re v
  have hlam : |lam| ≤ 1 := by
    have h1 : |lam| ≤ ‖v idx‖ := Complex.abs_re_le_norm (v idx)
    have h2 : ‖v idx‖ ≤ ‖v‖ := norm_le_pi_norm v idx
    have h3 : ‖v‖ = 1 := norm_slot_direction_local slot
    linarith
  refine ⟨0, -b₂ * lam, b₁ * lam, ?_, fun x => ?_⟩
  · rw [abs_zero, zero_add, abs_mul, abs_neg, abs_mul]
    calc |b₂| * |lam| + |b₁| * |lam|
      _ = (|b₁| + |b₂|) * |lam| := by ring
      _ ≤ (|a₀| + |b₁| + |b₂|) * 1 :=
          mul_le_mul (by linarith [abs_nonneg a₀]) hlam (abs_nonneg lam) (by positivity)
      _ ≤ 1 := by linarith
  · let h_real : ℝ → ℝ := fun t => a₀ + b₁ * Real.sin t + b₂ * Real.cos t
    have hgeq : g = (⇑Complex.ofRealCLM) ∘ (h_real ∘ ⇑L_re) := by
      funext y
      exact hge y
    have hh_deriv : HasDerivAt h_real
        (b₁ * Real.cos (L_re x) - b₂ * Real.sin (L_re x)) (L_re x) := by
      have hs : HasDerivAt (fun t => b₁ * Real.sin t) (b₁ * Real.cos (L_re x)) (L_re x) :=
        (Real.hasDerivAt_sin (L_re x)).const_mul b₁
      have hc : HasDerivAt (fun t => b₂ * Real.cos t) (-(b₂ * Real.sin (L_re x))) (L_re x) := by
        have h := (Real.hasDerivAt_cos (L_re x)).const_mul b₂
        rw [mul_neg] at h
        exact h
      have h0 : HasDerivAt (fun _ : ℝ => a₀) 0 (L_re x) := hasDerivAt_const _ _
      have hsum := (h0.add hs).add hc
      rw [zero_add, ← sub_eq_add_neg] at hsum
      exact hsum
    have hcomp_real := hh_deriv.comp_hasFDerivAt x L_re.hasFDerivAt
    have hcomp_c := Complex.ofRealCLM.hasFDerivAt.comp x hcomp_real
    change (fderiv ℝ g x) v = _
    rw [hgeq, hcomp_c.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      smul_eq_mul, Complex.ofRealCLM_apply]
    change (((b₁ * Real.cos (x idx).re - b₂ * Real.sin (x idx).re) * lam : ℝ) : ℂ) = _
    congr 1
    ring

theorem cutoffTrigForm_additivePrefixCutoff_jet (G : PrimitiveFlagMap model D)
    (c : Fin (n + k) × Bool) (r : (additivePrefixCutoff G c).Representative) :
    ∀ w : List (ComplexDerivativeSlot (n + k)),
      CutoffTrigForm c.1 (complexIndependentJet w ((additivePrefixCutoff G c).value r))
  | [] => by
      by_cases hb : c.2
      · refine ⟨1 / 2, 1 / 4, 0, by norm_num, fun x => ?_⟩
        change (additivePrefixCutoffReal c x : ℂ) = _
        simp [additivePrefixCutoffReal, hb]
      · refine ⟨1 / 2, 0, 1 / 4, by norm_num, fun x => ?_⟩
        change (additivePrefixCutoffReal c x : ℂ) = _
        simp [additivePrefixCutoffReal, hb]
  | slot :: rest => by
      obtain ⟨j, im⟩ := slot
      exact cutoffTrigForm_step_local (cutoffTrigForm_additivePrefixCutoff_jet G c r rest) (j, im)

theorem norm_complexIndependentJet_additivePrefixCutoff_le_one
    (G : PrimitiveFlagMap model D) (c : Fin (n + k) × Bool)
    (r : (additivePrefixCutoff G c).Representative)
    (w : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) :
    ‖complexIndependentJet w ((additivePrefixCutoff G c).value r) x‖ ≤ 1 := by
  obtain ⟨a₀, b₁, b₂, hab, hge⟩ := cutoffTrigForm_additivePrefixCutoff_jet G c r w
  rw [hge x, Complex.norm_real, Real.norm_eq_abs]
  have hs : |b₁ * Real.sin (x c.1).re| ≤ |b₁| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hc : |b₂ * Real.cos (x c.1).re| ≤ |b₂| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have htri1 := abs_add_le (a₀ + b₁ * Real.sin (x c.1).re) (b₂ * Real.cos (x c.1).re)
  have htri2 := abs_add_le a₀ (b₁ * Real.sin (x c.1).re)
  linarith

theorem logPlusNorm_additivePrefixCutoff_jet_eq_zero
    (G : PrimitiveFlagMap model D) (c : Fin (n + k) × Bool)
    (r : (additivePrefixCutoff G c).Representative)
    (w : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) :
    logPlusNorm (complexIndependentJet w ((additivePrefixCutoff G c).value r) x) = 0 := by
  unfold logPlusNorm
  rw [max_eq_left (norm_complexIndependentJet_additivePrefixCutoff_le_one G c r w x), Real.log_one]

theorem differentiableAt_test_input_local {R : PacketRequest m n k b}
    (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    DifferentiableAt ℂ T.input z := by
  have hord_dom : z ∈ T.ordinary.domain := (T.room_ordinary_range hz).1
  have hpath_dom : z ∈ T.path.domain := T.geometry.path_domain sign j hz
  have hord_diff : DifferentiableAt ℂ T.ordinary.value z :=
    (T.ordinary.holomorphic z hord_dom).differentiableAt
  have hfree_diff : DifferentiableAt ℂ T.path.freeLog z :=
    (T.path.freeLog_analytic z hpath_dom).differentiableAt
  rw [differentiableAt_pi]
  intro idx
  refine Fin.addCases (fun u => ?_) (fun u => ?_) idx
  · have heq : (fun w => T.input w (Fin.castAdd k u)) = fun w => T.ordinary.value w u := by
      funext w; simp [PacketTest.input, Fin.append_left]
    rw [heq]
    exact (differentiableAt_pi.mp hord_diff) u
  · have heq : (fun w => T.input w (Fin.natAdd n u)) =
        fun w => Complex.exp (T.path.freeLog w u) := by
      funext w; simp [PacketTest.input, Fin.append_right]
    rw [heq]
    exact ((differentiableAt_pi.mp hfree_diff) u).cexp

theorem holomorphic_independentDefect_zero_local {Tag : Type}
    {g h : LiftedFunction Tag (n + k)} (heq : g = h)
    (hana : ∀ r', AnalyticOnNhd ℂ (h.value r') (h.domain r'))
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {D_ev : Set ℂ} (hopen : IsOpen D_ev)
    (V : LiftedEvaluation g D_ev T.input)
    {sign : Bool} {j : Fin m} {z : ℂ}
    (hz_room : z ∈ (T.geometry.room sign j).domain)
    (hz_ev : z ∈ D_ev)
    (w : List (ComplexDerivativeSlot (n + k)))
    (dir : DefectDirection (n + k)) :
    liftedDefect V w dir z = 0 := by
  obtain ⟨r', hx_dom, hev_eq⟩ := liftedEvaluation_eventuallyEq_of_eq_local heq hopen V hz_ev
  have hjet_ana : AnalyticOnNhd ℂ (complexIndependentJet w (h.value r')) (h.domain r') :=
    analyticOnNhd_complexIndependentJet_local (h.domain_open r') (hana r') w
  have hjet_diff : DifferentiableAt ℂ (complexIndependentJet w (h.value r')) (T.input z) :=
    (hjet_ana (T.input z) hx_dom).differentiableAt
  cases dir with
  | independent u =>
      change V.jet ((u, true) :: w) z - Complex.I * V.jet ((u, false) :: w) z = 0
      rw [(hev_eq ((u, true) :: w)).eq_of_nhds, (hev_eq ((u, false) :: w)).eq_of_nhds]
      change fderiv ℝ (complexIndependentJet w (h.value r')) (T.input z)
          (Pi.single u Complex.I) -
        Complex.I * fderiv ℝ (complexIndependentJet w (h.value r')) (T.input z)
          (Pi.single u 1) = 0
      have hsmul : (Pi.single u Complex.I : ComplexSpace (n + k)) =
          Complex.I • (Pi.single u (1 : ℂ) : ComplexSpace (n + k)) := by
        funext q
        by_cases hqu : q = u
        · subst hqu; simp
        · simp [Pi.single_eq_of_ne hqu]
      rw [fderiv_real_eq_complex_apply_local hjet_diff,
        fderiv_real_eq_complex_apply_local hjet_diff,
        hsmul, ContinuousLinearMap.map_smul, smul_eq_mul, sub_self]
  | path =>
      change fderiv ℝ (V.jet w) z Complex.I - Complex.I * fderiv ℝ (V.jet w) z 1 = 0
      have hcomp_diff : DifferentiableAt ℂ
          (fun z' => complexIndependentJet w (h.value r') (T.input z')) z :=
        hjet_diff.comp z (differentiableAt_test_input_local T hz_room)
      rw [(hev_eq w).fderiv_eq]
      rw [hcomp_diff.fderiv_restrictScalars ℝ]
      simp only [ContinuousLinearMap.coe_restrictScalars']
      have hsmul : (Complex.I : ℂ) = Complex.I • (1 : ℂ) := by simp
      conv_lhs => arg 1; arg 2; rw [hsmul]
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]
      exact sub_self _

/-- A holomorphic raw has zero defect on its admitted source region. -/
def holomorphic_sourceDecomposition_zero_on_region
    {C : PacketCore (FlagLift F) F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (Ev : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    {h : LiftedFunction (FlagLift F) (n + k)}
    (heq : C.raw sign ⟨j.castSucc, α⟩ = h)
    (hana : ∀ r', AnalyticOnNhd ℂ (h.value r') (h.domain r'))
    (w : List (ComplexDerivativeSlot (n + k)))
    (dir : DefectDirection (n + k)) (H : RateThreshold m)
    (hatom : T.sourceRegion H sign j (.raw sign ⟨j.castSucc, α⟩ : PacketAtom C) ⊆
      Ev.domain sign ⟨j.castSucc, α⟩) :
    SourceDecomposition Ev sign j (.raw sign ⟨j.castSucc, α⟩) w dir H where
  count := 0
  source := Fin.elim0
  atom_domain := hatom
  exact_sum := fun z hz => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact holomorphic_independentDefect_zero_local heq hana
      (Ev.domain_open sign ⟨j.castSucc, α⟩) (Ev.raw sign ⟨j.castSucc, α⟩) hz.1.1.1
      (hatom hz) w dir
  root_count := fun _ => rfl

/-- Specialization of the holomorphic decomposition to a listed raw label. -/
def holomorphic_sourceDecomposition_zero_local
    {C : PacketCore (FlagLift F) F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (Ev : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (_hα : (sign, ⟨j.castSucc, α⟩) ∈ R.labels)
    {h : LiftedFunction (FlagLift F) (n + k)}
    (heq : C.raw sign ⟨j.castSucc, α⟩ = h)
    (hana : ∀ r', AnalyticOnNhd ℂ (h.value r') (h.domain r'))
    (w : List (ComplexDerivativeSlot (n + k)))
    (dir : DefectDirection (n + k)) (H : RateThreshold m)
    (hatom : T.sourceRegion H sign j (.raw sign ⟨j.castSucc, α⟩ : PacketAtom C) ⊆
      Ev.domain sign ⟨j.castSucc, α⟩) :
    SourceDecomposition Ev sign j (.raw sign ⟨j.castSucc, α⟩) w dir H :=
  holomorphic_sourceDecomposition_zero_on_region Ev sign j α heq hana w dir H hatom

end Hilbert16.AdditiveA
