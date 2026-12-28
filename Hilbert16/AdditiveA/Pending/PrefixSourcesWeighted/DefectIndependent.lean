import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffCostLarge
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.WeightedDefectLabel
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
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
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The independent anti-Cauchy–Riemann defects of the bin-weighted prefix values

On a weighted band the prefix value is a sum over fixed-factor bins of the outer clock
(`16 Re outerLeadLog`), of the inner clock, or of both, of holomorphic truncations at a frozen anchor
and a frozen optimal order. The anti-Cauchy–Riemann defect, with any fixed requested derivative and
in any direction, is a sum over neighbouring bins of derivatives of the bin weights times differences
of neighbouring truncations; these differences are `e^{-c|Q|}` or `e^{-c|q|}` while the corresponding
clock is active (`X.fringe_anchor_difference`, the optimal-order Gevrey tails, `X.inner_formal`).
Since `|Q| ≍ e^{Re f_i}` and `|q| ≍ e^{Re f_l}`, the defect is bounded by the simple costs of the
cutoff nodes of the band.
Source: `06-additive.tex:1436–1460,1519–1550`; `04-calculus.tex:101–127`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The raw function of a present prefix label after the leading node is the prefix raw function. -/
private theorem weightedRaw_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α) :
    (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).raw
        sign ⟨j.castSucc, α⟩ =
      additivePrefixRaw hmodel X G word sign ⟨j.castSucc, α⟩ := by
  obtain ⟨h0, ha, -⟩ := hp
  have hroot : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    apply h0
    have hv := congrArg Fin.val h
    simpa using hv
  have hnotlast : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by
    intro hlast
    have hv := congrArg Fin.val hlast
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    exact Nat.ne_of_lt j.isLt hv
  change additiveRaw X (additiveChartData G) word
      (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      (additivePrefixRaw hmodel X G word) sign ⟨j.castSucc, α⟩ = _
  unfold additiveRaw
  rw [ite_eq_right hroot, ite_eq_right ha, dite_eq_right hnotlast]

/-- On a requested present label after the leading node, the raw jets of a re-evaluation are the
independent jets of the prefix value at the test input, which lies in the prefix domain. -/
private theorem weightedJet_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b)
    {T : PacketTest F n b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working}
    (Ev : PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α)
    {z : ℂ} (hz' : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    T.input z ∈ additivePrefixDomain hmodel X G sign j.val ∧ ∀ w,
      (Ev.raw sign ⟨j.castSucc, α⟩).jet w z =
        complexIndependentJet w (additivePrefixValue hmodel X G word sign j.val j.isLt.le α)
          (T.input z) := by
  have hgt : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (additiveOuterLeadNode hmodel G).val :=
    not_le.mpr hp.2.2
  have hraw := (weightedRaw_eq hmodel X G word hp).trans
    (additivePrefixRaw_eq_of_gt hmodel X G word sign ⟨j.castSucc, α⟩ hgt)
  obtain ⟨r', hdom, hjet⟩ :=
    liftedEvaluation_jet_of_eq_local hraw (Ev.raw sign ⟨j.castSucc, α⟩) hz'
  exact ⟨hdom.1, hjet⟩

/-- Readiness for the logarithm comparison of the last node places the point beyond a given time. -/
private theorem ready_re_ge' {R : PacketRequest m n k b} {T : PacketTest F n b R} (hm : 0 < m)
    {H : RateThreshold m} (u₀ : ℝ)
    (hH : ((RateExpression.logarithm ⟨m - 1, by omega⟩, Real.exp u₀) : RateExpression m × ℝ) ∈
      H.comparisons)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (hready : H.Ready T.path z.re) : u₀ ≤ z.re := by
  have h := hready _ hH
  have hlast : T.path.smallestNode = ⟨m - 1, by omega⟩ := by
    apply Fin.ext
    have := T.path.smallest_last
    simp only
    omega
  have hstart : T.path.start < z.re := by
    have h1 := hz.1
    rw [T.geometry.common_start] at h1
    exact lt_of_le_of_lt T.geometry.path_start h1
  have hlog := T.path.smallest_log z.re hstart
  rw [hlast] at hlog
  change Real.exp u₀ ≤ T.path.referenceLog ⟨m - 1, by omega⟩ z.re at h
  rw [hlog] at h
  exact Real.exp_le_exp.mp h

/-- The independent anti-Cauchy–Riemann defects of the post-lead prefix labels on the weighted bands are
exponentially small in the simple costs `exp (Re f_r)` of the cutoff nodes `r` of the band, up to a
factor exponential in the logarithmic size of the scales from the band on, with every requested
derivative, on the whole band room beyond a threshold.

Proof outline. At `x₀ := input z` the bin weights are `β_p := binBump (16 Re L − p)` with `L` the outer
(`outerLeadLog`) or inner (`innerLeadLog`) clock logarithm; on the moving balls of radius `ρ e^{-c t}`
(`t := chartScaleMass … j`) of the scale bounds (`PrefixWeightedScale.lean`: the per-bin facts `hF p` of
`additivePrefix_primaryOuterExtract_bound`, `…ordinaryOuterExtract_bound`, `…innerFormalExtract_bound`,
`…doubleFormalExtract_bound`) only four bins are active, each bin term `Y_p` is holomorphic with
`‖Y_p‖ ≤ K₀ e^{C₀ t}`. Since `∑_p β_p = 1`, `∂̄_c (∑_p β_p Y_p) = ∑_p ∂̄_c β_p · (Y_p − Y_{p₀})`; the
differences of neighbouring bin terms are `e^{-c|Q|}` (`X.fringe_anchor_difference`, the optimal-order
Gevrey tails, `OptimalGevreySum`) or `e^{-c|q|}` (`X.inner_formal`), linearly through `paramExtract`
(`paramExtract_localBall_bound` is linear in its bound `M`); Cauchy on the ball for the holomorphic
differences and the bump-derivative bounds (`BinWindowJetBound`) for the weights give every jet; the
double bins split into the outer part (differences in `p`) and the inner part (differences in `p'`).
Finally `|Q| ≥ (A₀/2) e^{Re f_i}` and `|q| ≥ (A₁/2) e^{Re f_l}` on these bands (`additiveThetaQ`,
`additiveThetaInner` small) and the cutoff nodes `i`, `l` belong to `cutoffNodes F j` on the bands where
their bins act (`inner_retirement_order_local`). Polynomial factors in `|Q|`, `|q|` are absorbed by
halving `c₀`.
Source: `06-additive.tex:1436–1460,1519–1550`; `04-calculus.tex:101–127`. -/
theorem additivePrefix_weightedDefect_independent (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (hT : T.Covers
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i)) :
    ∃ c₀ B : ℝ, 0 < c₀ ∧ 0 ≤ B ∧ EventuallyInThreshold T fun K H =>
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
  have hm : 0 < m := additiveMap_nodes_pos hmodel G
  let W := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working
  let N : ℕ := W.derivatives.sup List.length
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
      ∃ d : ℝ × ℝ × ℝ × RateThreshold m, 0 ≤ d.1 ∧ 0 ≤ d.2.1 ∧ 0 < d.2.2.1 ∧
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
                    ‖flagScales (additiveChartExtension G) ((T.test i).input z) r‖))) := by
    intro sign j α
    by_cases h : (additiveOuterLeadNode hmodel G).val < j.val ∧ additiveWeightedBand hmodel G j.val
    · obtain ⟨A, B, c₁, hA, hB, hc₁, H, hH, hbound⟩ :=
        additivePrefix_weightedDefect_label hmodel X G word R' T hrooms sign j α h.1 h.2 N
      exact ⟨(A, B, c₁, H), hA, hB, hc₁, hH, fun _ _ => hbound⟩
    · exact ⟨(0, 0, 1, ⟨[]⟩), le_rfl, le_rfl, one_pos, fun e he => by simp at he,
        fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose d hd using hdata
  let dl : (Bool × PacketLabel m) → ℝ × ℝ × ℝ × RateThreshold m := fun L =>
    if h : L.2.1.val < m then d L.1 ⟨L.2.1.val, h⟩ L.2.2 else (0, 0, 1, ⟨[]⟩)
  have hdl : ∀ (sign : Bool) (j : Fin m) (α : Space j.val),
      dl (sign, ⟨j.castSucc, α⟩) = d sign j α := by
    intro sign j α
    simp only [dl, Fin.val_castSucc, dif_pos j.isLt]
  have hdl_pos : ∀ L, 0 < (dl L).2.2.1 := by
    intro L
    simp only [dl]
    split_ifs with h
    · exact (hd L.1 ⟨L.2.1.val, h⟩ L.2.2).2.2.1
    · exact one_pos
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
  set Sinv : ℝ := ∑ L ∈ requestedMainLabels W, 1 / (dl L).2.2.1 with hSinv
  have hSinv0 : 0 ≤ Sinv := Finset.sum_nonneg fun L _ => (one_div_pos.mpr (hdl_pos L)).le
  set c₀ : ℝ := 1 / (1 + Sinv) with hc₀def
  have hc₀ : 0 < c₀ := one_div_pos.mpr (by linarith)
  have hc₀le : ∀ L ∈ requestedMainLabels W, c₀ ≤ (dl L).2.2.1 := by
    intro L hL
    have h1 : 1 / (dl L).2.2.1 ≤ Sinv :=
      Finset.single_le_sum (f := fun L => 1 / (dl L).2.2.1)
        (fun L _ => (one_div_pos.mpr (hdl_pos L)).le) hL
    rw [hc₀def, div_le_iff₀ (by linarith)]
    have hp := hdl_pos L
    have hinv : (dl L).2.2.1 * (1 / (dl L).2.2.1) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]
  have hBtot0 : 0 ≤ Btot := Finset.sum_nonneg fun L _ => hdl_B L
  -- the cost lower bound and a time after which the clocks are large
  obtain ⟨ψ, Hc, hHc, hcost⟩ := chart_cutoffCost_large (additiveChartExtension G) T hrooms hside
  have hcmin := additiveClockCoeffMin_pos hmodel G
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, ∀ u ≥ u₀, ψ.value u ≤ additiveClockCoeffMin hmodel G / Real.exp 1 :=
    Filter.eventually_atTop.mp (ψ.tends_zero.eventually (Iic_mem_nhds (by positivity)))
  let last : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨tL, htL, htL1⟩ := T.logarithm_comparisons last
  let eL : RateExpression m × ℝ := (RateExpression.logarithm last, Real.exp u₀)
  refine ⟨c₀, Btot, hc₀, hBtot0, Atot,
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
  have hwlen : w.length ≤ N := Finset.le_sup (f := List.length) hw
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

end Hilbert16.AdditiveA
