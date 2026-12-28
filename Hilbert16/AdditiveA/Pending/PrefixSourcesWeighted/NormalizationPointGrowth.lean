import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.NormalizationJet
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.PlanInputOrdinaryRoom
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.Pending.PrefixWeightedScaleBase
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
/-!
# Pointwise growth of the band normalizations of the additive prefix data

A requested normalization of band `j` is the band monomial `exp (∑_{l ≥ j} ν_l Z_l)` evaluated on
the room of the band; its independent jets have logarithmic size affine in the logarithmic size of
the current scales from `j` on (finite triangular sensitivities of the scales).
Source: `06-additive.tex:1496–1518`; `04-calculus.tex:280–313`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Each current scale from band `j` on has its real part and its logarithmic size bounded by the
logarithmic scale mass from band `j` on. Source: `06-additive.tex:1496–1518`. -/
private theorem chartScaleMass_dominates {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (x : ComplexSpace (n + k)) (j : ℕ) (l : Fin m) (hl : j ≤ l.val) :
    |(flagScales E x l).re| ≤ chartScaleMass E x j ∧
      ‖flagScales E x l‖ ≤ Real.exp (chartScaleMass E x j) := by
  have hlog0 : 0 ≤ logPlusNorm (flagScales E x l) := Real.log_nonneg (le_max_left _ _)
  have hterm : |(flagScales E x l).re| + logPlusNorm (flagScales E x l) ≤
      chartScaleMass E x j := by
    unfold chartScaleMass
    refine Finset.single_le_sum
      (f := fun l : Fin m => |(flagScales E x l).re| + logPlusNorm (flagScales E x l))
      (fun l _ => add_nonneg (abs_nonneg _) (Real.log_nonneg (le_max_left _ _))) ?_
    simp [hl]
  have hre : |(flagScales E x l).re| ≤ chartScaleMass E x j := by
    linarith [abs_nonneg (flagScales E x l).re]
  refine ⟨hre, ?_⟩
  have hlog : logPlusNorm (flagScales E x l) ≤ chartScaleMass E x j := by
    linarith [abs_nonneg (flagScales E x l).re]
  unfold logPlusNorm at hlog
  have hpos : (0 : ℝ) < max 1 ‖flagScales E x l‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp hpos).mp hlog)

/-- The shift bound of `additivePrefix_shiftScaleBound` holds with one pair of constants for every
band normalization of a finite set. The constants do not depend on the point, the word or the
threshold. Source: `06-additive.tex:1496–1518`. -/
private theorem additivePrefix_normalizationShift_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (N : ℕ)
    (S : Finset (NormalizationRequest m)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ r ∈ S, ∀ x₀ : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        logPlusNorm (complexIndependentJet w
            (flagShiftFrom (additiveChartExtension G) r.band.val (fun l => -r.exponent l)) x₀) ≤
          A + B * chartScaleMass (additiveChartExtension G) x₀ r.band.val := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, le_rfl, fun r hr => by simp at hr⟩
  | @insert r S _ ih =>
    obtain ⟨A₁, B₁, hA₁, hB₁, hS⟩ := ih
    obtain ⟨A₀, B₀, hA₀, hB₀, hr₀⟩ := additivePrefix_shiftScaleBound hmodel X G r.band.val
      (fun l => -r.exponent l) N
    refine ⟨A₀ + A₁, B₀ + B₁, add_nonneg hA₀ hA₁, add_nonneg hB₀ hB₁, ?_⟩
    intro r' hr' x₀ hball w hw
    rcases Finset.mem_insert.mp hr' with h | hmem
    · rw [h]
      have hmass := chartScaleMass_nonneg (additiveChartExtension G) x₀ r.band.val
      have hbound := hr₀ x₀ hball (chartScaleMass (additiveChartExtension G) x₀ r.band.val) hmass
        (fun l hl => (chartScaleMass_dominates (additiveChartExtension G) x₀ r.band.val l hl).2)
        (fun l hl => (chartScaleMass_dominates (additiveChartExtension G) x₀ r.band.val l hl).1)
        w hw
      have hpos := mul_nonneg hB₁ hmass
      rw [add_mul]
      linarith
    · have hmass := chartScaleMass_nonneg (additiveChartExtension G) x₀ r'.band.val
      have hbound := hS r' hmem x₀ hball w hw
      have hpos := mul_nonneg hB₀ hmass
      rw [add_mul]
      linarith

/-- Pointwise growth of the requested band normalizations on the rooms of their bands.

Proof sketch (no threshold: `H₀ := ⟨[]⟩`). Let `N` bound the lengths of the requested words
(e.g. `working.derivatives.sup List.length`, as in `PrefixColumnStructure.lean:676`) and, for each of the
finitely many requested normalizations `r_n`, let `A_r, B_r` be the constants of
`additivePrefix_shiftScaleBound hmodel X G r_n.band.val (fun l => -r_n.exponent l) N`
(`PrefixWeightedScale.lean:51`); take `A, B` the sums (or maxima) over `working.normalizations`. At a room
point rewrite the jet by `chartNormalization_jet_eq_shift (additivePrefixJet …) (additiveMap_nodes_pos hmodel G)
(E' i) sign r_n (chartNormalization (E' i) sign r_n) w' z hz` (`PrefixColumnStructure/NormalizationJet.lean:45`)
and apply the shift bound at `x₀ := (T.test i).input z` with `t := chartScaleMass … r_n.band.val`: every
term of the mass is nonnegative, so for `l ≥ band`, `|Re Z_l| ≤ t` and
`‖Z_l‖ ≤ max 1 ‖Z_l‖ = exp (logPlusNorm Z_l) ≤ exp t`; the ordinary part lies in the ball by
`additivePrefix_plan_input_ordinaryBall … (PacketRequest.refines_refl _) (T.test i) sign r_n.band z hz`
(`PrefixColumnStructure/PlanInputOrdinaryRoom.lean:33`).
Source: `06-additive.tex:1496–1518`; `04-calculus.tex:280–313`. -/
theorem additivePrefix_normalizationPointGrowth (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ H : RateThreshold m, (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
      ∀ i sign r_n, r_n ∈
          (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.normalizations →
        ∀ w' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
        ∀ z, z ∈ ((T.test i).geometry.room sign r_n.band).domain → H.Ready (T.test i).path z.re →
          logPlusNorm ((chartNormalization (E' i) sign r_n).jet w' z) ≤
            A + B * chartScaleMass (additiveChartExtension G) ((T.test i).input z) r_n.band.val := by
  obtain ⟨A, B, hA, hB, hAB⟩ := additivePrefix_normalizationShift_bound hmodel X G
    ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives.sup
      List.length)
    ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.normalizations)
  refine ⟨A, B, hA, hB, ⟨[]⟩, ?_, ?_⟩
  · intro e he
    simp at he
  · intro H _ i sign r_n hr w' hw' z hz _
    rw [chartNormalization_jet_eq_shift
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (E' i) sign r_n (chartNormalization (E' i) sign r_n) w' z hz]
    exact hAB r_n hr _ (additivePrefix_plan_input_ordinaryBall hmodel X G word R' _
      (PacketRequest.refines_refl _) (T.test i) sign r_n.band z hz) w' (Finset.le_sup hw')

end Hilbert16.AdditiveA
