import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRectangleClockCases
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberRectangleCosts
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
import Hilbert16.CleanRoom.Calculus.TerminalRectangleCostInputsClock
import Hilbert16.CleanRoom.Calculus.TerminalRectangleCostsClock
import Hilbert16.CleanRoom.Calculus.TerminalTubeGeometryClock
import Hilbert16.CleanRoom.Calculus.TerminalWeightedComparisons
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.PrecedingTubeAdmissible
/-! # Cutoff costs far out on a dependent preceding rectangle

The cutoff baseline pays any fixed multiple of the preceding coordinate.
For an inner source the logarithmic gap between its dependent node and
the preceding node provides the spare. At the outer source, the rate in
the denominator provides it. Source: 03-separation.tex:776–786,959–998.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

set_option maxHeartbeats 14000000 in
/-- The real-coordinate cost of a small-reference cutoff pays any fixed
multiple once its rate and gap thresholds hold. -/
theorem exists_small_reference_cutoffSource_arbitrary_real_cost_clockWithin
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {v : ℝ}
    (clock : ClockValuesAtMost base.threshold v) (qClock : ClockValuesAtMost Q.far.threshold v)
    {W : ℝ} (hW : 0 < W)
    {N : ℝ} (N0 : 0 < N) (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧ M = bandRetainedSlope W 1 ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → p ≤ child → ∀ z : ℂ,
          z ∈ coupledDomain (A.test i).geometry sign p →
          far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          (A.test i).path.referenceLog r z.re ≤
            Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2) →
          ((G.packet i sign).source q).value z ≠ 0 →
          N * Real.exp ((A.test i).path.referenceLog (previousLevel p hp) z.re) /
            (A.test i).path.rate (previousLevel p hp) z.re ≤
              (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
  obtain ⟨c, _, hc, cosineFar, cosineClock, hbase, hcosine⟩ :=
    exists_inner_source_cosine_threshold_at_inner_angles_clockWithin Q base clock qClock elow helow hepslow
  obtain ⟨realFar, realClock, hcosineReady, hreal⟩ :=
    exists_small_reference_real_error_threshold_clockWithin Q cosineFar cosineClock
    hW (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨phaseFar, M, phaseClock, hMEq, hM, hM64, hrealReady, hphase⟩ :=
    exists_band_retained_tube_phase_threshold_displayed_clockWithin realFar realClock hW zero_lt_one
  obtain ⟨ratioFar, ratioClock, hphaseReady, hratio⟩ :=
    exists_rate_ratio_half_gap_threshold_clockWithin Q phaseFar phaseClock
  let level := max 1 (max (2 * N * Real.exp (1 / 4)) (4 * Real.log (N * Real.exp (1 / 4) / c)))
  have level1 : 1 ≤ level := le_max_left _ _
  let far := enlargeCoupledFarThresholdClockFree ratioFar level
  refine ⟨far, M, ratioClock.enlargeClockFree _, hMEq, hM, hM64, fun i u ready => hbase i u
    (hcosineReady i u (hrealReady i u (hphaseReady i u (raiseComparisonThreshold_ready_base ready)))), ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z hz hready hmargin hslope hheight hsmall hactive
  let P := (A.test i).path
  let j := (G.packet i sign).sourceBand q
  let s := previousLevel p hp
  let T := P.referenceLog s z.re
  let g := P.referenceLog r z.re - T
  let L := P.rate s z.re
  let f := (((A.test i).geometry.determination sign j).logarithm r z).re
  have hband := (G.packet i sign).source_in_band q hactive
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hband.1
  have hrate (l : Fin m) : 0 < P.rate l z.re := (A.test i).geometry.rates_positive true l z.re
    (by rwa [(A.test i).geometry.common_start])
  have hrprevious : r ≤ s := by
    have hjp := (G.packet i sign).sourceBand_le q
    change r.val < ((G.packet i sign).sourceBand q).val at hrj
    change ((G.packet i sign).sourceBand q).val ≤ p.val at hjp
    change r.val ≤ p.val - 1
    omega
  have hratioReady := raiseComparisonThreshold_ready_base hready
  have hphaseCenter := hphaseReady i z.re hratioReady
  have hrealCenter := hrealReady i z.re hphaseCenter
  have hcosineCenter := hcosineReady i z.re hrealCenter
  have horder := referenceLog_antitone_of_clockFree_ready ratioFar (zero_le_one.trans level1) hready
  have hg : 0 ≤ g := sub_nonneg.mpr (horder hrprevious)
  have speed : 2 * N * Real.exp (1 / 4) ≤ L := by
    obtain ⟨a, ha, hspeed⟩ := A.speed_comparisons s
    have threshold := enlargeClockFree_level hready ha (by rw [hspeed]; trivial)
    rw [hspeed] at threshold
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans threshold
  have hrealError := hreal i sign hp j r child z ((G.packet i sign).sourceBand_le q)
    hpchild hrprevious hr hpositive hchildbefore hband hrealCenter hmargin
    (hM64.trans hslope) hheight hsmall
  have hlogLower : T + 3 * g / 4 - 1 / 4 ≤ f := by
    have h := (abs_le.mp hrealError).1
    dsimp only [g, T, f, j, s, P] at *
    linarith only [h]
  have hexp : Real.exp (T - 1 / 4) ≤ Real.exp f :=
    Real.exp_le_exp.mpr (by linarith only [hlogLower, hg])
  have expCancel : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have divide : N / L ≤ Real.exp (-(1 / 4 : ℝ)) / 2 := by
    apply (div_le_iff₀ (hrate s)).mpr
    calc
      N = (Real.exp (-(1 / 4 : ℝ)) / 2) * (2 * N * Real.exp (1 / 4)) := by linear_combination -N * expCancel
      _ ≤ (Real.exp (-(1 / 4 : ℝ)) / 2) * L :=
        mul_le_mul_of_nonneg_left speed (by positivity)
  have simple : N * Real.exp T / L ≤ (1 : ℝ) / 2 * Real.exp f := by
    calc
      _ = (N / L) * Real.exp T := by ring
      _ ≤ (Real.exp (-(1 / 4 : ℝ)) / 2) * Real.exp T :=
        mul_le_mul_of_nonneg_right divide (Real.exp_pos _).le
      _ = (1 : ℝ) / 2 * Real.exp (T - 1 / 4) := by
        rw [div_mul_eq_mul_div, ← Real.exp_add, show -(1 / 4 : ℝ) + T = T - 1 / 4 by ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by norm_num)
  cases cosineNode with
  | none => exact simple.trans (mul_le_of_le_one_left (Real.exp_pos f).le (by norm_num))
  | some l =>
    change _ ≤ Real.exp f * Real.cos _
    by_cases earlier : j < p
    · have hcos := hcosine i sign q l z earlier (hlater l rfl) hz hcosineCenter hactive
      have hrl : r < l := hrj.trans_le (hlater l rfl)
      have hrateOrder := (A.test i).geometry.real_rate_order sign j r l z.re hband.1 hrl
      have hrateRatio := hratio i r s z.re hu hratioReady hrprevious
      have hden : P.rate l z.re ≤ L * Real.exp (g / 2) := hrateOrder.le.trans hrateRatio
      have cosine : c / (L * Real.exp (g / 2)) ≤ Real.cos
          ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
        (div_le_div_of_nonneg_left hc.le (hrate l) hden).trans hcos
      have before : r < s := by
        change r.val < p.val - 1
        change r.val < j.val at hrj
        change j.val < p.val at earlier
        omega
      obtain ⟨gapExpr, member, gap⟩ := A.gap_comparisons r s before
      have margin := enlargeClockFree_level hready member (by rw [gap]; trivial)
      rw [gap] at margin
      simp only [RateExpression.eval] at margin
      have margin : level ≤ g := by
        dsimp only [g, T, P]
        linarith only [margin]
      have enough : Real.log (N * Real.exp (1 / 4) / c) ≤ g / 4 := by
        have low := ((le_max_right (2 * N * Real.exp (1 / 4)) _).trans (le_max_right 1 _)).trans margin
        linarith
      have gain : N ≤ c * Real.exp (g / 4 - 1 / 4) := by
        have extra := Real.exp_le_exp.mpr enough
        rw [Real.exp_log (by positivity)] at extra
        rw [Real.exp_sub, ← mul_div_assoc]
        apply (le_div_iff₀ (Real.exp_pos _)).mpr
        have paid := (div_le_iff₀ hc).mp extra
        simpa only [mul_comm] using paid
      calc
        _ ≤ (c * Real.exp (g / 4 - 1 / 4)) * Real.exp T / L :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right gain (Real.exp_pos _).le) (hrate s).le
        _ = Real.exp (T + 3 * g / 4 - 1 / 4) * (c / (L * Real.exp (g / 2))) := by
          have exponent : Real.exp (g / 4 - 1 / 4 + T) * Real.exp (g / 2) =
              Real.exp (T + 3 * g / 4 - 1 / 4) := by
            rw [← Real.exp_add]
            congr 1 <;> ring
          rw [mul_assoc c, ← Real.exp_add (g / 4 - 1 / 4) T, ← exponent]
          field_simp [(hrate s).ne', Real.exp_ne_zero (g / 2)] <;> ring
        _ ≤ Real.exp f * (c / (L * Real.exp (g / 2))) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlogLower)
            (div_nonneg hc.le (mul_nonneg (hrate s).le (Real.exp_pos _).le))
        _ ≤ _ := mul_le_mul_of_nonneg_left cosine (Real.exp_pos _).le
    · have last : j = p := le_antisymm ((G.packet i sign).sourceBand_le q) (le_of_not_gt earlier)
      have later : p ≤ l := last.symm.le.trans (hlater l rfl)
      have phase := hphase i sign hp j l z ((G.packet i sign).sourceBand_le q) later
        hband hphaseCenter hslope hheight
      have cosine : (1 : ℝ) / 2 ≤ Real.cos
          ((((A.test i).geometry.determination sign j).logarithm l z).im) := by
        have h := abs_le.mp phase
        nlinarith [Real.one_sub_sq_div_two_le_cos
          (x := (((A.test i).geometry.determination sign j).logarithm l z).im)]
      exact simple.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left cosine (Real.exp_pos f).le)

set_option maxHeartbeats 14000000 in
/-- The cutoff spare is preserved at the proxy coordinate. -/
theorem exists_small_reference_cutoffSource_arbitrary_proxy_cost_clockWithin
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v) (qClock : ClockValuesAtMost Q.far.threshold v)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W)
    {N : ℝ} (N0 : 0 < N) (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧ M = max (bandRetainedSlope W 1) (admissibleTubeSlope m W ε) ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → p ≤ child → ∀ z : ℂ,
          z ∈ coupledDomain (B.narrowing i).geometry sign p →
          PrecedingTubeAdmissible A p i hp →
          (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          (A.test i).path.referenceLog r z.re ≤
            Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2) →
          ((G.packet i sign).source q).value z ≠ 0 →
          N * Real.exp (B.logarithm i (previousLevel p hp) z).re /
            (A.test i).path.rate (previousLevel p hp) z.re ≤
              (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
  let d₀ := N * Real.exp ε
  have hd₀ : 0 < d₀ := mul_pos N0 (Real.exp_pos _)
  obtain ⟨costFar, Mc, costClock, hMcEq, hMc, hMc64, hbase, hcost⟩ :=
    exists_small_reference_cutoffSource_arbitrary_real_cost_clockWithin Q base clock qClock hW hd₀ elow helow hepslow
  obtain ⟨far, Mg, farClock, hMgEq, hMg, hMg64, hcostReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed_clockWithin B Q costFar costClock proxyClock hW hε hεW
  let M := max Mc Mg
  refine ⟨far, M, farClock, by simp only [M, hMcEq, hMgEq],
    hMg.trans_le (le_max_right _ _), hMg64.trans (le_max_right _ _),
    fun i u h => hbase i u (hcostReady i u h), ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z hz hdep hstart hready hmargin hslope hheight hsmall hactive
  have hgeometryData := hgeometry i hp z hdep hstart hready hmargin
    ((le_max_right _ _).trans hslope) hheight
  have hsource := hcost i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z ((B.narrowing i).coupled_subset sign hz)
    (hcostReady i z.re hready) hmargin ((le_max_left _ _).trans hslope) hheight hsmall hactive
  have hre := (abs_le.mp hgeometryData.2.1).2
  have hexp : Real.exp (-ε) * Real.exp (B.logarithm i (previousLevel p hp) z).re ≤
      Real.exp ((A.test i).path.referenceLog (previousLevel p hp) z.re) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hre])
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hgeometryData.1
  calc
    _ = d₀ * (Real.exp (-ε) * Real.exp (B.logarithm i (previousLevel p hp) z).re) /
        (A.test i).path.rate (previousLevel p hp) z.re := by
          have cancel : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          rw [show d₀ * (Real.exp (-ε) * Real.exp (B.logarithm i (previousLevel p hp) z).re) =
            N * ((Real.exp ε * Real.exp (-ε)) * Real.exp (B.logarithm i (previousLevel p hp) z).re) by
              dsimp only [d₀]; ring, cancel, one_mul]
    _ ≤ d₀ * Real.exp ((A.test i).path.referenceLog (previousLevel p hp) z.re) /
        (A.test i).path.rate (previousLevel p hp) z.re :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hd₀.le) hrate.le
    _ ≤ _ := hsource

#print axioms exists_small_reference_cutoffSource_arbitrary_real_cost_clockWithin
#print axioms exists_small_reference_cutoffSource_arbitrary_proxy_cost_clockWithin

end Hilbert16.CleanRoom
