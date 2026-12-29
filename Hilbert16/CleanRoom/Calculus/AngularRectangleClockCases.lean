import Hilbert16.CleanRoom.Calculus.TerminalWeightedComparisons
import Hilbert16.CleanRoom.Calculus.TerminalRectangleCostsClock
import Hilbert16.CleanRoom.Calculus.AngularRectangleMeasuredCosts
/-! # The source comparisons with a fixed clock bound

The rate and gap thresholds pay all additional losses of the early
and large-reference sources. They keep the clock bound of the
original controls. The critical sources use their geometric baseline.
Source: 03-separation.tex:959–1053,1335–1389.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

set_option maxHeartbeats 14000000 in
/-- Only the existing inner angles control the active source cosine. -/
theorem exists_inner_source_cosine_threshold_at_inner_angles_clockWithin (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) (qClock : ClockValuesAtMost Q.far.threshold v)
    (e : ℝ) (he : 0 < e) (hepsilon : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j) :
    ∃ c : ℝ, c = innerCosineConstant e ∧ 0 < c ∧ ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount) (l : Fin m) (z : ℂ),
        (G.packet i sign).sourceBand q < p → (G.packet i sign).sourceBand q ≤ l →
        z ∈ coupledDomain (A.test i).geometry sign p →
        far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
        c / (A.test i).path.rate l z.re ≤
          Real.cos ((((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm l z).im) := by
  by_cases hp : 0 < p.val
  · obtain ⟨control, controlsClock, hcombined, hcontrol⟩ := exists_coupled_threshold_error_and_height_clockWithin
      (combineCoupledFarThreshold base Q.far) (clockValuesAtMost_combine clock qClock) (show (0 : ℝ) < 1 / 2 by norm_num)
    let c₀ := e / 2
    have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
    let far := enlargeCoupledFarThresholdClockFree control 1
    refine ⟨min (c₀ / 8) (1 / 2), rfl, lt_min (by positivity) (by norm_num), far, controlsClock.enlargeClockFree _,
      ?_, ?_⟩
    · intro i u h
      exact (combineCoupledFarThreshold_ready
        (hcombined i u (raiseComparisonThreshold_ready_base h))).1
    · intro i sign q l z hjp hjl hz hready hactive
      let j := (G.packet i sign).sourceBand q
      let P := (A.test i).path
      let geometry := (A.test i).geometry
      have hband := (G.packet i sign).source_in_band q hactive
      have hstart := geometry.commonStart_lt_of_mem_room hband
      have hreadyControl := raiseComparisonThreshold_ready_base hready
      have hreadyCombined := hcombined i z.re hreadyControl
      have hreadyQ := (combineCoupledFarThreshold_ready hreadyCombined).2
      have herror := (hcontrol i z.re hreadyControl hstart).1
      have hjpos : 0 < j.val := by
        cases hmech : ((G.packet i sign).source q).mechanism with
        | cutoff rule r hrj hr hbefore cosineNode hlater => exact Nat.zero_le r.val |>.trans_lt hrj
        | join r hrj => exact Nat.zero_le r.val |>.trans_lt hrj
      have hheight := (signedHeight_positive_of_nonroot geometry hjpos hband).le
      have htop := Q.source_owned i sign q z hjp hz hactive
      have hcollar := Q.collar_upper hp i sign j z.re hband.1
      rw [← Q.epsilon_fixed i j] at hcollar
      have hroomAt : atHeight sign z.re (signedHeight sign z) ∈ (geometry.room sign j).domain := by
        simpa only [atHeight_signedHeight] using hband
      have hownAt := inner_source_owning_cosine_ge_half_on_collar' geometry hband.1 hroomAt
        hheight htop herror hcollar
      have hown : geometry.epsilon j / (2 * P.rate j z.re) ≤
          Real.cos (((geometry.determination sign j).logarithm j z).im) := by
        simpa only [atHeight_signedHeight] using hownAt
      have hratej := geometry.rates_positive sign j z.re hband.1
      have hownCommon : c₀ / P.rate j z.re ≤
          Real.cos (((geometry.determination sign j).logarithm j z).im) := by
        calc
          _ = e / (2 * P.rate j z.re) := by dsimp [c₀]; ring
          _ ≤ geometry.epsilon j / (2 * P.rate j z.re) :=
            div_le_div_of_nonneg_right (hepsilon i j hjp) (by positivity)
          _ ≤ _ := hown
      have hrateOne : 1 ≤ P.rate l z.re := by
        obtain ⟨t, ht, hexpr⟩ := A.speed_comparisons l
        have h := enlargeClockFree_level hready ht (by rw [hexpr]; trivial)
        rw [hexpr] at h
        exact h
      exact retained_cosine_ge_reciprocal_rate_of_owning_bound geometry hband hjl
        hheight herror hc₀ hrateOne hownCommon
  · have hpzero : p.val = 0 := by omega
    refine ⟨innerCosineConstant e, rfl, lt_min (by positivity) (by norm_num), base, clock, fun _ _ h => h, ?_⟩
    intro i sign q l z hjp hjl hz hready hactive
    change ((G.packet i sign).sourceBand q).val < p.val at hjp
    omega

set_option maxHeartbeats 14000000 in
/-- The large-reference cost absorbs any fixed coefficient at a rate threshold. -/
theorem exists_large_reference_cutoffSource_arbitrary_cost_clockWithin
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v) (qClock : ClockValuesAtMost Q.far.threshold v)
    {d : ℝ} (hd : 0 < d) {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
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
          Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2) <
            (A.test i).path.referenceLog r z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          d * (Real.exp (B.logarithm i (previousLevel p hp) z).re /
            (A.test i).path.rate (previousLevel p hp) z.re) ≤
              ((G.packet i sign).source q).cost z := by
  obtain ⟨c, hc, costFar, Mc, costClock, hMcEq, hMc, _, hbase, hcost⟩ :=
    exists_later_cutoffSource_exponential_reference_bound_displayed_clockWithin Q base clock qClock hW
  obtain ⟨T₀, hT₀, habsorb⟩ := exists_three_halves_linear_absorption hc (ε + Real.log d)
  let reference := enlargeCoupledFarThresholdClockFree costFar T₀
  obtain ⟨far, Mg, farClock, hMgEq, hMg, hMg64, hreferenceReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed_clockWithin B Q reference (costClock.enlargeClockFree _) proxyClock hW hε hεW
  let M := max Mc Mg
  refine ⟨far, M, farClock, by simp only [M, hMcEq, hMgEq], hMg.trans_le (le_max_right _ _), hMg64.trans (le_max_right _ _),
    fun i u h => hbase i u (raiseComparisonThreshold_ready_base (hreferenceReady i u h)), ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z hz hdep hstart hready hmargin hslope hheight hlarge hactive
  have hreadyReference := hreferenceReady i z.re hready
  have hgeometryData := hgeometry i hp z hdep hstart hready hmargin
    ((le_max_right _ _).trans hslope) hheight
  have hlog : T₀ ≤ (A.test i).path.referenceLog (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (previousLevel p hp)
    have h := enlargeClockFree_level hreadyReference he (by rw [hexpr]; trivial)
    rwa [hexpr] at h
  have hrateOne : 1 ≤ (A.test i).path.rate (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons (previousLevel p hp)
    have h := enlargeClockFree_level hreadyReference he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact hT₀.trans h
  have hre := (abs_le.mp hgeometryData.2.1).2
  have hreferenceBound := habsorb _ _ hlog hlarge.le
  have hexp : d * Real.exp (B.logarithm i (previousLevel p hp) z).re ≤
      Real.exp (c * (A.test i).path.referenceLog r z.re) := by
    rw [← Real.exp_log hd, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hre, hreferenceBound]
  have hsource := hcost i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z ((B.narrowing i).coupled_subset sign hz)
    (raiseComparisonThreshold_ready_base hreadyReference)
    ((le_max_left _ _).trans hslope) hheight hactive
  rw [← mul_div_assoc]
  exact (div_le_self (mul_nonneg hd.le (Real.exp_pos _).le) hrateOne).trans (hexp.trans hsource)

set_option maxHeartbeats 14000000 in
/-- The early-child cost absorbs any fixed coefficient at a rate threshold. -/
theorem exists_early_cutoffSource_arbitrary_cost_clockWithin (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v) (qClock : ClockValuesAtMost Q.far.threshold v)
    {d : ℝ} (hd : 0 < d) {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧ M = admissibleTubeSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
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
          (∀ l, l < child → F.coefficient r l = 0) → child < p → ∀ z : ℂ,
          z ∈ coupledDomain (B.narrowing i).geometry sign p →
          PrecedingTubeAdmissible A p i hp →
          (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          d * (Real.exp (B.logarithm i (previousLevel p hp) z).re /
            (A.test i).path.rate (previousLevel p hp) z.re) ≤
              ((G.packet i sign).source q).cost z := by
  obtain ⟨costFar, costClock, hbase, hcost⟩ := exists_active_cutoffSource_cost_threshold_clockWithin Q base clock qClock
  let level := max 1 (ε + Real.log d)
  let reference := enlargeCoupledFarThresholdClockFree costFar level
  obtain ⟨far, M, farClock, hMEq, hM, hM64, hreferenceReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed_clockWithin B Q reference (costClock.enlargeClockFree _) proxyClock hW hε hεW
  refine ⟨far, M, farClock, hMEq, hM, hM64,
    fun i u h => hbase i u (raiseComparisonThreshold_ready_base (hreferenceReady i u h)), ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hchildp z hz hdep hstart hready hmargin hslope hheight hactive
  have hreadyReference := hreferenceReady i z.re hready
  have hgeometryData := hgeometry i hp z hdep hstart hready hmargin hslope hheight
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hgeometryData.1
  have horder := referenceLog_antitone_of_clockFree_ready costFar
    (zero_le_one.trans (le_max_left _ _)) hreadyReference
  have hchildprev : child ≤ previousLevel p hp := by
    change child.val ≤ p.val - 1
    change child.val < p.val at hchildp
    omega
  have hlogOrder := horder hchildprev
  have hlog : ε + Real.log d ≤ (A.test i).path.referenceLog (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (previousLevel p hp)
    have h := enlargeClockFree_level hreadyReference he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact (le_max_right _ _).trans h
  have hrateOne : 1 ≤ (A.test i).path.rate (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons (previousLevel p hp)
    have h := enlargeClockFree_level hreadyReference he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  have hre := (abs_le.mp hgeometryData.2.1).2
  have hexp : d * Real.exp (B.logarithm i (previousLevel p hp) z).re ≤
      Real.exp (2 * (A.test i).path.referenceLog child z.re) := by
    rw [← Real.exp_log hd, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hre, hlog, hlogOrder]
  have hsource := hcost i sign q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore z ((B.narrowing i).coupled_subset sign hz)
    (raiseComparisonThreshold_ready_base hreadyReference) hactive
  rw [← mul_div_assoc]
  exact (div_le_self (mul_nonneg hd.le (Real.exp_pos _).le) hrateOne).trans (hexp.trans hsource)

end Hilbert16.CleanRoom
